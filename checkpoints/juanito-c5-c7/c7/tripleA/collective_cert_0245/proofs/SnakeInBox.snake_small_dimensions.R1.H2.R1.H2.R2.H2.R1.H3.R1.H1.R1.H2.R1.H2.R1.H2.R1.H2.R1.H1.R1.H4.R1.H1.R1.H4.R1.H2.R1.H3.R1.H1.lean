import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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


namespace TripleACollective
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1021fc3e879) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0xdedb624c)) (leaf 0x1d232444849))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb1d5c2b6)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10c611420)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1a624c29813)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153876))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf5de4258)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xc9d8c240)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x128649276)) (leaf 0x1e23bc748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x60040)) (.fork (leaf 0x19226448889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd212423845) (leaf 0xe95cb252)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xbcd722e2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x13783e)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x1aa34c2a853)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1005f925e)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd5da4246)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x13e8cc)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023f4708c1)) (.fork (leaf 0x18a23444885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xe3dc024e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb7567236)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x1358ba)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x820e418829)) (.fork (leaf 0x1b22844c895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xfadee3da)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xd0d9a244)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12d653278)) (leaf 0x1f23d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x9211404805)) (.fork (leaf 0x1a626c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xefdd8256)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xc2d7e23c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x11fe3846e)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2ec5b8b3)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x106e06262)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x12581a)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1408d0)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 21 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 18 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 39 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1021f438841) (leaf 0x1458da))) (.fork (.fork (leaf 0x18220420839) (leaf 0xe0dba24c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb45612c0)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10e615428)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x14226410819)) (.fork (leaf 0x16e25c49817) (leaf 0x1558fa))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf85e925a)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x12a64d498)) (leaf 0x1e23a458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13a2344280d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xecdd2254)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xbfd7823a)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x1388c0)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1021fc3e87b)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x103e00260)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd85a9248)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x134e624c2)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 1 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 26 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 4 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 23 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x20238460881)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe6dc6250)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x11c808)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11562326a)) (leaf 0x1111e9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1021e420839)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xfcdf23e2)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x123816)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12fe584ae)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xd212414809)) (.fork (leaf 0x16a2744c895) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xe218428849) (leaf 0xf25dd3b8)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc6585308)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x13a8c4)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023fc708df)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x109e0c416)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xdc5b1360)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x142854)) (leaf 0x1fe3ec778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 7 (by decide))⟩,(bitC h 51 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 36 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 18 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 6 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 25 5 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1021fc38861) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1821041e839) (leaf 0xdfdb824c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11a804)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10d613424)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x720dc0c817)) (.fork (leaf 0x16e27c4c897) (leaf 0x154878))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf75e725a)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcbd90240)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12964b494)) (leaf 0x1e23b4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x6604c)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xeb5cf252)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11d88a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11b62f26e)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce38c33863)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x101dfc260)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x124818)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x133e604be)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 26 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 7 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 16 7 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x2023e4708c1)) (.fork (leaf 0x3105209411822042804) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xca13422805) (leaf 0xe55c3250)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xb8d6a2d2)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11462126a)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b3))) (.fork (.fork (leaf 0xc216424819) (leaf 0xfbdf03de)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xd259d244)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13d84a)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x9a11406805)) (.fork (leaf 0x16a2644a893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xf0dda3b2)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc458123c)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x12263d272)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c2374688cd)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x108e0a264)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xdb5af35c)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x13be704de)) (leaf 0x1fa3ec6e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 15 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 2 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 21 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 9 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 18 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 5 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 25 3 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 12 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023f47c8f1)) (.fork (leaf 0x14622c42883) (leaf 0x14685c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe1dbc24e)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb65652c8)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd219424829) (leaf 0x110e1a268)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1422741081d)) (.fork (leaf 0x115197) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf95eb3d4)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcf597242)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x12c651278)) (leaf 0x1fa3e47a8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1a625c4a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee5d5254)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x11e80c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x11ee3646a)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x16a2944a885)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x105603262)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd95ab248)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x13766727e)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 14 2 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 20 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 31 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 24 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 11 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x54028)) (.fork (leaf 0x19222443885) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe7dc838e)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbbd70238)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x11762726c)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe21a428849)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xfe5f525e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xd4da2246)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x130e5a4b2)) (leaf 0x1f23dc748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x12223c0880f)) (.fork (leaf 0x13225442815) (leaf 0x152874))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xf3de03be)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x126645274)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x119882)) (leaf 0x1c230450821)) (.fork (.fork (leaf 0xda19431845) (leaf 0x10ae0e41a)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xdd5b3364)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x142e7e284)) (leaf 0x1fe3dc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 22 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(prev h 19 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 25 7 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1021fc3e861) (leaf 0x144858))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10ce12422)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1322540c815)) (.fork (leaf 0x16e2644b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12d8aa)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcad8e240)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x128e4a492)) (leaf 0x1e23bc688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xc3)) (.fork (leaf 0x19623c45883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea5cd252)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xbdd742e6)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11a62d26e)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x1b634c2d853)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1308b0)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xd65a5246)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x13365f4bc)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(prev h 37 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2023e4788c1)) (.fork (leaf 0x18a2944a885) (leaf 0x1478de))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x128820)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb8569236)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x113e2026a)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xf21a41c829)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x158900))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfb5ef3dc)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x12de54278)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3a05406805)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf05d93b0)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc3d8023c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x12163b272)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a2334648c5)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x132834)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdadae24a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13ae6e280)) (leaf 0x1fa3ec7a87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 18 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 5 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 25 0 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 12 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x2023fc788c1)) (.fork (leaf 0x1021f430841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12781e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb55632c4)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10fe18268)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf8dea25a)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xce595242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13c8c8)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10614b) (leaf 0xed5d3254)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xc0d7a2f2)) (leaf 0x1161b1)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x11e635270)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19231444885)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1318b2)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd8daa248)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x13f8ce)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 1 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x4c018)) (.fork (leaf 0x18e23c43883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe75c738c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xbad6e238)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1368bc)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xa213424845)) (.fork (leaf 0x1b62744d81b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12f8ae)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd3da0246)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x1306594b0)) (leaf 0x1f23dc7a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2644a885) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xf35df258)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc758730c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643274)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc788ef)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xd219431825) (leaf 0x10a60d418)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdcdb2362)) (leaf 0x38c3986b0ce19031c61086)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x141e7c284)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 3 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 19 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 25 6 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 12 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1021f43c871) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe05b924c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb3d60234)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14426)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x820e410819)) (.fork (leaf 0x16e2644b817) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf7de825a)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x129e4c496)) (leaf 0x1e23b458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xf3)) (.fork (leaf 0x15a27446885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x12a8a4)) (leaf 0x1151d1))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xbed7623a)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x11c63126e)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1021f43886d)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x102dfe260)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd75a7248)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x1346614c0)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 1 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 4 2 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 2 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x2023e460881)) (.fork (leaf 0x3105209411021441004) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xe5dc4386)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xb9d6c2d6)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x114e2226a)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1762744d893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xfc5f13e0)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd2d9e244)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x12f65727a)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x720a40c809)) (.fork (leaf 0x16a25449885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf15db3b4)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xc4d82302)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1e220438831) (leaf 0x12363f272)) (leaf 0x10f1ed)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023e4708d9)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x10960b264)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xdbdb035e)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x13ee764ea)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 15 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 2 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 21 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 18 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 25 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(prev h 40 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023f47c8c1)) (.fork (leaf 0x14621441803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x11b806)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x111e1c268)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c628c31823)) (.fork (leaf 0x13225c4a889) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xfa5ed25c)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x122894)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x12ce52278)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1201c02803)) (.fork (leaf 0x1a625449883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12b826)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0xc1d7c23c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x11f63746c)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3344e88d)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc217428821) (leaf 0x105e04262)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd9dac248)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13866927e)) (leaf 0x3f43f87d8f21d43685d07a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 21 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(inc h 5 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 24 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 7 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x5b036)) (.fork (leaf 0x19226444885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1298a2)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xbc571238)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11862926c)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe21b42884d)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xff5f725e)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd55a3246)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x13165b4b4)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x15e23c1780f)) (.fork (leaf 0x16a2744a885) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10c151) (leaf 0xf4de2258)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x120890)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13b846)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb0d5a2b2)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1338b6)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12689c)) (leaf 0x1d232462849)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1438d6)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 3 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(prev h 36 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 19 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1021fc3e871) (leaf 0x146685286))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xdedb636a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xb255d2b8)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10ce12266)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x420740c815)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12d82a)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xca58d240)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x128e4a276)) (leaf 0x1e23bc74871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x43)) (.fork (leaf 0x19226444809) (leaf 0x14b866))) (.fork (.fork (leaf 0xd216424845) (leaf 0xe9dcc252)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xbd5732e4)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x1378be)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x1ae34c2b853)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x130830)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xd5da4346)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x13365f27c)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 13 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 0 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 37 4 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x2023e4788e1)) (.fork (leaf 0x18a29444885) (leaf 0x14785e))) (.fork (.fork (leaf 0xca12422805) (leaf 0xe45c124e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xb7d68236)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x11361f26a)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xe21a418829)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x158880))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xfb5ef25c)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11221404805)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf05d9256)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xc357f2fc)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x139842)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3dc5f8b7)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x107607262)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x12589a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x13a66d280)) (leaf 0x1161fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 21 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 24 7 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023fc788e1)) (.fork (leaf 0x2022043e871) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x18210418821) (leaf 0xe0dba372)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb4d622c2)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1348b8)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e25c43817) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf85e93d0)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13c848)) (leaf 0x1e234458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x19a2b446885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xecdd23a2)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc057923a)) (leaf 0x1121b1)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x11de34270)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13225444885)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x131832)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd85a9350)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x13f84e)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 1 3 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 17 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 4 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 11 4 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x42004)) (.fork (leaf 0x12e23c44887) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xe75c7250)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x11c888)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x115623444)) (leaf 0x1161e9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1762744d81b) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f82e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x123896)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x13065927a)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x11e22c0780b)) (.fork (leaf 0x13a2644a815) (leaf 0x151872))) (.fork (.fork (leaf 0xe214424811) (leaf 0x12c8a8)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc6d8630a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x124e42274)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023e4788e9)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xd219431845) (leaf 0x10a60d264)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xdcdb224a)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 7 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 6 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 25 6 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1021fc38841) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1821041c831) (leaf 0xdfdb836e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11a884)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x10de14266)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13225c0c817)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf75e73cc)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x121812)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x129e4c276)) (leaf 0x1e23b474871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x73)) (.fork (leaf 0x15a2744888d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12a824)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xbe57523a)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11be3026e)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d638c35863)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1025fd260)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x124898)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x13466127c)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 26 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 4 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x2023e470881)) (.fork (leaf 0x3105209411821441004) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xe5dc4250)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb956b2d4)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x114621440)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe21b41882d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xfc5f125c)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xd259d338)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13d8ca)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2744a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf15db256)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc4581300)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1e220438869) (leaf 0x122e3e272)) (leaf 0x3d83f0780ed1d43905606c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3b46e8cd)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a412)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xdbdb024a)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x13e6754e8)) (leaf 0x1fa3d46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 2 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 21 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(inc h 32 6 (by decide))⟩,(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023f47c8e1)) (.fork (leaf 0x12621441803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xe25bd24e)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb6d662ca)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x11161b268)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xfa1741e81d)) (.fork (leaf 0x1422644b895) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12e8ac)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x122814)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1f21e43b839) (leaf 0x12c6514a0)) (leaf 0x1fa3e47a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1a626c4a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xeedd63aa)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x11e88c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x11f637270)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b23244c889)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x105603404)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd95ab354)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x137e6827e)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [14, 30, 46, 62] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 60 [59, 28, 124] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(prev h 24 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 11 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x5a034)) (.fork (leaf 0x19226444887) (leaf 0x14a864))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x129822)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xbbd702de)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x117e2826c)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x19a32c2684b)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfedf625e)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0xd4da2342)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x13165b27a)) (leaf 0x2023e47a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1528f4))) (.fork (.fork (leaf 0x107151) (leaf 0xf45e1258)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x120810)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x126e46274)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb0559232)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xda19431825) (leaf 0x133836)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12681c)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x143856)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 19 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 0 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1021fc3e841) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xdf5b736c)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb355f2bc)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10d613266)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x13a2540e815)) (.fork (leaf 0x13225c49817) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf6de625a)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcb58f240)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x108175) (leaf 0x12964b276)) (leaf 0x1e23bc58871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x64048)) (.fork (leaf 0x13a23445885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xeadce252)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x11d80a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11ae2e26e)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1ca38c32863)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1015fb260)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd65a5348)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x133e6027c)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 23 2 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x2023e478881)) (.fork (leaf 0x18a25442805) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1288a0)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xb85692d0)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x113e2043e)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xb215424819) (leaf 0xfbdf025c)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x12de544a6)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x5a09406805)) (.fork (leaf 0x13225449885) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf0dda256)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc3d802fe)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x121e3c272)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23a46c8c9)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x108609264)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdb5af24a)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13b66f280)) (leaf 0x1fa3ec7687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 2 3 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 21 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 25 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x2023fc708c1)) (.fork (leaf 0x14621c42883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12789e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xb5d642c6)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x110619268)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc21741081d)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1568fc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf8dea3d2)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xced96242)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12be50278)) (leaf 0x1fa3e47a8e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeddd4254)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x11ee36270)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a31446885)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x104e02262)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xd8daa352)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x136e6627e)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 24 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 11 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x4e01c)) (.fork (leaf 0x14e25c47887) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xce12423807) (leaf 0xe7dc8250)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xbb56f238)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x116e2626c)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x19231c24847)) (.fork (leaf 0x17626c4981b) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xfddf425e)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0xd45a1246)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x130e5a27a)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2644a885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe218428811) (leaf 0xf3de0258)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x125e44274)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x119802)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x10ae0e264)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdd5b324a)) (leaf 0x10d1c7)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14267d284)) (leaf 0x1fe3dc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 3 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 22 2 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 19 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 25 7 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1021f438861) (leaf 0x14585a))) (.fork (.fork (leaf 0x1821041c821) (leaf 0xe05b9370)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb4561234)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10e615266)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xc216410819)) (.fork (leaf 0x1ae2644b817) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf7de83ce)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xccd92242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12a64d276)) (leaf 0x1e23a4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7f07e)) (.fork (leaf 0x19a27446885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xec5d1254)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbf57723a)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x138840)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1021fc3886f)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1035ff260)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd7da8248)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x134e6227c)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 17 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 4 3 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x2023c4708c1)) (.fork (leaf 0x3105208c11021441004) (leaf 0x148860))) (.fork (.fork (leaf 0x107145) (leaf 0xe65c5250)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xba56d2d8)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x114e22442)) (leaf 0x3d03c0748e61c832054068)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x820fc1c837)) (.fork (leaf 0x13a26c4981b) (leaf 0x2b9))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfcdf225c)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12fe5827a)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1322240c809)) (.fork (leaf 0x13a2644a885) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xf1ddc3b6)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc5d84306)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x13a844)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6e8db)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x109e0c264)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xdc5b124a)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x13f6774ec)) (leaf 0x1fe3ec7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 2 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 28 6 (by decide))⟩,(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 18 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 6 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 25 5 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x2023f4788c1)) (.fork (leaf 0x12a23444885) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe35bf24e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x11b886)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x13583a)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x720dc14827)) (.fork (leaf 0x1422644b819) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfadee25c)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xd0599244)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x12ce524a2)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x10a20c02803)) (.fork (leaf 0x1a62cc4a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x12b8a6)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0xc257d23c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11fe38270)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c236450899)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x106605262)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd9dac356)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x140850)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 9 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 39 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x5d03a)) (.fork (leaf 0x13222442809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x105147) (leaf 0xe8dca252)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xbc5712e0)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x118e2a26c)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0xfa1b42e84d)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xffdf825e)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xd55a3344)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x13e84c)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x19e23c2780f)) (.fork (leaf 0x13a25442815) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf55e3258)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xc958b240)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13b8c6)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xb155b2b4)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xea19431825) (leaf 0x10c611266)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xde5b524c)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x145683286)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 29 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 7 2 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 26 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 13 2 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28847198a0d13e638b44b089731c62260c4c989a69c6b289c51289c91122272a719ca27144a27ec44c89fc9c63386c70f8ccf1c32289c51289f313ea27844f189d5137e38b44b089731306264c4d1899b133a037425d88369c5b278c4f08a27144a25644ad80df097a20da714cdf31c52288a6f9ca151be6285a714ce291c46389c5088a1313f627f471689a51386331c4f98e2f93c222544f14cc7998e2762716c9fd13f6266c443899c9c4f388c71389aa9c47388c70c89949c47388c66789849c47387c71189749c53386c7144e1f9c36387c4b14e1b9c3638744a74e1b9c3638ac70b8939127624c44998923121e2424431890a9c5338a470f8e231c4e386466789f9198e27644fb89e313c2258c4ba8985132a26ac4e189a5134e266c4ce8993130625cc4b0895912b6038c2608836998f389c70d8e1d1c3e388c6678e191c42331c71289a9127227044a789db12c626f44ba89a5130a2652713ce271c32265a713ce27199e261a713ce231c4e25da711ce1f1c46259a70fce1f1c3a254270fce1b1c3e24fa70dce2b1c362492715c91d1bda247a712c9cb1c4a2722714ce291c32333c7138e231c3a387c4ee89df1392272c71089c1198e26a44cb898712ee259c4a8893d1c4b24c44378932998f272c4e4899b110a2672710c9cb139226c444589b29c5338a47118e271c32333c70e8e1b138a271c4d889b31c4225444b38977130e265c4d489ab133626744ca898512ea258c4a78cc7124a24e449889330172127441a4cc7923a331c48f4e219c3e386c49e893f126624946a6891e9c5338a470c8ccf1c4e388c70e8e1f1c36385c4d689af1336265c4c3897712ca259c4ac8951127a24fc4988927002624244874e239c3a388c4a94e1d928e37bc4a44e299c3238a44cc4e19931637e44c64e29999e38a44c44ccf92f637c44be4e299c4e38a44bc4e279c4e388c4b4896b12b2254c4a38ccf129138a67148e2712d938a67148e1912ad38a67148e1d128938a67148e21125d38a67148e25123538a665a8cb3120d389e70c8e2312a9386670e8e19128538767108e1d125938867128e21123138966598cb11209388e70c8e1f1281386670e8e19125538767108e1d122d38866588caf1205387e70c8e1b1251386670e8e19122938766578cad1201386e70c8e17122538666568cab11fd385e6558ca911f9384e7098c769c2b31d4709c84b18e538267048b6c9c2338245b54e0f9c122da2706ce0916cd382e5b28e0990862d8a703c0091196002a702c0091192002a701c009118e002a700c005118a001a6ffc0051186001a6fec0051182001a6fdc009113a002a6fcc0051102001a6fbc00110fe000a6fac00110fa000a6f9c00110f6000a6f8c00110f2000a6f7c00110e6000a6f6c00110d6000a6f5c84d108a216a6f4c84b108621626f3c845109a215a6f2c843109621526f1c743001537863a0800a9bbf1cfc0054ddd8e7a002a6edc73b0015376639c800a9baf1cdc0054dd58e6a002a6e9c7210015374638f800a9b9f1c740054dcd8e36002a6e5c7190015372638b800a9b8f1c4c0054dc58e22002a6e1c70f00153706386800a9b7f002c38580089b7b002c38480089b77002c38380089b73002c38280089b6f1aac0034db58d52001a6d9c6a7000d36c635280069b5f1a8c0034dad8d42001a6d5c69f000d36a634e80069b4f1a6c0034da58d32001a6d1c675000d368633980069b3f19c40034d9d8cde001a6cdc66d000d366633580069b2f19a40034d958cca001a6c9c663000d364633080069b1f197c0034d8d8cba001a6c5c65b000d362600386590009361e00386570009361600386550009360e0038653000936060038651000935fe003864f000935f631880029af718bc0014d798c5a000a6bbc62b000535d629f80029ae714f40014d718a76000a6b7c501001535b627f800a9ad713f40054d6989f6002a6b3c4e10005359626f80029ac711940034d6188c6001a6afc461000d357622f80069ab711740034d5988b6001a6abc459000d355622b80029aa711140014d51886e000a6a7c4350005353621980029a970cb40044d49865600226a3c3290011351619380089a870c940044d418646002269fc30b001134f618480089a770c1c0044d39860a002269bc303001134d617f80089a670bf40044d3185f60022697c2f9001134b617b80089a570bd40044d2985e60022693c2f10011349600482ef0015348e00482ed0015348600482eb0015347e00482e90015347615780049a370a640024d19852e001268bc2950009345614980049a270a440024d11851e0012687c28b0009343614480049a170a1c0024d09850a0012683c283000934160028281000d340e002827f000d3406130800099ff097c0004cfd84ba000267dc25b000133e60c9800099ef06440004cf5825e0022679c12d001133c6095800899df04a40044ced824e0022675c125001133a6091800899cf040c0004ce582020002671c08900093386043800499bf0004041800299bb0004040800299b7000403f800299b3000403e800299af000403d800299ab000403c800299a7016c0004cd180b20002667c0570001333602a80009997014c0004cc980660002663c031000133160178000998700b40004cc18056000265fc029000132f60138000997700940004cb98046) (q (ReplayFast.packedGroup 6 0x60c0c68ced1a8a37a27ecc72b0f793f5e07988369fab0d140c14fd390921d2c6f086269fa3024c0458de49b7f36fc6dc83591f8a213a7e7c83d0aae171c2c94fcd848e211a7e5c83709b2237426e4fc98ee21dbc6f54fc78dee1be435e86d71bcd3f163bc877b1bd53f0e224844b10a53f06321864506dd3efe420882f1f7b151c2ec4fbb8dee23c437f4fb98a8215144294fb78bce10a27dac40703ae0e941f188bf07c13dc64148f709f6722b41f04fb184da0dba7d7c13b10713eb60cd834108220dba7d5c1f303d23d8c2ab883e9f5304dc09d883308fa15ca7d3c13102ba3cce7b483769f333e647998f391e82211a7d2c133027a3da27d1c7a10ae53e863cd881b0f793e7e1d1840307c93e760f0819b1f370d040c14f998d2e3e5e15688469f2b203c7214f93906621a47c8c01d10653e3e41b86c109da13527c3cf8717fd3e167c28c469f1b3e1c6004f8b9f0e300a7c4cf8518913e1e5fd8dff17f93e166218e0518893e0e7b08de71f03156c2bd4f178a3a3c5a7bfc1ed107a07b40f481f3107e155c2c84d4b9a96304a7becd4b18293dee6a58c169ef3318c1ac8c649eef0dbc1b98d271ed13dd641b84d509ae36546ac8de69ee70e8c1ef4f719082203c427819b03d208527b7ce0306013db677e8f409ed720dc25a86b509ad3da61a8834d1bd13d9e0ed83411e913d962d985de9ec7169441f4f6188d612046f34f5f8e5a20e40cb81629ebb1b3416288489ea737fc7a94f5b88223d6619f83de9eaf12cc06d883e9eab210427385d89ea70b2c14d4f5186f2228c1b94f4f8ed21d9c7a34f4d88223d2e3cd87a107b53d2640e8811105a213c7a3c3a507bd3d1642084ed105217627a1c847063e09b412688469e8313b441486c11e7f18dc37b4f3d908e092c45c824e9e77092c4234f39854e0a846f24f378b5a177a79acea10f7a372c3938dea9e670a9414f8de49e6321044088f2f8b72177a796c84f1a22344c1fc4f2b903a3912794c79b0f420f72793c6af0d76379a6a5cc0f1c023042755c5211d5535066a08d490315350e6a18d4b03153c9636c8de69e471e6c40e8f1d0f8616042ee4f218d6a1b246f34f1f833220e278ec83b0f3615da78dc7990d8e199a78cc801109d3c5e28c8dea9e2b155c41f81e91c953c4e785883a9e2338ec23a84711e1f03cc786c06d10653c2e2ab85789e13019402e88509e0f203c782c6910f853bee70187551df53c0e42787fd1b5e200a780c04d1d513bfe69e8de89dfb1a1433e8de69df717c438a4ef9833a20e2774c1e703d23ba277bc84f107a366c6cb858d1ba21ff277acd451a920dda779c11909d620da778c377117a0dc2777cd9f1ddb355c6f34eeb9b3e379a774c84f10121e6c41e87a70f8620e40db8ee78d2220d2772c6d11bcd3b8e41e85590a22164a770ce3b1dbf04ec2b94edd907a1a243408edb9bce156c24285909db312442c84ed783ce07dc7274ed586823b4e0cb836e9da31b4435886fc9d9f1ebc3d4883d0726213a766c7af0b7216b43e1884f107e3a743cd83a507c13b2e16382c30dee3b2631b88489d8f0b1436183da9d8b0af415c883708aa2122761c50b0a0a37aa760c14103053afe27984ed106a20dc037809101e53af61d387d9109d3aee0c58eb982d605cc6f44eb7907e1f4425c85a49d6b38ec2ba4eb3906e1b1435f80f71d6301d44244eaf906a121423484a89d5b0fec4274eab8a4605bc6f58e051bd13aa641a804700a220cc23a84a29d4f0fe44274ea588ea15ca728c8411ca21762751c5d910813a863e188f30f813a7e12888469d3b1e8441d4e9b994e32da6fbcdf717b93a666fb8bda9d2f37dc5ec4e959bee2f5a6facdf515813a4e6fa8abe9d2337d455e4e8f9bea2aea746cdf515713a2e6fa8ab69c5338a452d4e2d9c5a291a744ce2d14893a1e7168a429d0b38b45204e839c5a28fa6f9cdf314413a066f98a1e9cff37cc50e4e7d9be6286a73dcdf31431389e7138a0e9cf3389c5064e239c4627c273bce2313dd387e70f89ba9ceb387c4dc4e3d9c7a2682739ce3d133d386670c89909ce338644c74ccf999e2602737cccf12fd386e70d89709c6f38dc4af4e6d9c6e257270ece1d129939ae70e894a9c5738ac4914e699c56248270bce171221399e70b890e9ccb32a447d4e63909a1f72730c8450be9397e42685689cbb212c1c24e5b9086094a72cc8430479395e421822c9b2336443568de69cab1bdc37c8d9111de379a729c8330032217400d4e5189ea044441a4e4f8bbe2102726c0211065392e41f83a502d606a40e84e49907607b40f4883d107e155c2bb4e478f361f12722c79b0f79390e3d387be9c8320fc25887d10b4138fe423821b04d6091a71cc1950305331e1a783531bd137de5e98df717a937d65598df51569389e71189f51c4e331a711ce1f1c4638e2713ce231c4e270a70fce3d1c3e268a711ce1f1c46269a71ec99b133a38ee71d883708e611fc41a8099106538ee04e8095106611e441a4e39937e27544eb8e211371387e70f8e191325387e70f8ccf1305387e70d8e1f12e5386e71b8e1b12c138de4ac895b1c6301dc41b845100e620ca714ce2d1c522922716ca3b1bf628f2714ce291c4e388c51b8a25144e38d471689d91382270c4d889b3134a266c4ce80b7093620d2716cdf31c52386c70f8ccf1c46386451b8e351472) (ReplayFast.packedGroup 6 0x15cc41d516181f220da8afc0fb106d457612c8848a2b703d441b5159895220d28abc019106545563038846a2a7181442351518c06211a89ccddf22713aae0bb8eaa9a57061c0c1817302d634ac6f4514f908220a48a5514d906e0b0c803514b908213b42ee5149881e09bc1b75147809e10fc41a51458f3a450e39387c4a28318744244ebd9ff63af441f513f814202ac6f2513d9bfa199a89dc7730eea214a89ccdd121a1436626a8ffd1b1636ac86c51379c0a0c441c7830c9c5738ac49b50c5a18a2b1a89ad0c5159144ce8628acaa2632c4c58a512f96262c5a896cb35166d44ae59a8b38a187430c5a25129a1862d1a860d0c117e942fe85f8c1ca17b42f461f50bba176313a85cd0b918ad420e8418c7ca16742cc64250b5a16a324a893d0c5159944968628acea2472c4c58c512196262c6a88fcb131639447659a8b3aa2372cd459e5119966a2cfa88bd0c3169144568618b4aa22743045fb5111a1822fe2887d0bf183d443685f8c20a21742f46205109a1763142883d0b918b144168628ad0a207430c5a65101a16a3252716ce2d14b143fe8418c7ea1fb42cc6434e299c5229c287dc5470a920dba87cc83b21be15cc2418de6a1ef0e941a0840307c543d6718807500da212441985e70d7e1872879c75b0eae3ac40c250f18eb61d5c7588182a1df106420b8852a1db01340278602a1d701d41a58182a1d3409c0e750e7906e0acc06980f8a1cb14342838deaa1c704343468834a1c31e9c3e250df907615e46ae8572a1bb20d486dc1b71071435636590d4a1b3358c6f350d78df6135426b8db11ec143563ab87eca1a7079c0f5884f107a1e9c40050d19ade37aa867c84f074a20fa84cc83b0ab64262866cecf07d62012865cd5d1ec543266af8d611ec5431e31e884900de389a73cc5570af5389e31e900104362122733c4ad0962379a70bc42d106538860f785cb107938d63cd883a9be7046427888369c3b190431e8fac9c6f20d425184ab0d021a246af8de69c67035c6f24e259c4a2742714ce291c5b38b47198e1f1c7a38646678e1b1c6e38747158937126620e46f98833009224c26f9ce331c3e38f470c8ccf1c3638dc70e8e2b126e24cc6f98835087e24c26f9ce331c3e38f470c8ccf1c3638dc70e8e2b126e24c46f98a33144a39d405e89b09c6738cc7118df3146638d44e84e339be628d47408a331c662822712ce251c4239d44e94e259c4a38ac49b8e1d1c6e386c6678e191c7a38844db4e2b9c56385c73288f911ee399c484885f121537ce6f98e271cee278c4f08e7913f622544fe50c590722b0c0cf8ac4a187430c41f90c510822d0c0f58b40a187430c4278b430b922d02862cb4320322d02861cb43202a2d02860cbf11bfa2fca85fd0bf106e30641638c1aa17f306c7ae8c18a17b30ec7018c3ca17731348328c4aa173314c7038c54a16b42d441f8c911d7a323a85bc7d3107d42d66488ffb191d42ce6408ecf190542c66f48f6906220dc2857c4671bcd42b67b48eaca0f301d483c50ab9d3a424a854c01f10ca0072853c03710a1429676787a71d4d428e0aa814f10a142865b785e916e1427e3cd87c2a13b1e9c3e1509b811a025c815509988d215da84bc5911079425642485e708a6188a849c7eb07b5424610a8840a11f20dc71884531fae02444195085907e16b4842508d9c02379a845c55d034e20f2844c57b1075421e64f8ca0a10b155c7b14fa99f5220ea841cc791d3a31ea810c557204142060e8883ea0ff129c41a507d836620f283dc14b028e214283cc34b030d41de11b8850a0eb20fc0fa81a703a141ce2bb84250af141c62bb85791c762364787506f829a05646f4506d868e37a2835c19b0682062a82fd05f109d41a64d8848d1365419e1b98d3706dd40b6816818aa0cb0c843968846a0c7212431088e50c3d41862148832a0bf1e9c82a505d9d9e415282dc7b320a9416612488611d3d415e70e8e36a0ab200c4274f1b8bde3c6a829c851007a058a828cb6f0be62dc2827cb7d16fe08cc11d8850a09b179c419503da07a40e2825c2bd20930d041ef5047890a122c6f350458f4e201a821c18511560632820ce3100ea40e281fc805109d3fce0f081e51fe6210281ec84911ae189a81dc84f0ffe238c40250398c42212281bc7ff109d40d639690339daa20e2809c4a51069406680c9012a063139c41b4d4786e60dbc6a38d371bd140be32186f6a05b219c0c3502b85920b2c6f2502980da04d40c150278196034c6f250258d22408e76787c2a04320f42d68592a03f05440a48de8a03b069c2bd501b8c1a185c429501983ee16d441f4ea989463aa42218846a02f1ab436986faa02b07cc0fe8841202716ec41e501180ea03ca807c67f0d0e379a7abc0d91eae3792806c6fb1b2e1bda666c84904ae333412c500b8b661772804c83f03b2073a803c83701ea220c07b5005906610c446a842aa00720dc03780f4a00318f43238fff84ae2122759c6c31d653ff626e88369f1f38c403680711f1e21227fdcff90762213a7fcc7d9075a20fa7fbc0fd106d3fd625588349fe713b441b4ff18aae15747f7c1cf107d38e609b8e389fdb151c2a688391fd704dc0c14fe99092089c12b4fe7858e0af416186f71fcb18f44244fe3909e20443d385b910053f860f182bd07b53f7e09b806d1f393f7610d82569fb7))) (q (ReplayFast.packedGroup 6 0xdba8f9ceab23c939965d08b9d176e2ecc893912517ce2f947328e8b1866442a8f8c5ad0b72433a8f7c1651bd147b61d083a923d7213c2d9883ea3d314d40c151e78b7a16bc86751e58aae46628f1cced1bd20c4469e8376a3c338ec061907ea2f345048bc8d8b1b4e379a8efc04710653ee61d2884e9c2f38c48a051478092451c4194d4f811e026c6f25155908e10e48aa8d4f1c2d354e6a78d531f7137668c58dd92281477637c8d9d1ca9476e7e08e1b84ea211a82bc8490d7e19048a04e85972e2ec2883cb97175944265b98b809c172dcc5c2512da25a382a897cae9225d3dee5748f7aa17742ec56c50c5a18a2b6285cca771511443e53b8a8ea17f29445314e8394a229a2712ce251d0539ee73d8e829cdf39bc85f910f217742ec85c91089e473c8c41d50b9a10642e2838d071106d420e8419106a1af403486b5083a1063a127d3c1391f4d420e8418e259c4a415a715ce2b1c3539d67158e749c3f38ac70f51c39c56470a737ce2b1cdd42fe71590bea21f38ac88750bb9c5642ea884ce2b221142e671590b8a20f38ac8834e859c563a12841ce2b2105415e71590569c4b38ac71251d98dce1b928ebc6e70c9947563738498a3a71ec439851d18fc215aa8e7c7e10ed947360ff827ca3970d7c13d51c986be05128e3c35f045d47161cb823e9c471f7c2fb4e1f9c3e388a8e1ce1f13d539d673a91c29c37386c4f351c39c3627b2712ce1b1c4944068808c9aa227440464c4e1398d2384a89acc692269442e8858c60a22344448894e65a22230aa6fbcbbd1bed44ce5de91329cd72eec8994e6d97222e92667cb8f174944665c88ba69c1338245bd50c3a1862dea88fd11f22313e2e7c59118a22b447c88a4e719f16445287fcae315ed3a065718af89beb2a646fa510d95324432714ce29150139de73b8e809c47388c87f4e1b9c36273a70ccc9d194139a64848e689ce7242c73450fd921243f271ec90b21f942f685e8c5ea227444c6164e8ba22630a2860d0c1184d386e70d89b69c3f386c70f5101991a440285acc8b2169384e6388e12a26b31bc7094e1598da3852885cc35221544465f491109bef2f446fb5133979e37da74ccbcd1d31449e5e58e989d2f2f2474b5125978e3a5a74acbc51d2944165e18e949c132d8470450c396be3822708cb5d1c2144a65ad8e109c1f2d64707511796ae383a706cb551c19382e5a98e0aa2332ccc88c51159662446288dcb2f2235440e596911aa23b2cac88e4f8796524472895cb2722553e36592912aa25b2c8c896511f9622447a7c5cb0f223d448658691209a972c2c89051239612448a7becb07224544be582912ea2632c0c8974e6f9cde44c27bdcaff226139be5808e6f15cd42fe5758e6f9cde2b5a887ce6f15b537d65578df4a21b2ac46fa4e93955a3a4a7c2caab1d253a465548e909f132a9c7484e8f954a3a3a746caa31d1d42ee85d8e8ca18b2a7c7464e6f9cde431285dcaa11cdf39bc5435109951639be7378a74a17329e4737ce6f14c1441e5328e6f9cde293a742ce6f14a53a265188e889d0f28bc7435083a1063a12741ca2b1d0939be7378e82a10739bc5164e8194163a0287fca091d0139fe5038e7e9cfb281473f5057a0ae39f273dca011cf939be7378e7aa0af280c737ce6f13c9389673789e89c3f387c7124e759cea3892737c9cd1cde26d2715ce2b20ad3a6e6518e9aa167329474d4e6991ee39a287ec8f91cd1384e70990fc9c2b38548594e139c2643fa70ace152105442e8859106a17b42f485c510ba216442285ed0bd2175442e8858f88a17b42f47c2510b9872442a85ecc3721794446888910ca227444c88750c1a18242fa888d1111ef5444e8898f7ca18343046a55111a2223032889d113181543068608c08a22344447c55113a2263e32860d0c11f0d44465f79110a2272fb488950c197d6430288cd1192205446e88d9114a23b447488b512ba25644a2896d12d218537d66fa91049d273a4c8924e919d22449a747ce8f22653a367469134a18b431454e8e8a9d0728a47414e7b93fe39ea70dce1b1c7939be7378e729c37386c70c4e6f9cde39c270dce1b199d39be737896f1cda24d47354e699cd2399448650b79ff642da8e0c2ab0d1e211a838d0711075435e86b88369f4f056c7d34f839f0620ea754cea910693f1e7688fc69e2b078478a4ef79b323bda765c2bd1d95423e22a908ea1a707a486950f18eb243c281ac72b2069402e80588409e3737f478d5073a0e620ea79bcf3710813dc64158f70a19b41943974ebf89f23afa854d0a910653fe67fc90cc9f273e4c72651bf9bda00d28dec1d3107d46ee0e6883ea373072441f51b7835a20f28dac3f5109d46ce2d4883ea363177442051af8bb621028d6c5a1107d46ae2d1883ea353092442351a78ffa213a8d2c7fb109d468e26c8836a343007c419519f803620ca8cec1631071466e2c6883ca333169c41f51978aea20ea8cac5951079464e2c9883ca323163c41e518f8af220ea8c6c5771075462e3128848a313187c42451879c0e1d128c2cdfb0a05460e6ff8676a3030fdc427517f839620fa8bec3f3109d45ee1fe884ea2f3188c42451778c4e21228bac609108d45ce70187149be337c4042517189ae20da8b7c4d5106d45b626d8836a2d710bc419516981ee20da8b3c0c7106945962518834a2c7) (q (ReplayFast.packedGroup 6 0x4d5641a8137107648ec419535390524d460d78840a69f210441d840b02c249de7268e3b01ce3d2c8c6530fa61e063c424806d24ee20ca9a6cbab0c322ea28e6cdad23153346424835506ae0d341a08cf519a23da40bc90a31a5205ec7d68e1d239a09e2729d19f1ca63344428534b9b5a379a6b3cd9f1ace379c3678852a1470c5485153499d3a3b3c3e05347908e39348cf91470bd245429a2c10703e24a1a9a1c131027237a29a0c341082207840cb83db1fc20f8c99990f7058e0fb441f86ff212206bc7d380e922b220ec41e8183031e155c454918d235a1e7c7754d018bc644f2883c83b106e46348b1855723d220fc8b783a51eba0f7a74ad1051d2a4b748834cbd997a34044284ec985863b2273bc411067e42aa93cc1e324f220ea717c8370d86468c77586fc9c5338b45398e289c3f493470f89fd13f638bc73b52dd977e4b745e0533f980a1a4c603533d98ba0d0c62d4e2d9c5a4b5e5258faf1499493692688389cef470c73b528da51a4b5c423533b8f4a1efa99cc7a71e094cde4699158a66b26c491a89b2a6673af41f153319b9237aa996c7610ec64cb2994c26d26514cbe3a6874f265b4c944245329a6522122995cb6f044a2dc2874d0e9107d4ca60378fdca64f09c413a86f6a64b0b0c1ed532399c63792856d0ad109d4c86419931f8436455a6adc2c11bc945ae8b58d5b20c14c7627986f6a6370f6c2798fe6a3eb0f6c27991f4a5371e9c94d531989e64c4a98bc27106dd4c561b988b906ed4c4e97f836ea43f211c31b921ea623213c94792aea61b4c3441f530f80ea063a986cf1723314c2e9529192a6131f1447387c2a60f211c83292eaa60b0b0c4244e21a02a38826e3cdc11b8d4c0e15982c1227d4c067658846a527099c94950118586404297fd1db0ded4bf63d587bea5f738c48ab52f98ac2463297bcd9d1efd4bd619b92f382e6061a978c8490be64502977d16f1ab245c2976c837089a11f48b75291907e068c94852eb84da0d141b75233a466331a974c17321014b9e5bf88b716f94b965b7822b16e14b8e56e8aeca5c3308c61292df85aa0b4c6f252dd975622ec5d452db9dca1bea87ed0fd083639a296cc84908a64a8a96bcb6f0bda2dc28b9c5eb22e53cee8d488b51e75395e42488330be6395a96acb7f046a2df2759ceb31e4e37fc81352d38ab237aa968d0fd083a39a2967c35522f54b367fb887722c14b2e03080cf1fed4b2636286bf0d864b1e8088848a58b08948ab52c381463792684c0a9198a37946848f3ca527012c94952c18b8a1e9c8c952bf936212444d94f57896a3d5a951c8490c6e4a8a95ec50910653d5e7ab84af257737fc6f352b98e461eac3e252b7863e3ec2936c31f24d94ad6031806b10a14ace61186df18494ac60568de4a55f3b9478c52ad8e9a1d846f552ab8f56464a710ce21109d4aa624a908d1bc94a9628a92a499ff2124132837519fe4572953ca5f20de2972775cdb11dd54a962888deaa547179c8a052a18c6e1a2c37b529fa4d219e46f3529d88fa20ca94dc84f03d220fa94cc68b205d4a5e41d88370d0619e46f38f61231a358c8d15295896a12bc6f3529380762142943d28710813c3e2368f0ea52305ac840528fa33635848c9528d96de08745b8528b950a05d45415289911a4242943c19b08164242942c21b00e2455a93fcd5d24fd4a0e6d88de6a503367c84b527f9aae425a93ec83d0f5a367c8cd527b906e409c8b04f119e2249e62388836a4ef211c322921ea4eb20f48238de70ace4652939cf69198e3f8a938c5230a4237aa6e3cdc70f7949be3488fe6a0b34164423526d84da0dd2935c79f0d7217bc89e52699dca48aa8fac2bd058e0b0c42486911d963f9c37b88470c8247d2933cee50df949960cb831f06f5498e18f833f1d92211a72acd9f1ca9498680a884ea30f18448c3525fa3b6477292ec84704da3f3292dc31f108d49661098ea2a2db20dc35a8db122d9495e41b8e671ff9495641b8e671f95494e207831f04e23b52928c63d23b9493e23884751e1a20da926c931228e24ca925cad321162b52924cc65198e318a917cbab175248bc3078852a48f419439592431e02211a867c5b10b7e433a922ca5f02a62972921c89f2339490609d813722c648fe23a8832a47b0e0c10f8f6ea0ef08c483b523b88ea10f48b24ee58dae3b9291cc83d018a46dc91bd159246b02d40578de4a46737ec7e2523193c603544f0522f9756186c5d4522d96fe08e45be522b8dfa23a437c4fdd9fba2122914c84f104a1e9c7f187810f8935a66b68d6923253bae6af8eeaa44f1e9c84b5095a0364252912d0470f5a425a911cd6d243548866b5851d24353cde79b883ca3d338c48f4521f908e10f42f39150a43b1eb46f3521b8e4a1ca46f550af88ee42ba90cd1f11c9d485e3ce87290bca45ca82dc78120b548563a48deaa42731947e28c629f6f3edc41952118f7a372c3e1520f8d6648363b387eca4171a547ec4fb7887a3eda904c319062637a2903cc650eee318a902c7231bd5480e41c8de9203e0c4c8ce4efb8f3a1c9c77d50a384463dba83dd07b214637a2900c06520f637a40aa814f1e1147fe853919ca3fb41943de51fb8f461c943df51f98e4a1eac3e051e5907e3af48f891e49d5720fc75591989ccb2eac30a8ba89cd72e345c48e6b1cc947de13891f5863e) (ReplayFast.packedGroup 6 0x458a8afd15f106d348e69183171be93d461a683311ea14ea621e84431f254e9e5c992e722114aae95292aaa74b0b3442853a3907a411c8c84f6f862e3dba9d0cbe52221432e6ac90caa73f41943df4e33819a38ca9cec7ef0f854e6e74c911117ca4e668928e9725ba2eba8afd15f11263f5a9cbc7cf26dd4e563d286810f854e4e4548538a723411c8cd5227a44e20f29c7d0b721013a962848ea49f7b20947de538d89ce11bc8b24ed3868a3b4a9c5cce11bc94e268c98da323294e1e69f8d3d1d594df641b84ed26f94e1641b8fd71fee0b048135383906a1a342798e54a70311ac2769266a6ff1b0c41b537d8d8645ba85ecc31217a319a9b2c9b1014626ca743ce8726c9442e542851f150544465f391111d16442a8ebd0cd0c92475c399537b8cf21a0c6f3528d835e06dc41e9339106937ce6f991aca5cb4b949468832a21730cc88553738d161ef4392883b1d864dca9bcca5f254a29729bbc7ab0f8d4dbe41d936f1bd539568b28e5520254dd636184ed0ded492e5698ad52496158c41f537390761ef490d93718ab2463a9b7cec30abe463a744c6371d114db66358f7922694dae41e855723294da62b79096a11b121c846536785763f5a744c33f10914236247908d246941b619a906c9beb0dc41b7833b1ed139be8b793611ff949363de8f2b1d3a4c929aec34306dd39566ab8e550df135266768d48a5df45c4977935ca2930cfc8a451cda39a1c02735c835055201148b34fb39f660f9299fc0431d5148ee91d8834a67b4cf499f8e6aa5af4b5c9268e6ea1074b5c92690829c5338a46fa510d9c524432715d24d1c5539d69268e749d074b5c7414e25a49a389270fce1f1d11470e92691c2a2234cfc88850bfa5ae42fa885d33d221542f699e90bc9d174cfc74550c1a67e430285dd24d25ae42ea9b2d2d714a94d8e96b8a569c5b38b453753619abe36ac6f3535f9d9e1efa9aec6f7201a1bec3419282a6b7451c41c4ed7a02a213c2dc85b3107a3b5c41f53599d3a1f949abcebd07c133de7728de70fae3c6276cced91079332e0c1818b199633dc428534f906e399c8d153498c7218ec1b753478c6e1bfa8ffc7ad1d4137ce28d851710a53dc603782c31fad428e7188453260a3f5a84ccecf0f4e3ab29a9c6130c16214a77fc84f0f4e469a6a4cd491dfd4d169a28838a35720fc8d588e123594d169a2883710360d04414884103c2203c427840b0336208c9a9883d2132428c41f8f71036e3e9c6f9883b106a11c488350a3a1324d4c41e9345106e20a44209009836e20ec41a8557247f11c48c652779c6211540c14cfb99f645ea92dc63724b638728edc04310694b6696c8832a43f0d441888376a13320a442090991f5b06dc41a5099903620a442081e1101e213c74e90f7107e4d1441b840b06820f6c7ae9353107a066c41184e91f4e20ec2ab8471211247a48b7534590360d04414884103c2203c427840b033623b4411883926a620f49a28f71250e06dc7d38835213201d4036884910663eb474e87bb07c6487c1f693149f5b206c4148841101e213c0cd840b068220e49a9883d03c24d147b8928710463e9c0db8835213220ec927883f1e2b155c8c65099907e20ec2ab8e2103c2060c0c788a9233246cc9998db71d3a42648c6847b261f411c6f387ad1efd4d1641c9353107a20a4420880f109e206c0f093450682102c0cd88ed1046045c0898df3021a20d4987834d06ae0d441aa93431e2a41943dd8fad23b6080441d9277247e060c804883321460f7c1ed83a5107e155c8c68e3b08e2394c8ad8d3319a6478c8ff50a390660d040c1835506ae0b0c16380e71092394c851883f1e2647a429b914119a308942f48846a14705ac87b8d331ed1402641d84750a123c4c8cb883f21160e9480480e107bd48fe41d88351c6201d403680e9249e212441983df22b2459493583a5208e20fc35685570dfe465c6d68423231549de41d834103c2102c0cd906b031e01b4074883307be14241d293419e2620fa78ac839101e213c414882311da206c9a9883d108237cc9878351069a4d0c086834103c2102c0cd8f151f5a476c9a0818f11da203c42788291082102c40d81e1068220e49a9883d1be60434411930f1e2a066c7d691db106a4d0441d8351069a4d0c1aa835702264d1493b8f6923c605b48ce88511d5200dc91f5341907620d4718807500da03a4927884910663d2c8ac916524d61f042c390470f56465c35690e5084618448c552779052210441c882311da206c407884f1be64d4c41e930f10760d441a6934306aa0d5c08981e1268a0d04205819b030649dc1ef83db1e960e94699883f0aae3c4c8c685091c76394a93bc8291082066c41c880f109e208c476881b26a620f46f9930f06a20d349a1834103c2060c454810d106a3c5441d820108163eb48ed835506ae044c08b934505860b1c07388490dfe49dc1d283bb26823dbc23a8833214633449a35277906a0f8c74e8d330f82394c85284750da6456493590469e2b0d441a693431082102c0cd8365062e42c418f8847021a20d41a081e10816066c0b0883b24763c54419806d031e33d493b530f9082043441a834103c2213c205819b06ee4c541b9906506220c5c4239355261e080441d923b106601b49a483a5074220fc6f4855719ea4d3a9a4c3e326923ab28f7c16923dd)))) (q (q (ReplayFast.packedGroup 6 0x4b96898912f15f6431492290bf21713cee79d8846a21b38b488692e5107e38a48858a9aa5cb38b4945910c9c5b387c5398e2ca497492c41d50a1a142211c97290511091443654a910ca91b142ca45c79d22c5450e40c8797228552268a39242a90f10147a34def9f5e4ebc03888a71d81387e70f932b944e4f6c51252e3a8d220ec9258ae5151a3a4456f8aef1efa3e1c88b8b77267a2dd47068f8d217244c474792e2a0a341449958832a44320ec2ab923ea50b4a14419507782e2059c83b8eb8a3f3161c8ac547da8fa43729e9c68b27a551f6a3e883f23f24884871c83d230706bc41c5221907652162ab918ea3f351f441f8839035e20f4804883b0d2a47e40db9481290a11d4234847b1066511441b883f107a155c41c8faf1d7a419439587291fbe488498691ab0b8617142e09471109e041c089926106820dbc1bb835719fa460c6d88eeb1bce438c3d686d5088210ec9ad93a310a646746f7815710a1460e08b93db0d2a1be437f87b71b56411c6f390e30bf2460aa42d47d107e20e40d7883d29073c5441d5481914220e2a3fc117212151f686d8835074a213c41c81af107a1e9c783547b8ab64632a3cce9d28ef1e6c1f15475a6da444aa39cd9d1bcd51c671085ad212141563f293329bbb37846ee9054a17b078c08b82bd1e2138f69a990389ce739cc0088e3c9beb37d442750c198463c9461252e7971a2e845d18b9325ce2e1a745ce8b218230cc85e546f8c2237aa871d3db21c6404a992c34b264951b67908848a7430d2475c54359d8a50d29c6c43d27193a5e5d98baf1d323a5c9d0546b865e0ce46f44d259a4a348470c9113249244d2a34cbe11c362f7a9fcd3f91091519e77c8fc0a8cb18dc423546386c23ab2a30c3430fce4ccaa2fc44f27c54e4640d87009aff20f43d68d851afe4e4293ed27d251e379a787c8371c763c3a6c7d16f1b1e39baa2ec1af1c8620f2a2dc72b1aa6211aa2ccb83224a2e7c5d95457874a075c1f154559082202c8055453832e0d341bb4f978d1e3e5a990c5470bc1504e41b86c128254c3e0f6930f107950de41f8f17286e4c328efd1df26414f9675e93e4a8a3067419f92b6a89f18f437b544d821a3b9aa25c33507520f7a870c80d21c151264079268a88f1a2c4235445a68a1a443de54439c6211547ce4ddf9bbe376c8cc544187420cbc1ef4ce199c23fbaa1fc84f1a4a0e84856543d907e16b42ab90851bc7378c8d952178ec6485a8cfce4d10c2467aa1dc7cb241d508e41a9423282a11ec8469012a873099c42854379b6e46caa1acf5d057a4f1aa19c31f04e20d041bd543186824c529c5cf5d0d960f7a68ecd1d1a2e4e2a930ce891f8149669ed8f1f24b15086a0f942124c150be78b91e4a1db3c7c0ca91aea097103c82553e1a27e4f84876542d81ca0612a15cf1f235d50a63d388110f8548de89f9236a84f1fdc915529b9e264a6a752cea5107550960868e50a84720d434a8ea8a84308149ed88112016507c41f85cb03ee20f2a07d40f20dd3b5e1018f1f1dae393a8edc47d08e2476c419541fa7b608148d8541d9c6201d40388837253a4df2a0dc74b0d7e1fb29dac8350d224ed2a0cc7ad0f7d505e23d8d00a82b10fc2218833008e211a96cc043009a4b62a09c45522dd4b6696c88469c37191470d4fd580ea3f526facdf51ed222f41bb51a5909e3c6447a91a49ebb3d741638836a82320d48239158a81f381c952540da03e41bc8c9540b9e4245baa04c3db280738c4a0154078dee3a24989530ba61620f2a02cf1f032a3a8aa01cf5d01e245baa00ceb903194ffe5ca92e717254ff619f9324a7f720fc6de87cf26194fe61a593f785720f6a9fad359117e4cca75bceb71bcd3bce2f98832a7b74f6c7798834a7e70e9482f53f1909e20f491387a71dd63c629f7d3ef107947ae1d183ab23d54fbe24a9096a7db376c78c50ed9bca44fc0569226a09b010c82690eca147113485153eb899a3f5a9f4c33f1e994f9e9ac83e127cb0e949864fe1882a3f829f1c34b10914f860519226a7bf010c41c53dd906e3d749a75363906a1a042459158a4733bcc91c4e2d9c5a29fa70fce1f26c54f6e088883709de04844204ef389ea3bcc420538189024e0267bccf7109d342604f8d08a403017490050a3a14620da82dc7bb20b545568aa8832a1b3436441b53d99cf220ea9e7d3cf106d4f1e9e38836a75b151c9d64fbd9f7a21029c6d38d10693dc67b888369cef0b1473b523fa47e20ea997c751265d4cb63b2932c9aa7013441c52c1a58220f2808c1e5202149ae341926a9af735ec6a9513786a244da879c75921e54f5e74e91fca59b4b3441b5243a48620e28f4cfaf23d13bee2868efaa5a34b4441953d5a11642029e9d3450f7948563aa9214a74f2e645cd93a717294f4675e8fb29b3336643e24f258da63c929e7c47d279b113c8b753cb826e20ca850d2e5214221229e4c1d9107d4f1e273847122dd43ee1b790fb034221029e2c83709d245ba759c6c3106e076475953c387a60dba9e0c52b22dd4efe42084f3277b21042d691b0a7774194395935ca77321049dbc4f31d454ed62799164a767213c80a8ea6a76321042dc91b0a75f01c40c44eed9e3e0674751517d909e3a9c467917ca7574eac1b75389a7123bb48ca53ad9e3e43ec9d5c8cf06e947068e087bca57b20ec71d8091257a) (q (ReplayFast.packedGroup 6 0x1f0a676cced19de4202814c82107b23c463489318a5c74b5c201884108ea20cc15e92e303ca0d0478894bd103a4962a5ec06d297a40a27f5c1971fd54b8e41c8197108211d441992e30f36525440e91b5107e079496b840308e211ec2348e3b28364c5c9d588472612535c41c88411d7a13cc90793bd1bce20f46d194d2a837100ca65884110721e6ca4a881d107e0f04a0d93db022a0424728942128aa4ef4a64883d06ae490c0238037108e3c244288695298e03448c792110a1614949cb91aca83720743cd883f057a1a448b087c3283620f42d687ad1d6d506e40e879b0d2248447958839292a20fc9218047108e1ca49b79397283546d641c8197074a079496b8403108211c471d879b103a0d0498b93ab108e4c2492791b4a5c715bc0f282bd25ae100c23a883308e238ec41c92e3107e155c41e819729960d041bb93ab00da3c4409b818f06ae09dca6381092486334c85352e39072100c4208833074a2074971936b20ea0f4c98b93ab108e4c24a6bc06d236b3b3c15e884109e63f5c8d882d90ff24eca971c8410b363a1a83ac3a5057a100c1f38841103a422c83a883d1082207434887c30b023a1a83ac3a5106607d483a8fef19a60324036832f067220e415e8403108220cc2798fd7236204549718fa529560dc41c782d907fd4b8e41c901f299620cc971919d108e00dc98488511d9e1fe41ab91b4a6d713cc776543ba876379a6e9d0971ba64daaa3ad475210d535688b94b09da709bc76954d3a486010c80753a5859e4e92a68ce8d297547ce41f85ad23e53cce4d8848f136546d68da8370a05340a479954cf9c1a52e2a66cdb320c5532e1aa826906e146d616c91b4a9930dc416c9180a01f011c8a38847201e404aa63cff7112e456aa62ceb91bd20ccc0c354c381923fda850cae51cea39f49958e1f14fa52dc5338a7b15263a4ca598af3221a352c88f90c3107e2c84918928b220638ac8948e7b295e42fc73690a0a983443c74694bb15da44c488e911729624444a5c8e0d1f1a44ac58f8f7b251652fe85c90c4a33f467c41954bd827e060a675d0250d22525c91552d783ca4b5c85e92d719d643fe42082bd104a210480c941f1e214a0e78f818d24a304dc41c52d790464b5a97bd2f70dfe3eae0f6883d1b623eaa97bcde725ee19ec37f52f783da20f46f3904725ed4b5e92792d6a01b1ab43808dad20714b5e31e8ceb293311c423d84691c765264427901525ae07a40f6883f107a155c80693db0942126c7eb8ff7212e3d743808d9d1bce12e47d5cdaf1f5540360f4883f03da20f42ab90150c7a11ec234900d1b2219ec2459250a01b07b441e949b0df640349418faaa5af2104743c4f323614946928909699d7208c67582bd08ea20cc85e806d1e222104a518e50a5c720e441980471c9a33d490150a1a1424b8a9d3d0a1274d4cae9958e86a497492c99592d6a1074cac8414e25a656389273dd32b1cf538268508e08a21342848844e0ba142382a861d0a1218542ee995924b2175431692590c4a21b443492590fe9d03492c8868e80a977492c56e54b9a1422dd2a34d46917c538b67168a949c3f387c53654b79c5a2a5aa5ad24b15bd52ce9258ae0a96342845bb54afa1422de2a56d46917c94e8ea348be69cab387c5354ceba49e33ac411846908f611c4a4c884f0742234472a93db09e642440cd88409cab1a44411863d08ea20cc238847b08d238ec93786f724a23f5c3568ea10f7e03142b78f4b20ca39541a38839228e501409b919d248e4e8aa4cc63d1c765264a4f8f5d27b63f5aa55c133027a37a2a40c3a5210933ae4118ceaa953071c58f4ceb99d62104a548117082a5202a54cceb249e1a4431e884108e211ec2348e3b29524f6c7eb8f5d2932213c2039481a9024242a39cdaf28e552a631e8e3b0dee47747ae86bf1d423f5c74e820d07c1529680b8f251bce19ec37c4ceb99d642f423a924f106613cca5254a799ea37a49049387233952964128ea329470d047f64ceb904a11d4419847108f611a471d863d09e61a4467586f723ba1ab475087bf0ade3ca4832872b00da20e44238fd7008e031492c94591caa0cd409b948925b746749d1d06f2745527e31e949f25b5528633d8d90a93f364433d9268a93b26c4715549b8df640346d78de6a9333b9496d84a10e01525e7928ea69a5b0f8469683de99d7208c9374ce999d233ac84052db90264b6aa4acfaf231d51664198223027a455a90cd21910814cf641d879b28f54446a348b8d17122e8c5db91271bee444499e8be527fe51627a3c4031e8d524e7818de6a9231a2c7ec548f8dd646ba828cc2f25664e6a714c9cb1c554e6ea34939a9d2f01d40c34e9589da20bc2f04e859d0a3a529cdcbb527354cd641f80cb1fdd41a683493351079449670f910d1c5a492c8509469152a3e145708af31d0244548618a7314da29f45488f8915be2bbc890910322522de47368e8314f62a347468add15da448c7c3911716ee2e345d0883925ca3e347068b7517122e745dc8df7224a2e0c96e8b991d2d4b9692592e4a24b387c716910d28d2428492590ff152a3e145708af3222a430c6678a7314da29f45488f8915be2bbc890910322522de45c58ba1226620e47418a7b151a3a3456e8aed22463e1c88b8b77170e2e745dc912722222f948928bb517322e0c5ba8e0d1f1a) (ReplayFast.packedGroup 6 0x4ec46635423a846331e201884ea84720e49718835036620f40db8eb7108221b471d93b10b721e9c265927f08062334a118cc71b1a3e5c37786790de61bac9bd916719ee3bfc78c8e011b6620fc6ed8ebd03ba49343e28dc9259a37046f58d6926e137066e08dc322ed4b36423831f24ba3cec96682171a32409a926d2e3106a15bc79482c127c1331e41c8847063e20f42dc87a724fe50a46ca856f0f3a3b948c98eff1e3237446ed8ebd261637ac8ce8dfb198e519c9264cc79c360dd409c8cc6a84720f43d3927f0d164c246ca8ee520d23c6475e924d83ca3ca28e7d1cf0aa141a67649466a0071e9c98454679eba0af43805329a2c238cc93d943ca41b1afc906543fa0ca0c7ca238f2aa56b0d6c1ae92b4a4bb211c026925ca7031b0c9c052a9936226cc95f936525514b869708df921813486690943ea9b320fc0fa94d899f733ec1b8529b836620e2a5fd4bf225942fe85f94bfa97e3dea93cce7b217d4bde411872b0c8647743df52e39c7611c4971884908ea20cc03792f724f24a6c1618fd7289a4f6c2348411067e4fa49948847268a1f0c3de91dd20ca519a97bc47510664b8c424806f08e238ec42092f7109e204480181e5069641a48085003a5c6212471d847508d211ec23892f7109e210440882c3106601bc19f9329108e1a540f284f31fae400c80593b12842496441f924d1dca4c5c7f48fff204e08a441e869508ea20cc41c8137031e05cc0e08eb9203e0c440628395233a508c8db524d867e103c8a4906524994bde420847510664b8c424847108d238ec75b81e509e63a8c78f82c31ee24bdc201833f26523d2c423869526121ef441c9065261e452492f93aca57712e495d8e32a5ef210441292591f573ef49878838a7ab4f5441f529b822e4d9aa6ec84109e63dfe40b93b0a6534ca4424530f83ca04dc87550699fda394298bce1b04da1be496bc68d108d4b8e23a883308f611a497192d709364c5c71088af107a41a4427930f03d23dfca6e883f0aae1eac71094370a161e7494d5069907a203c913856f26714c5e97181e325ae4f6c27984110336424296bd2e303364b5aa6cc83f29b243a296bd2e325ae11a423d931720d25124427930f0d5a104434888391f564bdc9a38e1b108e0c7ca4bc34106dd41a696b92e3082211a423d93172892213c83481e30d2211d441994dd292e46d4a2084711c7620e40d7883d0aae41241d29225020e0d047a683db243e5254a3e8847262a011c18f835706aa46749b68de9240233c48cf536d9066011c69994591f2233047845225907a078c848916128e220a491285e0a0934b8c208846908f64c5c83481e30d2211d441994dd236a4122834c2b3058241a47ae92d708d211ec98b9449109e322497184111d36421c348847510665374a4b91b5192e444c9b6910b1c5a430461781e308e227f441c8a73035e06dc57d89c915ca39d48868e7d2656387c53e8a911d2652cc5798d4b223e33ac1df83bb074a0e8490f8b1f220638248fa8b51212244a407094af13c238ac73d8e8314f62a3474894b515de3df47c3911729622e3488c94e3254e37a485f8e73217242ec7478f7b297644b457691311f1a534aa71c8390d220c5c9a29312a3eb20a48fa4ceba5c611a423d93170822078c67594e1868251e2a69ce0d29722e24a6951b58ece46d2a6fcd0d21d1525e41f846908f64c5ca24884f074a4b8c20894970ae233ae9a28ceaa92f4b8c234847b262e11d4a4b88332892213ca6e81e3107e10447a78691236a0d047a34ceba89233aaa4bc839035e20fc41e9449109e0e9420881e3292e3a7471a90f6a92f5124348918f1fe20384848882924564094a4b54dd9fbe20e28dac6bf0f36206c8da54db86861d9c1ef54498d225122a6cc1a51bc94dae8dd8cf31fdd4c5e85e92e2a44b20f441f855703c6174c91284b9210a46cc9ac8525231d4b8e23d846910824b8c934c40f24d14b8e234884125c64c5c9b581e5105213cc8328ea31e3e1a4441c93d70f7e47d493191dca6d7079415e8eb710724c5c832831f108e1a543de83411e954c5e234847b10824c5c934936aa0eb0d04a2a526989e6100c418884f0d2249a29b5c83903ca210498b84f325ae11d4419847b08d23adc8d88ea31dda40648c3834128aa43ec1bb8e1b294a52844278fa5248620f48f88691214a51e43e154a19dca49a4a5086faa30f011c8a38043108e18dc9c153478d1a4d1a9b7d4bb1d1e4a2c85c531786823adc20782bd25c621042388475106638ec41c931703ca0f7c279900b1dda20fc0368137031e0714a63531790720d0475b92d7081e0af4971884108ea20cc23d8469109e521c41f81e528820f7c1ed94551d7a13cc74e93bd1dda20f490f931706ee52ac42383592912490c02193090d2a485c90890131e2e4dbc6d19186a14f3a749845487857a0774a434eb790522102a2ac06d1fd5534e5d1939aa87733b48ce52178a16485a9cdce0b173e4e9c5dc939a9ce739cc41951879bce1d3c8c35225907a48946f3539b9bee4e6a971c47510660794971806d06823fac41c52e390824b8c427880b08f611a43cd93952875506e7018de8a5c7210497190650d223caa971d2d70806210423a883325c61afc27988211d463c7c814941b29af0d04a5e541b908213cc41086bf08f611a43b3879b0d2246d63f6922b28e6))) (q (ReplayFast.packedGroup 6 0x383e70794b09d273a4ca594f859f0a52ca7c4cf89296939fe73f932aa7cf3a749f34eb18d863ac2817d02f280d4206840883e9e473c8c420538190164e02a19c197286532e665c8d08a97752ec420508da11a21029b3d367106d4d2e412934aa5bb4b7441a54c3a98620da96ac26f262d4a0e2a39282a91b523441d54178d0e505aa20c40328813c3e2358f0ea8af101ca2b504b83ca412a9fdcdbb27f53e8e7d78fa29c1b3ebc0a151259e3e153a88fce1b04f1445e1a1876aa5cb3a7476f4e859d0a20d28ded1bd107d522678f9488a83f4064a0f53f59d3a4fd2894c41326bd40468088836a4d7120c935513782a244da855cf5d2155397674e8e5ca24736cc9bd54bb8b5a393a994c84900ea0d1499454c1977e5302746ca731caa29f4a5b8f8529662bcc5338a7b15263e24a5a8aef22422a3474694bb15da448c88d9129295e20e47158e7b25ca447488b94b1171a2e84886911f218639b47c691251c1a4b54a5c8de517124e6c7009274a11b139c8d852e797424b9c5ca536780ea4d9a961d16721df43bc9614d799dca4fb2877c835054243ba9f6c84f0f4e4fb477f5275a25a379c925d0fd24954d2e348934a9aff35fc93a5127a24e4e8aa56d129295d43f687e88329d0b41fc46f8ff4a7334e6474294ac9e6726c44d98f3324db121c6f352818f1e1efa780d3db021a45627f4d33b1bcd417e42787d520bd4b76271848922b137de36e84e30df1431e8638832a0bf213c2e2905ea3bf20cc03791dea26744cc6fb92dd176d4cfe36d86350df1537642084130a8e103c27991b10b6620fc0ee901929ba20f43488403119a20e42a28f1f284620eca46879f267e422480e8fe9108e0c7c7809281276a45646a68d612892499c77288491eba1be4136926d1e523af48f691eb1af2227c8db80b5091e02c484680b31bce085c6d38cff1e863ffc8ae8ccd1cb634ec95a8255207e47143d18e591aee19247308e230c9535e62078403119a104c7678d7926bd4a06a6e91d7a53620f26bcc6fd24561be47ae8e1b1e523af481f8dc91af2475a7f4c83b0b6620fc41e9423081e13cc348933f203a42243cf81dd2032233441c84131d963ca48f5929b276a456491d8d61106651247728849262e1be444f806f0bfe3fa49af9427a46e46da99fc83b284652342d9883f03ba406441e840f119a20e478f84131f5e14142848833267e490c832831f062e0c441b3939f284e4d7c42387a310923b2c6f5806f1e52381c7f491eb1bd2407c91b81a3236d3a2e7188ffea8d34dec3e151059c164e9c5cf8bb5175e4e6488294ada95a51a47455185908213cc7df4f2f9e5e2102877c0ad22cd37566ea8dd71fc5434641d850925a71e6c8b1549d8d5a1ae46f3533b8d024ceaa54d4a9164139f68e18e7d2656299c7418a5d1cf606aca4e4d5d8e961d7c6f551bd83b2033c0b891bca84f509c3df50819d7242046f454c3820a530a840c3af2101355e6ab8d5d232142fe73d90bea65309b47ff5369890611b4a3953ef91d6212298fc045263d364641a888922cd38ce35f944ea847508c41d50af8cf642ba9a5c6bf0c7a4c72987d0f50305389e7ae86f6a44b297ca078a5ca2a739f499552fd8e4a4bf28bad17511aa454a8b9c72922e53cee7cb868b1e7541267ae9140a49b234c8095423a846209c926534780da3fb26d0c1b71d4549369718835107206dc926884125c620d46d08838a49b4934a1192e3106a20e40db878d1c9d4aa64d889b3015a4aa2926d2e3106a20e49269150a01b4034424524da49a508c9718e3b268e4124912863d10920b0c03a834b2022389c94e522583ca38ec971924d1072508c9a39049106a0134912883311b211f423684832022212477d930f1e3e151c2a58543036e06cc8d8883d09ca4d2c7188e331b224fbc3d694670f86367c9b44e33907a212477d846d11b220d471d8f970dde4dec8b3903d0c224d4c2498e3326521ed43d592d2a653425c2b787c49c6720f439187b91bd6156484b53ef9c7611f48b0883d10923bec241846d25c620d46c88d851bfe50643d693ef0e461f0c8b3856f054e4e248138e33265243448d94d91909236446f3903d201a36b46d98405109e1e9c8d253ef907a1eb49f7534b907a404442481e51fae3d741e2903d0306061c09c934b26f636cc305861126a647cc0ba8eb91c0a37ac87785590a1e46129a5d01103ca3f5c7ae903d107a4d2ca33883f23e636b42ab9280a7df1f0c2b793eea61f4d1c987522583ca20e4036930f1fda0f140db914b1fad412692f8834a36b363441e534790724b8c41a8da1836620f42dc8cc6a5a74b4c8c75323a64643a297bd40f23394d2e7eb93851eba519c6ff934b20794ba61d492e8a49b4b8c41a8839249a45460db8840a49b4934423942325c620d4395868b0f7e4c3c92f915108d6132c8a5841525ed4546423864303ca38ec8089151106601b47eb83c51fd94546424884708da179c8a89175083e36846c892a2a4bf4f6c08691b0a49b211ca1186430d16493420794230ba2211c39587bf0df21fdc663524d88064934427507983ca41e2987c4111c9d4b360ee9384a49b190c395868b0f2a1fd43df4ddba686500267bce3b1f5e23649424eb19eba1afc758915ea50351cc9408de6a84720e40cb94229b1b06cc41a5423a5c620d441c81b703663adc41e942327b6) (q (ReplayFast.packedGroup 6 0x7947a6d2c91e994a8e0cb8f5d0fda07941eb8ec928ce4a8ca2a8d9d1b5e3ebc879d0f9106539860f288391cc243cc0cb834310761e6c40e8847261220d4345943f1f82481440e8075256a4dd47eb4e6190761e6c40e8847261220d49bbc2c3240b21243a58e58a1e720ec3cd881d2922211a7a6c7ed06823e6e75e83e6a5473f549518f9aa3df065c67c837706220c5c8f74e5b9cb621040ef8f4c9aef21043cd90911dd222bc41f8f151079396e41c881b1cb635dc4239253107643cc9718fa310363c8aa4ad3d70f86490c711883c9e471e6c8c684f3288a1a44a0287c3248e20f42c38f23036e4562879c8391cb6206c6bb884724a6206c6bb88471cb620d415481b721e65252839c06d106638c4424883b0f361fb482091411b6637842f885ef20e6388c2ac92051c8d41c641d8557277a46342659070a92b51f441e81e510761e6c1ea92c9292a1fb441f83d326ee212431e81971cc238c40369041228220cc6d985ef28d241ca879ce5b103635dc423883919cb0d0c41d879b199a1d1c15e8ce525c61a448b1918d1ada3cd2672c343199a1d5c424883b0f3620d415481b719ca4f248794e5b9cb620e29b4d3691065396e0f28e5a99ef463467b918e9cb720ec3cd881b1cb60f546bb884725921fb41e990c7107e442c0cb943f28aa4adc9e18f431cc220cc4248e1b1c6240f493591411b6641cc8da94698ab6388ca34510b903635dc423883b0f36396c1ea92c90fda431c41f83d322164db49bb92f9106a21246838693054218f49ba927aa21720ec3cd81951cc201d40db8849269620d297cc83b0f364b243f6936d28fa20f49bb88490c7a4be40cb8e611c6201b48209141106636cc839855b26f54be641d879b25921fb49ba8fd720e241042ac8de11e694dde03a901126ee3982863c3d31076206c3cd87cf0fa23c3c9bd93d70f86431c76a945504da4e8c419884924d651ca787cf0f25f1431e41d879b1e6a157c8c6918f20e223648639374a6db4ee427994450d221e3c37b547d906a01346c854958b5a155ca5a90709cb7079472d4ce5906a01346c8883d1e26155c67b918c9cb70d0c41d881b1aee211c3cd92c91cb6341c34993d724220f549638ce5032e20fc9898f4309da20d4150927aa58f20ec3cd90f3032a4b1a672c81b10764f5c1a1879b032e4c4c95b84ed109241c42af8d5c9cb74b241a1883b10361e6c72d819507aa4b1c7a18faca58f1d5c96390f09cb74b241a1883b103635dc423879b1cb620fc1ea90f3032e50fca2a931526ba3d0c4198cfd04e620d40268d9122ce20f473080610fce0ef46729495031634d4939c13124e552560b3816b10a249cc6628d331e7933966728ce722c23fc423e918c9cc339848af51c5a6f611b499e4e5b8686206c6bb88471cb60f548794e5ba59220ec40d879b032e51547a18833106a01346c8883d1e26155c46c918ca1e720ec3cd90f30eae4b1e7d492c6a82f52ec9dc91b49aef07946bb52b5907650fc7694d779aee4ad47a6c83926cf20ec3cd8195212206dc0d78ee9106a20f441f92e31e294ad641c92b5109235dc41d879b26ce0f5498481b7035e3d3441a883d0d964b8c78e941724461fb43e68e22a56b35dc0ca883b0f360f5495a8e5aa6cf20e41a1883b1aee1e6c0ca83d51cb64d9c424874b24463eb29b3d36700ea39867d481829aef20e46bb884107aa396c41d879b1cc2065c8e28f4da5463f5a711c7ad0ab6379a730c197256935de42083d51cb620e441d879b261235dc424874b2446396441a4d77868620ec3cd936700ea3ea40cb81829cb30d0c41d879b0366515441e88330f5643949b88d5ca38b3ea41e98183254701b44198e3125924a8a95acfd51f524d9a72dc83b0f364c24964868b292220e49eb9211032e4f0c70d93750e023f5c6ce8e3121ea01d4036884910661d2c87285e7239a43e2911c83b0f364b8c34a8f1d22c6488c7954ccd832e47da8aecf2f109d43ce87890f31e3e05f47a28fd69e871a449eb931899ff08948544e9b9022400a721d3591e314d5e9ab8f18a0f741ec41c4d419a82460282dd42920b6390aa3ad4751d3534966928e9aa10f421c74d4e199c323a6a83bc183031a34bc83b5053a41241ee83d90529b4f0de44558370a4eb16b484650b38d2a211aa0dd41b24e13a6e74d8413216552de54894b6a9730acc1d183e09a134dac85654b18d2652c2a03d49d0ded4cbe7ae86bf07b54cb6996932f1bd54cae07083bb1fdd4ac63e7920ca6cb26c44d99365256152d642084ed2361404e68b8d1b276536b6753924d9a72460299bc849266e493438188d71b5a11dc89e53378d5a1ae48239336a49b1c0c9269140a15f3d741619038a74f0f3c9d353779e3e3d127f0c19d1fc20f6c9d3cf5d1d0b3b2c7424f7385663dca742c847063e4c4a99bc835266e3a12705ce0b274d4ab63a692ad24364ddaa3ad475109d3a1674290af202549362f78dad906a40f46d69411208e4932a59c61120794e769ce8e4ea963386c17086f6a5bf45ec6fccdf925bd52be96f8df91e493a4e7ae86bf1d7e2122698cce91a623a4a9d1ce1b04e24e42749cf691d2637a27c2c6eb1dfd3a4e1878370a0873ae4821531fa63e20caa5bd4b71d2538b67168f849d0752dc7c24e1f9c3e29f272ace5514f938967128e829cf739ec7414e999d324e8a708ce11295d) (ReplayFast.packedGroup 6 0x3ebc8444fdb83ca060c1a38fdaa6cf4d9c41a53a183b24e826a9d40f233541de423804720b241dc7e64e93a032081c727541790921acca0b87eca74301d40c693a103054e3e41d938f0a1220cc41c85051f5e1e6c40f9491108e011c7498d5323be2124906863d0d7e3a5479a8f0d258a3f4a74ac69121b93c3641d85091e19354e71d92bd231a20d4279869126421f0c2c092fb835e20f2749c83b271e14244198839103e1e6ca488847008e3ebc0f287590a8e3a8c8c28e93106a1fb495e8d8d23be20f4424863d25723b0c6f08fd32072089497d538fa71e083c41d879b1aa63a5415e82c310924d2c7a68f1310793a5674a883b0f364e740f28eb11fad3a566a9883b0f361d642a3881f1d2a525ca5d85389d6320ec40f87591aa61e6c2a38e3100ea14e4424920d0b3e463a6a9d38f041e354c9c7883b107e3ba440f879b03ca1d642a38eb10fda42dc9878ee1292f20ec3cd84d122c53b8641d879b27263b82987c81f10761e6c3ac883f1aa63ac49c78ee903ca4c3c7eb82bd058621249a590dca61f1fb485b930f1075354e41d879b273b38ec8b154bb9076165c2ce857d09a61fb29c7c547103e4e3ca5d883d230a474694d8834a71f207c2a3883b1c9e40647288ea30f3607943ac883f271e52448c28847106a4af475887ed216e47449ce8d5326ee4e14987d327261d4dde7969376a64f03940c091ba9e9b363441c530f8fda42dc41f915f03023b869ea918ea73b20d47278ea31e5e4e743f8883d1f2e1bcc3ca945b1b21474641f883b28460f2c2be915f03024f529c7c83f1076132c9c7908b0af94e3e26684cf27264e3c3f64e5f876e3fba6b2cd65107e422c2bf8d610b9a397c8e885cea043408441e4f37836606dc79b4edb9db620f29b3d15911b63fd2741c4ed0e0545d68ba8846a1e720ec8798e831082077c0cd8e3b1aed3a0e0f28e8321e64d9c770881d10761e6c27994450d22419498788471e9a4bac42486bf264e525a7a6cf1f03364ee2987c83b1c761e6c8b188391f5e065c7ea88490c6e0d049874ee19d0620ec879879b10723b8440e8e3b1e45488e845883ea6cf3a0c879936710720d0c41d879b1dc2065c7ea88490e9623ac9118f4d108d4d9e741881d107643cc3cd86911e561e2441c8ee121e206549dc4e8383ca20ec8798e3b0f3620d48b1809110663a0c9b3918d1f5e20e40cb8fd51092207441d879b0d7e50fc9358ed506821fb470d8183207a43d46d9884728d20134838d24310793a0e0f28835107643cc71d879b22c602444198839103a024c8c693672922211c0268faf1c46419439190e5032e3a0c92181b7107a41c499e883f1d661fb487587cd109251a49bd8f1a9c4720e440e883b0f363cac3e28683032e3f5442481b30d7e18f441e87ed207a1eac7114e8381da0f5c0c1536783ca20ec8798e3b0f3620d48b18091106620e49b3819718d60d0c539850d231a35b47d78ae5139620746448a9b1faa060c4248bbf01da038c077874b1aba27844fe92112386454c70f8e8315e64f4c4238b95199a4c540d981b70176396461786831b7e20f457d8b4f1362391ca348c6520e24cf49bc8d4b1c563734732883f16424304533927916fe4284945910314f6443c89a8a91217252b4a688f89218a2e2c5788aed1ef644bc5d08f7d225a44ac88e8bb71c1e533c8938b87220a385485a9101210e1f2c36885b920894f4e90d93d2a6cf20ec71d879b22c602444198839103a1d1c87287230f8a1eac83e50f3a1e620e442081df26cd43ce8798fe71cb620ec3cd881d1f81388e6f08db321ca388c2be4f9b9f361fb2879c839068620ec87992e3103a1e6c920920b108e065c67284f31e464adc348943f27de4c4a905c3431fce20ec87992e3103a1e6c984920b0d2a488c795874b032e41949dd88491c3601d4769937522be4634982883f09e6158496a8d9d1e4d3f9e879881d10761e6c7ae82bd05860f5c27994450d22212437b8fe720ca4c1470e8f1f27713d3666681970d224c1640e8f2b20ca4c62879c1e5107243cc982881d1076396c3cd8f4ca1e720d48798f971cc201340db947d107a459c982881d10761e6c7ae87ed03ca0b0c1eb82c107860acc3418ed723de0c7ca2a8ed51066386c81e8db3238947be424883b0f3620740f287ed0c7a41cc0c18faf026e463c4199469282f36cc81e4ed7903a3c7c76b8e4f282e3cbca5ed013264543ce41d9305103a396c3cd88391f8249cc41d8f2b20ca1e6c40e92110f864c147308f5d057a1fb40f282c307ae363441e94290f5a213c879836f297a386c9d188331b5e43e481e8de121c943ce40e883b0f361f0c3d6884903ca1fb431e90730e02060c6d78faf026e43ca939c19710714c169828838a6ef404c8b3530583ca4c147308835009a0d0c40e883b1cb61e6c9638197063e515498a92b710662124935875f0e964ddc7cb947d036e396441e9071107e51841f39273074a47c48ce92a526214dde3a58835103a20ec3cd8e590f854c160f28835103a20ec3cd93051f2e4ddc3e153059cc2396c9828343032e4adc424874b0ebe0c7c9ae8273262a33f441a804d107651f48b3883d1cb251841e191ef24e704e493951ef8306062c8ce806101ca47bc41e92a5198621440538ce71fe24642982c757260939864238e6110761e6c40e93091cb61a2c41c92a31f83))))) (q (q (q (ReplayFast.packedGroup 6 0x3bdc6a2883b0f3643c4410949721e6497c9838581231d4c1e3cd8e4726124c1a958cef71a8a20ec3cd90f11042525c7d792b1257a142441c8833287e477c0378043108e455c726919d200608a46788df4a5633f5487981df03b24f6c906d3bd107d3bde6a2883b0f3620844248ef7241a4ac496c9423080615f4427855b282d4b661a092d8a5ff50a437993b0a5b33bdc87888490d7e20e4a4b883b287e4ac4410879b241a0dbc70d92d927b6043c37d92ff1b5e437c9bd52d9907643c43cd8d451042212477b92b1268220e4a4b920d0ece1afc96c943f06ee0dbc78981b719fa386c85b92bd22c6437c8c792e30ab2483c9b9884704e64cd480c91b109ca4e8c4279417a8521f2c9bd53a39c36212435f879b243e0d341f783f127464dec6d99417207245dc4198e31044a52ac8ab53a39c3642dc42486bf0f363e843e1921127461eb46f58daf1b82398c6be87e323b21b8a99ac8471076157441f933527aa3fc46698cf90192034c4288f3922ce32e466280a91f36537c79e520f8f36212490686bf241e3f4c6c99468a68307749a052b190423bdc6a290f1107206dc95884030a5e4572958c82110761e6c4248ef71a8a142ca4b8839287e43c428488331f5e1d9c35f92d924864674958883f03ba141490690b7267a0f5c19c832f20de34f4a358ced19e24064a0f90a9211e526c6f094731d861eac947549ba0c6526c8c44d3da16e21243b38e051a7a3b0c1b887c91bc2386c9c39039283e423a99ec82110761e6c4248ef71a8a142ca4b8839287e43c47d787670d7e4b64921919d256220fc0ee81b70a0a483495e837706de386c99e8d011c6240e46f094731d864a943d58d569a03386c2848833107214147d788490ece20843cd920d1c9a455c6788d01108e51641128f6920ae213c2958f2e9a03212435f88210d1617a47e98e08a67b43c442487670d7e20ec41c92d90a0a14247d788210f36483495e933d28e640e4718852b1a024572a39c8211b6637849bd8e089a0320cc35f883b0f3639348ab8cf11ed2088c69988471f364c243458d0128e6519a958c8210f3648342d6855725624aac9cb4ef790761e6c77b94a72846458aa53d497107620e4a1f94a7107e07643cd83411a8a43c441090f327b604349d8884f28a6487c82192c9231d3bde424883b294e20fc0ec879b068220e4a2a883324d635148788faf11b21434283818303664cf48c68ef72592100c87952c9907643c4410925f283e037c8f88ff09def208442794290f4e3b942dc8ef6a94f20ec3cd8d4521e220842d6855724be43cca11918ca87309cca1c4d45907a4a6c878519f9f5e458a979d04303b24bca941c55b08da4222760d06f1c064a92821d34320853bd60c181871dea4d0a67bcf0b107d37c601f8df09fb703947f84ef7909e3c643e487cb1bd63bdc6f3538f9ac24222a4dc225108d43c6939883509e620ec97188210f361a447d0906510723aa4920934b906a13cc3489243107a3c8e8fc918ca17f459485f8f35291142fe8ac8d6124cd4d367549242a2234d6c8ce520f8f9a483a666c835107651546668833108e1a5491d5119874a479276ec83d28521e9c2dc8edc9c131e6c79592111b8a37aa738c83d246a125a8fcd1f90f8542ce41a8ea9008e42ca708ce2d15e6352c8818e1f15223e245778f7d1f0e38448868e711c1253545c691191cf629ec54694d115da44c47c694cf171244445d1939b269a44b49bc90bea08707648214f81a4fe3e02a4bc81f1076525c9ed8e3510723c8c41a810f284a497c9a590f11f5e04dc86f918f1066120c83e881f0b0251a472386af0f121e3ca4d87eca1e320e4791883520fa4d2c878881f1076525c92c938f1c6a4f6c41c9491108e3c8c41a804d03ca508c92f810d283e3f6a878c81f1076525c92c938f1c6a4f6c41c9491108e3c8c41a804d03ca43c49a5942324be220ca12810f283e463c67b88d9109220cc31e86bf00da3b0494187ed0df60f041a3919f1a8a1fcca53534b903e20eca4b8f23106a4e3c71a8839283e49648c6916303ca3ebc0d9934b107a0edc7f880df078e060a9a5c81f1076525c92c8e3522c63ebc9c793db231a079441c9491108e3c8c41a804d24be0434a0f81b3107a3f6e2d693b10b0220fc4278e47074a41947f88fdb23393c8e41d881f1c6a20e497192411e453f6e06f93871fb5525e40f8e352922211c9c790f32846525c41d918d22c63ebc9a588351072501402681e521e24b2404980911066388c832872324864394108883d236216b42ad8581107e3a84759937b0f9a1fb2964d0f110764e3c87994232696207c96483c721d6060c424863d1c6641cca3e883ca697207c7918838a92f207c71a9491108e13cc41a8839009a4e3ca4b883f03b24d2ca11883b231a458c7d78f4d012220cc8458f1f21e2388c832878f21d6490c4249417107a49aca34508b907638d49a5942322c63d347d7918d292e20fc845881f271e07647498e5f01c60f1c1b681829e9b4d2c41c881f292e20fc0ec84ed09e64b241e58f4d20224b1c4248d8d0c7a41cc41e5497a69613cc71a8839106a508c41d918d1d63155c83e4f4d83ca0f2c7eb534ba71e43ca83bc13720ed4b162ac850721114e860ec807525ea4e82719c69305c638ca9d0d3432741410e0c1833d20853c3609a813f1bd150060ec94009e6b) (q (ReplayFast.packedGroup 6 0xd341978376a5d34ba441f4d8b99ea39327fac4c31fea45946c58d9b26c14f3641b86cb27994c0642486cb22dd49166db9170a6f34de441e9245107145ce0a68838a5cf2e349734d9f9fde229c8dc4d979b2e367c8ac4dc78f3a371c8b94f65902e3d927d1ce9b20f9401e80381c5030d50be2928f12a5fb20fc97e942ea53f3bf482653eb9c624faa805c341107220d4348900b21e24a7c0f2841309e63e8c9eb831f26020f727d1d29f0806213c20788350d22104c279883b25c63e8c7ae82c30dfa21243689481107a3b743cf9410a9034a7c201884f106a13cc348840f082620ec97193b5290220e48a38f1f248604dc419926b217d3e8e94f8413107620d487892e3276a520441c91471e3e402c0f283dd1e5220d434893d71f464d2aa40d29f082220d4279929f08263a8a805d29f08224a7c468884f07660794209883509e6402c41f83a9290241941b49445276e20e4a6e8311062e4d02a40c83b253e104c468883525c613cc3489159290220f49da93b71e3e20e4a44934d1d0d520641a8691109e3af427991f10f4e3abca148f190f3e5202743d29f082620d4743929f1072104c41d883511a2213c279900b107e0ea49a18e05108e4b8c89693b51aaa1a448ac8d4d07560ed486791e724823cd4a6e879d0f3e358489292690aaa154c424932923aa474c10b90cd267639c29dbd29f276e20d2896d29f06d64a7c468884f1d7a104c41a84f310761a448969347107a47c43d38fe31d5e3c643c08ee50f3e1f1a9a3c83510764b8c9da929f21e20ecc0f2912d268e20cc21e8b95108e150c6aa8f1f09e61a448ac8d4d107229cc20988d1109e402c41f928b230a2a6c7168e81240e0ea49188b21169e386475e89c9192e4914a448e552686322444f8a91245a2b948898f8915e62bbc88a91212186440c66794ad17162e84899905b15fa3ccc7be8f8729aa2e1c5ce8bb92892453c4fe8e7d14f62a34a688aed22623e34a678b83173241445da8e131d321e1c3c8879320ba40dc3de933b263a37dc6d2879f220a379c74b84871ded51267d7883510764b8c9da929f076607949a38833087a211c279869122b20eac468884f076a104c80c92411e6a40743cf8d6128923b9442486f900ea1e148008ff9042e509a82dc84f1d7a47c482d4f33881e4a7a896c835253e4ede20993b6a20b20cc6178691240e4acc2798849177e18f4915926b245e441498e8da51dca44b4799924aa53f20d487888290d224a7c7f081e31e4e4f5c990c34107c53c9e8788fe103c64a7c41a84f30d2220a47938e9f9072067474f4d31907216b42dc884f1a6242c2793d0f11fc24a7c41d883525c613cc348915910524da48c1883d1e4e4c842bf8d3e9e4f20ec878883525c613cc414929f26d23f840f1926f07be34b49da8839228e460c41e90d1107e1a44757936306863a740ca834b109218f4a4e8f27266e1c0c419806d026e50027f0d29f106a1a4441490f11fc220f49df883f03ba3c149eb83e307c23d7415e883924c64c72782d0f1105220d47f0883d277e20fc0ee84f30d224a7c782925f90723bb474fc341274d34c6698943a9a7f3a748c653a787c64e9c1ef4f05a1e220a441d88351fc220f49df883f03ba13cc3488eaf25c64d8c94f9159276a49bc8c2936907be34b474e83430696212441c863d293a451c79393370e0620cc0368137280243b42c58f04a8033a740c6919d280234fc6a49339109e0b448bd4fe1a53e20d4348882909e620ec97190f110723f849eb831f0622211c91d8ecb10660f841f281dd065e46c47518e9f107d4da60f2926f07c13f861a08839253e20ec41a92e3276a20a427990f11d465224972931b87c6226c1f2529f86824a7a9c8d1f11d7a20a484491631cf2160c2c3879f107e0e9498854819d7a3b947759481109d4a7e878929f03c64e4441d883525c620e4348882909e64c6c7f08e9d26d14c6e878929f03c64e4441d883525c620e4348882909e649bc98d8f4b26d3434441f83a5251a213a94fc835272243ce8f88ccd90523a1a9c8c839107a06bc9c84ef783863bda9c8d0f103ca20ec41a883d10721a4441484f325c6065c1a09391199a3a8c297949722c64f2487990ab1d0933361a08839032e079441d883525c64ed48a384f30d2245644149455199a20cc91d8847063e4adc921931910923ebc7d390ab0d5a49ac8cb884f1ac24a7a9c8d0f1068220e40cb81e5107620d441e92e3276a451c348882926364f5c7d19242a74f0af49d34ebf9dca527437d4f27906a13cc7579159263a4ab6245949ca927213c2ac855b1f92524a9a0d3431d753a7ea558e9ea92f3a748b150f3a1e20af49e4534d907220d434a935526994fce75e93f2a63f35a47e450d19d3a3c526a2c1710319480e023816b24053a7e78f8839106a40642e885ad0b6642cc41e924320ca0c7c423869527ae4d7ca31d46307c932f67e68cbd1d3d4ac62c087c49def06fc8db53c9868207941ed50f1a4e643c441d879b27924af477b92b100ea508c6a2882122c643448c68faf0a5e4c7c41c8847261206dc2c08e4ea7933bdc958883b0f36508c6a2883b22c646347d7855727923f52958c8391a8a20ec3cd92b1231e156486f916321e63bdc4109497287e0b0c19f934122924adc1b788471c364c2434587ad255a47747938ebf27224da43f650f3a562) (ReplayFast.packedGroup 6 0x20dc87882c31092114c41d926b057a14240f28dc70baa20e40d9883d0f564a0c6f3900d0e9e1d8c67d8deb1d3a4dc2834c83305862124229883b24d60af47ae85091072419418f88470d1618dc2f3906922ea462c8e68d9d1af6379c23690049ee33b3c6e384ed106e43c420181e5107617549ed883901223dc4424929b107a1e9c3d687ab28d60c7c423868b0c6e4f5c990883b03ca43c42ea93d719f647f43cf884910720c7c42392170806174429585250ada44649f383e3057a0b048348361201a45ec6fc8de6a8d714bc276883721e2371c201946b03ca20ec94d883d0f564c8699091e3874a446441f8f130f3a3c5a67dc4030686149c88c83e2a8d73c7c27688371b8e151c2019481253620f43d587a7012220e40218ecf28d60f3c1dd93ab243e33eca55919d09da20e478f8547106e100c1e7921f2956386c15e83bb05823d740f293db1ee2478c7018d330a5e3a7441d9497231e15646f5806d22ae428c2138dd8a3c720e478f854709da20dc201921f29563a740f293db1ee2478c72e8de9070e33c467791cb19ae48040c74cd79c3620ec66b911f19fe3c2c41f80c922fd33fe41d852b0a5a142467f914099f70d5467d546b89da20dc0f293db012201b47eb4dc79072213c6e384ed106e20eca3581e522aa4f6c0488f711092485c9788f1f1072010c272884f0baa17442a08545253641847d7852b0a5a3e8c2b6919d1aa23724985901b0dd2418a830c83d0ba23e04276883703ca4f6c42785d50ba2418441b868b1076508c93e8f8f1dca41a47eb5061906e1a2c41d884f26121e7c77290691c854556276883721e251ac34581e51076213c2ea85d1106614248aa8e9d292e437ca1184831dca41a48308341255d418642788391b8f1e9c83e5155a8d61a2c42785d50a6247ec41c81b322aa13b441b883b10661424a35868b03ca213c2ea85d1107a371c30085fd20c245aca1184831dca41a48c94dc7909e20f4a35868b1f29418630085fd20c145562768837107620cc28492f121e251ac34581e509ca213c2ea85d10a82151478f929b107a4554a118dc724fa4a0c9628ee527da37aa8aac84f107a1e9c419868b10764ff49308849242e49ac8aa846d1dca41a49ab5155906621242f3883d107614248aa92c5109237ac9969094a5e351ac345884f107241947ca907ca8d720e4423831f1e3e51ac419883b009a2e5442785d50ba213b441b809125e24674921883d0f4e3b8c93e8ffb284614bc7c7948d272251646a9527d8f3e1a0c84e4ffb89da20dc4278f1f1072211c18f804d25e2490c41e87a7233a0794a35883327b602447b8884909ca20ec2ea85d10a8215147fd852b0a5a142c6e486d10dda1ba493e9039254a144c80d4dc98a16213c41e87a71dfe4fb4761930b1b9215b43e24ffb9072211c18f804d1e3e4bc48ce92430ba251ac419883b0bae13b441b884f107a1e9c77193db012207947b885d51f023fec7728eff27da3c6475e94e1109e4bfc3e290491b814bc6a359251106537066e093309f0320f47c0883aa8d714c4a3584ed106e07947d785471072211c18f85d50ba23c7c97888cd284614cc09c948d20fa20ec8b1879f109e1e9c94192c51dca3bfc9f68f19246637ac75e83751b923ca470d87bf224642ba978d46b107613b441b81e51f5e151c41c8847063e013442785d50ba23c7c97891851c3609b4424926b1ff64a6c41e87a725063b943808eff1e324dec6d9903906861d8ca3083771a6a48ca941d2831075412641d884f21be463c77294691b663c62957c83b109e3d2c1ef90df1d7a4aba7fdc4ed106e07947ae86ef0dd2475c8c9c84f0f4e464a8c2c5471072211c93fc31f1da9464e721909ca6231e747e252f1908e0aa413891490de21bd47e6935d25e151ae4238839063e013478f919d248651ac2e8883b109e20f43d38ee30a122e549c8834109da20dc87881e528d6174441d884f107a1e9c77185090a8e20e418f85d51e3e4adc9db83771092386c93593112326422493f9184a6232124229883d109e155c2ad8583107e3b9498891a71ff63f141ef87630be241229c8cc891c3213b441b90f1192e444c2eb81e513fa213c959849f139620f43d3883b15f62d3c2ea85d114e6151c635840f119a508c6179163291a39e484493910f3e484c2ad85831e523b9489a8a5f05860acc16091a727da21245df93651bd642846e48e6526f61efaa35c83b0a12213c41e87a70baa174441c85471e3e489c8cd855b22e60564a3584ed106e4614a119163291a1e7c6bc92a4a30b213c3d3831f256e0ddc424926b1dca469c9f6834f1d814d1e7ae937f07b539c6a2f91d49aa3464c6a89226a3ab38c42268182a96b210480c841329694ca64f1929513c149a63cc913ca483089c04b91569fff212415a826b042e3ffa896c8a703114976423821724b94ffe5cf8b9d27fe2e0a9f1cf5d26fe1b049f183dea5d3076c9744e8780e23fb29a6c83723461af49a554dd857253749fb4ec79eba3b1ca6ec8b307c94ede2a390faa6eb43c49ba8836a53f3d7475e87e907c14dfe878937ea437013442380431066179c6ec918b243636d494f5445907a06bc75b53cb889e4f2a9a5c8371bce1ac49a750bfa7560c541878ebaa97f20fc590928b297d42362d9908ca49b49349d94edd8d2a4e32762c4551d8a212419f83daa903))) (q (ReplayFast.packedGroup 6 0x2124a0984550d8238ec24091db08e211ac8b8921d21f606cc0db833907a20ee43e1883d23623b3c7bf93bd0f5a406494a8d08a43b386c17282e11d0636446d8883d243a1f0a7cbc1e51d3a0af478f92d523fa43c485893eb10721f0c7678f972362406443681b3107a3dfc8f893bd0b02213c7568d2d231e3da47d7943a9f2f436c858527f9d3a1e6c1f2509f90761e6c84f87ad0b0246348c78f610a5614b435b9244a88f20dc22a934aa5ab4b542a38839288e0c7c858804d0d224fac78f81b3036e20f4961884f24fe43c475b81e5236219e4341901923e2100ca408f97275a53846984f97907206cc41e81b71d6e4ef441f884f063e01341388f971c36213c201883d10923c7c6e28f5d0df6342c1f183630a5e460486f8f249a174af441d8d0b0a5e463c2ae90e926564dda6e2ce1b109e100c41e883b107234b41ef83632302426480b87c51bce51a486f918d1f5e371497b8d56a4ff4b54424944727d620dc22a927f1c3609c4414934aa4ff4fac8588839036e06cc41e92c30a8e511c427840324fd4b5641c9447063e42c49f5826d036606dc41e92c3109e0cfc9d6534b906e1b04977547b8cfa20ec77e8f6128f54b0e40893b0a48b49143f6540d865e0ea41f250b1906a1a4441d900b106e20d49f584712162504c42450b1a162402c41b883508e24fac8ac940d04de4b0c35886bd26964b546cb8e6f1bce14ac9c7534ba88a20e2961d0b1281a386c9f58839288a1bda858d3eb201620dc41a847122b250346b3ce1b0a8215142458485281621241378d6710521af498e540b906e1154a054d67a2b220d4242848b22ca353441b94111cde1ac42248d670dfd5036a0690b1106a4b0c805883727d620e42a38f1f10764d2c41e94b51a46213c408948d1d4a458c4198faf1bf5523678f854710724b0ca06934b107a52d4691884f102220d4858948d1076402c9f58e9d0f361e7c19f92b720ce4edc4239065062e4d9c34a91fb267637a46a38e6f1c0e0f942958deb1eba50d4844856524cd4d2e41d940d216220d4961900b27d620e42a38f1f26c64d2c3cf833f256e4edc42393670d2a39bc29590890b0e20a49cf534ba1624fac9b1900b106e458c8c6852b21b245bc8ac86bd1cdd37ee859852b248645bc7fe831f23fa3fd446d8846a96b4b0c858940d067e4edca5a852f22c552d641c8f1f0a8e4fac805883510760cfc95b88470d2a06bc8328f2b26ce20dc2a08e9d0f3e52d4737852b211216246b08de7288a46c46fd908d1da2537441f4dfba032211c9b38d6110761e7c6fd900b26963592a5ad3eb10724d8c6d19445273d50368588835201620dc9f588391e3e104ca06840f0822100ca5a884f0d224ed49d8908d22b23b448a3883d107e05240d1883b225204c49215129882641948fe912926761e7c93691b6a81b104c858940d106a4b0c805883727d6150419f840f0822100c8d894b5109e1a449da93b1211a16fc8ac8d4d26c238c42268fc310664cfc36d88470dfa3d747ee5361907e20f49f58835107642c441c86911d52402c41b884f22b24b0c2a3833f1e3e45bc7fe86bd26c24cec247906524860dd47d7901d113e46dc69c8139107e4ba46f450b1906a402c41b84711075348e7a88d23216150368058837106a4fac41d847128254b0e805883710921b04805917f906e212422a8835259b4f1c41d54e1a9c220e29f5cdc7206320d48059030a9c30c5c19c93aca1ef076c87b506983b63d1a6e3d29b09da20dc8788dc720d238ec41d80911066142484481e5257a3a7441e855721ee20fa834c4ed106e43c48348dc703ca1754a70883f27d61f0c7cbce9d21ed4faea7093eb09da13cc41b82b3107e371c2a3840303ca4f6c41c8f1f1f2e1a2c423886d063e459c65c92cd014a34648d4943125960d5ca1c52cda7d64a6c41e84ed106e20ec2e8906927b613cc15982c10d16211c41c886d1f2e459c87790970aba371ca70883f074a079481392cd030245faa70d29b09da20dc9f582c1056641a441d84f30ba24f6c41c883d0aae425ca708f970d16211c43692c2a9c3175483484ed106e20f441d902119ee371c20185d10aae07943e1879d27ca538267bcdcf0f7d4fae6e384ed106e43c420193c91b8e13b441b90f103ca20ec9ed88391d3a4af47eb81b3107a4fac037833f10663d1c2848cf6a7d72124276883703ca4f6c74e92bd27d641a46e384031076139427985d50ba220e42a08545281a0134a2087c30f8a3e5c37786f31b9e36448b3928f2042466c9bd883f09263d3c71e540d9d3a41a42ea91e3a612211aa20c84909da20dc0f293db257a4fac8788dc7288241a4201883b09e617542e888391e3e013418f87c30f8a3e5c34186ef0de636448f18faf0a5a1494761919d207244643088d2d28d250328f1c67910923e048c791e326f61564a6d91792072370ca37506989da20dc0f290f11b8e41a441d8f711066142441c92831d3a0d047a3883f1e2641f2941d0f108064f22834c4ed106e3dc46e38547080613942ea883920d24a0c70d8ed4a50713b441b85d5250619e46ce9466a507371c276883721e20b0441d85d71ee220cc161884924d64b841599365177e0af46178509192e13cc4e589fd0a8e2d3c539883925061a2c3da8b95191206cc41e8afb21f2463c78587a71cca1614a3a8a5f21414a0e7b8883309da) (q (ReplayFast.packedGroup 6 0x43ac9eb883b0a1220cc41f8dbd1b763c5c0f1819d1f5e155c02381b7233a20d471792e3292a46349fe879f109251c493f930d286e35fc9998339281d51c641d883525c620fc2ab93db022e3c04a08922b1dd61f6c8d64de3907a20ec0f18839033a20fc6f1947127b6043408b8eaf106a40bc79192e31cee4d8ca4e88489bc736f46dd883b107a20fc2ab8de327f64c346eb8de122ee52549948834a2ef3af441e883b03c620e40ce855727fa4ccc94f83e110920ce483182c1057a3b24a3392a108aa38c48bb93db0bc64aec77581b71fee465441a940f222247829ebcdbd1b7620ec0f1819d107e155c832831f27ae1efc42387bd1d9e1eb43d385710f361e7c4278ce127ca50dc9f383e31bce0b04764946706c24b7a997d0eb107206dc8054ec390763b0c8728fdf106543ae74288391f5e20ec41e883f0aae21042d6900b03ca43c47138eb71c9e3c7c9f590eb10920d04a2a818b23d220cc283850d11b24344997933323e642148cc8f6f1a52148c93887ab1ba6408467b930b21921bcc90dd21b23393a1641c883b107a20fc2ab84131d0a104442085ad03ca389c466840328aa213c41992c10a0e14346e78deb1bbe417a6e7c84f0f4e37446e78eff0dd61efa8e7c78d1baa44948e791169d0b3a142088840a92b4b8c69f527f914251c2713ceb7277945ce52e917314bd4de66dc8dbd26f14ffe5c493fe9ea34f6ca269164a90320e441d92e31f5933862c58f0128e149a641187bea1df43bc8b34fe585863f92846d08d10813d967b28840a71b4e3441a5275a4ea2102746d3eb1ea933366668840a5974b2c41b4e759cea3a3290dd21b109135de6bb883a9e1f3c3c41d50efa1de20d2979c19725e5353e6a78836a64f21d4993532b81d64caa961d2c3108149f6407927ca48349044194f65a7d63d92962d2c510754b2e0ec92ca9f9f20bca485433881e50ca75aceb510754aee25b92ba9b3f367c41f4ff5897e3fd282ace9d20a9408e34990229ca33adc728537da1e24df26e5cdcf1b963f3a717c83b22d320d49718f1ca653436c42052a7a54e20e270fca731c3d39fe42084ed1f7d506e0bb941a9adb458c6b6918c9ceb39d48a98e7f265227f2971c47125c620da813c747204d3c8e41d93db25c6513479150278ea637aa6a7d3850136353c81382b322d140be345902e9a8341943e25329a65238aa69bcd3720da3aec69383e69a87350c6a04d4580be35129e2c835106e1b0c34893c5276a4564717842124d13b7676e8834a83705bca0d4de39bc63d8aa04c34103c250247ce4ce399c63382858d3d925ab11f441d4f97a13e06dc9f588291d45427e8058837106a20ec23884e71d0a4fac34888291e8a504c8ac85e1035e0824424883d067e47c42bf947923193a2e7fe8fcb1d153a16742909f10693a162088403109e104c9f58f2f9e5e41f284fc41327d6477627984111d454fae41d93eb23ba427c742941310923e5c427882925aa20e42a38f1f08060d2c85894811ea20e848fe8e1b1c4e49fa858d0b11e3e151c9f591dd1d0a3e5c4278403282621241a58839243e4d0a858d0b1107221b441c93eb2162427c41491dd1d0a3e5c42785470806504c424834b1e3e4b5441b949526264e7ca1f9413109220dc0d981b7107a46c49de8581107e422476393c0a62720a441c9313248606dc9bf8ec7241a20f2a4ac8391d3a4b949eb8d3f262621b435e86b129293a167cb884f23ba427c41492d521624fac41c85471e3e20ec87881e508063a14419804306824e9c90f934707420e94a5593d7107e490c868883c9d0b20ec284854723ba525c78f883927d64b5484f88291f2e213c2018341268f079487883db268e3a128eec83b213e20a496a91dd21e21e6c9c091fd26ba213a8eec83b105242c49f588390a8e3c7c7cb884f080647740f28d9d29023a2470d926129c24eac43681b3036e211c41e91b1203247c46984e8986824fac84f882925aa1bdc7ae883b23ba07942a38f97109e100c41c8f1f274e3d2c7a3883f1d1220f4a1791189d134a6c8584d9d907647747cb884f080620a496a93eb10720c7c9eb88471d964f228eecf97109e100c84f882925aa42c49f58839106e1204235935d063e4e7c8fe93d7108e3b3c8ee8d9d1d12212494d81b7107a46c49de91f1107e4ecc7638f250df94d7641b847d106611ac41c91db0a8e100c84f882925aa42c49f58f1f26ba386c37b944723ba3d744248ef1069609b47d28847248606dc984883d236247c493f535d8a8e3c7c1a093aa9f2f42c49f588391eff06cc0db8f7f10794e068789381106d4dd64109374a13f20a441d909f21e20af42078f972791427e20790b110723e5c96a909f26ba0c7c9cf91fd108e1e746ce884906960ae4a6e83e525fa41f26cec83725aa4fac22a86c10c6e45c47418db11b3a3dd29aec837081e42c42a3883925aa4fac78f91491092504c22a86c11c76120423e91db08e211ac8b8935d1c360b9416d82df05c248747418d911dca06dc41e91b123e2406493f836323014d7641988490d82115485893eb1072151c78f90fb26ba0dc419c929b036e20f48d88f7f23e24ef480c884f107e3da47d2919d19de33c46a48f91237233447ab91410442519284fc837216220e496a93eb253606dc41e909f23613e5e7cb883725aa3a748fe90b127d620e42a38f1f2292) (ReplayFast.packedGroup 6 0x2b94208884127d62a6c78f883b107a43c498f8403109e16e48a789fd24fa4acc64b8e191912444c1a08c6b081e30bc8058b4f21d64a2c0ec8413246220e4a2a8e8110920b0c03a8fd520f24e8497a914d200e04c409c83112952032c79492a7249250a474d9339226a1a4c33c8847172a49744e592a91ce93a0698f841110824fac878834121d6076441c945510662d3c57d928b107a48c48e1883b0806213c2dc914f13fa454c70f94b715222a6c7c48af51a962b945778f7d223652b47408f8b21863c7c93e92b30f4e3224635840f185e325c8059423082647ec70d8637108e2e54026831f1cda0dd497f8e2726823bfc78186d71dca3b6c4e592bea68320e41a9834f26824d0c701919d1dc63f1297fc841109e16e43d386ed25fe4b1498891a6a3f74c7c208884127d643c41a090eb03b220e4a2a8833169e2bec945883d2462470c41d8403109e16e48a789fd22a6387ca5b8a9115363e2457a8d4b15ca2bbc7be911b295a3a047c590c324fa1e9c6448c6b081e402ca11841323f61a4433c868b1396211c5ca804d063e39b475f84f70dd61bbc9628f19234e4fb46ba948b1b7238146e891cf25e641049479122a91737ac872948a9d7f21049f590f1068243ac0ec883928aa2a6c78f883d109e16e49598c2f192e2d3c9188e271d7e4afe57d928b107a470c8a98e1f296e2a447c48af51a962bbc7be911b295a2c847c394d525ce29cc41c8e192226213c95f928f21fa38948418a7b221e42e49b794bf218a2bb47bd91312256533c5c4939b226a34946328c6306a61de49a18ec1233947ee208884127d60d0487581d9107251545a78afb251620f491891c31076100c42785b9229e27f48a98e1f296e2a4454d8f8915ea352c5728aef1efa446ca568e811f16430c209909d1f2a1e748fd8b951cda4b0c98f841110824fac878834121d6076441c945510662b9441d883d0806213c93e85b90f4e325c70c8c89222631aca11841309e613dc27289cb258a484c89a8d511dca469c9f693309aa3104442093eb068243ac0ec883928aa29cc5a78afb251620f491891c31076100c42785b9229e27f48a98e1f296e2a4454d8f8915ea352c5778f7d223652b478f92b30f4e103c6179423257e156c94790fd1aa23cd46b88e25210648bc7ea8a7b298147ee41d84111082100c4278413107a42743ce88331e3e49f42dc87a7068243ac0ec942323f6179c66392c51bd64fb46ee8ee50dd23e048f48dd50c51331e2088403109e4b0c41e531fa63e331a8afc06d0122457aa59c8490c7a1564a3492151bd61ab4a59545b9076516c026884729221a2c321904d10920b0c9564fc986320c4c0ae815f1d75353e0ec806d1a9d4c7e2018411107a21042dc84131c9e4c7c41e87911f294c7e208883d263e1bac961531f90764c7c3ce8411108220f42dc87a72846104c8d38fc90ab235a4844531f8822210441e85b908264c7c8d7879121c14c7e2088841107a16e43d39423082620ec93e9145285219e43759493234e4c7c8cb5097909e20f484b8485208e3b947818f190efe36a438052ad86963ca2780c83b021a20d4971811727b63c0475792ad0ded43ae875883b107a49fc41f93db1c4e04349134da5a8221bdc6d286f8a4ff20f493f90eb1076521441f527fa4fe20f441d92dd1b963b0c875883f0aae3a743cf81e5264a21246e385ad104a47948cc91b30c7a0f846db8d5f212e1eb46f38d591cf1357e7758d5f26f6519a6e3c83d21d620ec41f883922a2489a93fc83d21d620fc789883d107e372c0f2883924fe4b744118dc6a4ff16b493f88409b8f20fc41d883d0aae43ac6e3879f1d86372c74e9325109220e40f292c10f5a1eac3da908925ba372c41f883b1c764b8c41a863d22a250f46ac84c51bce12e46d8946722c150f641d883d107e155c842943d26b237aca338d6f1b5e4e22960c83f107620f42ab90eb25ba371c3cf92c11d86372c41c81e5212e44e49ec9151297242141a09054a973079441d92e31c763a7499288490c7a52e43cf8eeb10da4f2416094670d261a2c8775139907a20ec41f90eb244f38bc41a52c1907a213c40685c50f4e4b0491391391dfe3c0c7779088a64b079499250efa1de211a6e3c83d21d620fc41d879d29094b76875883d107e3c4c41e92dd108220fc75b883b0b5a452c87593d91c76393c8058e271b8e40441a08f1f03ca372c2ab8d950f3a42ac82a94791e96432c8cc8f6327e20b0495d83a11fee38c441c921f2686062c755941b0a46148418b87ab06de4c2c70d921aa5bb20ec96e92e321b94b76875883b107a20fc2ab90889b9743ac41f883d28464f62717d2e327b13b0e875883b107a20fc2ab8dbb8f36463a875d34521d54cbe41d93db021a4594742d2e3106943ae41e883b21d6078c41c819d1d0a20fc99793d71b763b0c3d58e2f2122372c3df4e2f9076078c41c8faf107e155c9ed810d022e3abc41a8e2f25c64b747a88f0126c63534a03949527fa2124908922b293a1e7c77586f7282218fc3198daf1be5501e0f1819d1faa212492d94069b7720e474290eb27ae20f441d81e3033a3ebc41f85571b7636f474a94811faa3f7c8358341109220cc9388f17021a49aca384f17907e49fc8cc905523194f5e3488fac9d2b43ac74a932f21d63a1441c8faf107a4f5c78b8de3108d3c5e41e88391d0a)))) (q (q (ReplayFast.packedGroup 6 0x43c40f284031eb221241a083df057a36941608f5d07c63a7441d88471d923a6c414926b0d1645f4a578700a52349cc87881e52522100c1a083df05823dcca6c92bd1b4a20ec1f18e9d21be4e748c792232672367c99580e5030634d47b490811cba0ffc1c38d151a22472489b8d91002e383286fc1e510763ebc46c81831a7e03949118feea57b43c40f284031eb221241a083df10760f8c74e900b0a124fac22992bd22c6437c99c918f08fa120c9118829284a43a47728f65107e4c9c9ea8e4b237a530c0b3817f27261d747bb8e1b28ce1a4c86d94b70d1620f442392931b213d968058f131eca06c441e50e9a1e2100c41d850903ca0d0480583df1b4a45f48eb883b27d6402c87881e507be20a4a1283e31d3a463c9119339257a0b047898ff121d234747968d129b4b43c40f284031b4a0d041f18e9d105240947e8834103ca20ec7d788d9107234fc0cb8d8d03063f6c41e4fd1a1e2100c0f2834107c620a47e88e9d1d9e1f1498488471a363c7c3c893149a3720ec87881e508060d041f18e9d231e488c805939d1052408c81282c11a35369641d90f108060794284834107c63a7499c8da49eb343c40f282c31eb13f4641d90f1080607941a083e31d3a3f442848ea51b4b20ec87881e508060d041f18e9d231e488c80592bd27d60f7c16088292046346ea128d1b21d23c4c8eb4d1b9a36344e8b3886d10713f4687881e508060d041ef835107c6402c74e8ecf1fa2344c1c88d1b21d620a48129309108e50ae41c8d19a5e603b468c4fd1a1e20794201834107be0b041f18e9d1ee60d44767883b20163f44a158829204a4c2481188471b4a20f487590d12351369694d900aa85743c420181e506823dcc805835110764b8c46c929b21e207941a083e31d3a3b3c4149309108e408c8058fd107be0b0441e90eb1e2646a699188391a33013497980e922cd356e87881e51ee6356c1ef4cb986aa099c1bd52cb908e0a848b392cb19723464a1c91a8a97b0794a5e526f90820af47ae869109e649bca159318a63b1a4498e4eaf907620d40d7883d1d5e4c7c87592e303c64a343cf8da526b23b94a3f502782e640b2a3fd0d328fd3ba6717883a9df33c3475d5287908207849434f15a5c63c52878ce3521e2210440d8ef89aef236469f527fa25a060a722c2d71d4d3c8e5398a7aa6b70e941a883fe9ea3056441c544d90764b8c2bb547fa01651fa804c1af201220f2858cfaf026e42c44194ef990763be4086944d106a4b8c7a8935b0336043441a93391f5e20ec7918e45107a41949214ef99df243c441d841103c649fc41a92e31aed49fe878810d036249fc77481d5212145a66cc87230e4e45a42af9027218637aa8b4d16910724dec3e187ad20f936666cc87bc9dfb3bf47ec4e87a7d63c7c74388a7275d4b4e969883aa4eb20d49719165201620dc93a883d1d4646c41a0923b278a211c18f8ccd29120f9479a8f5d0b32468a737c341106a20ec971900b106e1044201840f2362213c2d993b5107e076c737879f0d7a4ce48f4916e9cdf20dc41a86911da220ec97191591cde361c9ca933b1f8e499c2ff8f5d108e33347944e6f9cde379c8f4938ea7f320dc8558eeb8f363d2c3cf916f2346500c77581830dfa4f2c9fc5071a3f241c2959d01f107a40648f885b919da4aca666c835199a4b8c41d534da13e2102666c835199a21048058837106a40c475e8eb7269a3d546aa883b1d16213c7468d970f4a40fc3c0933a9d1b21048058837106a3adc74691ed23e220f49a68f551aaa20ec745884f211a20fca0281371066467c9a181510f3e488c2a591eb23ce433c80c90d91c624f2c223945f0d2220f48058837206245648b28d611a9a379c89d88531da21b847ff8ff9284d4366805903121b2363c8ac540583b620d48189405201620dc90193c71ffa358c7fa948920ca3f2499d834b28d9480e0ed8e311ce2063490181829aab210481888351d6e4d3480588371d1a494c34891591ac24ed418f91f1107a479c8f68f55291235549aa919f2686449441d8e050aa63a2c3ce879f23a6213c8668ed11fd14d36420900b106e20d47aa8f3523e220f49da831f2911480e419834724053a2e1d2883f108216b4a2283a5107e2104818900b106a4b8c2cc8fcb1092158441b88d11eaa3c7c1a592b71d161a449a691591b2e368c94086f89d1721048058837106a0e9441f8f551e3e40c497185991f962124468834b256e468c7ae8ffd1c62488c2d6883d20320e841d18fff04d63a2c10c901f246e401c34885ad107a40649719239071e4d7c9a19246a46f20f412182450d26490c91b9343071e46da803c83d05ce1a441f49426a447158c91153f7867e4fda99cc83b25c6458a671cce31bc94ace80f8de9107a47c49c350c38f9e1fb27c5c1ed03d243aa886c84f10724a34427883d221a52de42093eb1e6144365a78afb15ca443441e90eb2462470c41d914f13fa454c70f928b296e2bcc6a58f8b21862a4442081e5256620e442787a72612211c02687c520ca427433c933913962e5493e8c89263e2a6c8038f8910922bbc7be911b295a39b47c28c6b1daa494ca1883411c364d0477f86eb1d7e46ba7c2c84f107a1e9c3e2909d0f221e0c7c291aea56720e441e884f1e3e22847985007a1e2079416180750696401c1ef531f882220f4201884f1e62) (q (ReplayFast.packedGroup 6 0x425c41c929b03664c7a94dd29b03ca20eca2e884905860d2c7a5928ca8bb20e40cb929b28ba4434948884f107a16e498a868b23c6203c3d3883b21d652dc0f287bf20ca1cac1a0947906ee4d049f9545da62a2104a2e8f9510694c56948884f101e4a6c41e87a7107620e40f28847262a18f48058841032a517493e9145106a1a447838f012122388476d8fe51c85402e423931510764a6c8869291109e20f42dc900b101e1e9c875883903ca0d04a3c905527e646943c18787036e523c9345315a3c64a44427929b107a1e9c41d90eb296e20e40f28341032e0c7c98a8ed51c3643c482a93d70b724d047f153d79072065c948884f101e4a6c41e81e5108251749eb8f0121a620d2878d29b251b44349468840a21b4a44427880f107a402c2dc910ca3c720e48f1884921e2386c31b863d108e21c476a51e3a522213c407929b107a1e9c41d81e505860d2c7a591e310760794161834b1e964a44427929b107a1e9c41c804d27d33c1c41a50f19072451c948884f101e4a6c41e87a7107643c40f2927327d2211c0268047106a402c41992e30d222104935907f265e411c848928d0da2388474e8f1928ce4f429f4c83910da20d48058f95108151768a88838a53720e494d9097a0164d42a5bd4b721e207942089097108e517486d900b27d24ff44248f95907210449eb81af107a0674948884f03ca18dc4078f951e02419486953e99d3a4a3641c9291109e203c9465097a12e4f5c41c509790724a4442781e51076425c42482c327d25144406909d25f5425ea2e9097201620e418f819d0822079492d93db21a74244948884f107206bc41e87a721d638840ce841103ca20ec407928d24fa3e543ce8edb21a63bfc9ac90550f06519c19c8e1b24660dc276dd291109e3b6c41d525ba8ba425c41c819d2522213c92d94931f76203c7ae8eaea927496ca2e909710720674948884f057a203c757525ba4b620e2a28c41128a220e284bc83922a213cc7cb545d9f5a20e27f2c2bd1fca4a44427883d0f4e203441c883b28ba519c84b86d7292552de41c9291109e4d34a5b907c9db71b5c3688edaa02716e4809529190724a441d290eb26a206cc8055291a52240547c58839250e41d47ac52879d6e4a1a7acd0f103ca100c1a083e3107220ec9488f8b1082402c4198f591d6235da7acd0f108063d645df92911f162d3c590883f03ea2bec0f2834107c62b949459015107621047f89287153638b45798d4b220652b441e92312386452c4fe91531c3e2a447c48aef1efa3e1ca6a92e71ee6402c1ef82c126ca20e482588331c064c744e58e2b1cf63c8c54694d115da44c47c694cf27fe2ee48938a73210652fc7058bb51fca07ec0fc8f5d1d3a065c4248fcf2572516c9358efb1c52211ca5992e1063e32e49798183030e347c1a88faf037a05c472e837b1d6a50e41c38ff7046e471c9ed8e5729623cf265cd0f108060d0441c8847063e065c65c8b9519124a440fa883d03f607e40f283e31d3a412c61783df1ee63e2c420900b1ef2325c034806101d203b4428904f259644246ad9399013e384c8b391130d2650a48434e0394e64a4480a8f8b1fe24a1c54d883f21e2100c1a08839032e325c7018c8928ea3e9c1f8831706ed420e9488f8b108240547f8914b13fa4a1c41f81f5107a07ec91890f1080607941a08f7320160f7c16093651eba0f8c74e8839032e412c7ac8fe5263a272c715908325a249e47348d1f02720c5c52e8cc125e63f3c03488471972332a98ecfe51eba4c7442052d190662124715908324f24b4452f8a5d26f245cc91292151ea253142f88e169c53470c8a98c2f24d63bec98e92e11c523842701c83f2462470c41d92911f16210480a8ff1229627f48a9928703ea2bec41e928b164243c420181e506823dcc80583df05824d94572904b185e20e40cb8b4f1eb22efc424926b25c23e9c70183171c2249bc7144fa7a43e07947d38eba9fe34a447c58eb6a50f21049f58e4ea52320ec9488841250e043441a90f10806079441c9351107a0d041f183df01c23fc4a4a5287a50e4a4680590db2522457c75b8ec920164af4419809108064fac9dc93df1ca2459c8eb93eb1ca220fc4198f45296e3cb46a7515f9d6e3b2441f900b257a20cc048840303ca4a449f58f451ca2393c873915f20160b0498194bd296e20f2948d2bd106641d441c4ec99d924af49484ec9a1b6402a948c83310723adc805907527d63cda83ac1e520e94af641d900b21e2100c0f2834107c64af46bb855723ad35de41d8e9d1aee463a95ed2bd21e20794201834107be0f8c74e9291107a3b2470d8fe51052369c6748d272065369e6d390991a8133a641f90f103ca100c1ef83511ed23ae4674942d26d53b267649291107a20fc95e90f103ca100c7ac884906820f7c15e8da505823d7441d83e31d3a402c414926b263a45f42dc909d0f4e1a4c81e86d11dca52bca348ed926b650aa81ed0f103ca100c7ac834107c63a7441e882907be0af43d38d411076427434985b91eba4c7495e82c11ee6402c37d93db1072065c026903d243e3bd468c80e51fe24f8281ec83b0f4e1f1484e86930b722124935900b25723bec3c58783296640f440393e11bc2459c8728eb4a2fb20fc87881e508060f7c1608f7322fa3ab4a57835128ce1a4c41c8d191a2e4c8a764d291107a) (ReplayFast.packedGroup 6 0x453a76ec835268a3d22976ce9d0f3643da86bce1b21ad4a169399285068a4bb420992b710714a1641292eda78e4bb2695c83b03b634aa976d2ed1e9220d401d834b107620e49429343253e46c497293b1277a47c4427883f03b651e47a58fa91dba441a972c8391e9241f441a4f3ba7c63d2a976c839032e20e418f88391e9220d483e8f49106a00ec41c883b250a4bb43cd918d1f523cea942ce3b20e24b5494252ed9e9220d441d883900764bb474e92e51a7e3cee8ce8cc922963cec2c087c2a5db0d2c9a192ed1eba45bc84483c923d142269a1834b25da3d748d182bf1076452c8f8916321124f643cf9223107e338c7ab8d9e99c740648a750d5a78e393a958ce9d256234fa95ccf5d05724f3c4244d0f907620e4687879b1f524ae47a48835278e4354671940b22ca1fa484283a503b60f9aa05d3c7079a1014a058e7f030638c4a0e92351091338e41c886d03661e6c7d4884f19c616e43d390e11e3e48a48a190650f9237aa8b2cd0f0f364f1c8b287ed210a076c1f391f127e648628b2cd0f0f363af41f381db28ba20fc8b28e6f0fa245a46f350d59a1e1e6c1e388ad06960d1c19a83c1109243546d192591e1e52426f5cdeb1dc64672a48c83f1b4620e47a4883510da1e6c7d493c72686502c8a5949120324acc423919d241241940b5936b1f423d547b59296a4b30d2c4248da307820cd41a388ad078e0d0c41c8f49106a21b43cd8fa9278e4f6ca0f9259018246c48d093bd279e47fc959883f233a419472385812132463469b8f611b1649128ffc335068e22b41e388391e9220d443681b31f521eb46cc91ff228641946cd919d281e4acc8cd4f0f8f36520c3e88f0f22d23d82687c3411a1d3ece1d284051f6548d69a1934a9a1f4d0c976d3c723624ef48f8883f03b60f72671c1b3107a06dc79850139ec235b271fc847063e38fa944d289108144fe80c913f107a47c48098ce2a7e71df49f95085907e42149de4f0d9e1a41b493f50d7a686435a7cbcf971071421641d883f210a4bb4a41540ba686208494fcf1f04163a8a9face9d27ea4a7c4248cf522dd468642093eb1d453ed67da91a110914c7e41a901f0d223b44a0850b1a1624c7a804d009263d4a6e94d940a9cff39fc98f5245a5364912a04d409263d51eea3d931ea52b4a5498f53cba7964c7a9e6d29b27993b16762931ea7c74f8c98f4e839d064c7a910d221263d510ea21931ea3434a6ca094d8fa536363a8edd1db263d500ea01931ea7bb4a6c9ee53cfa5364f3a977d29b25dd49de93b931ea69f4a6c9a75107a536441a7abcf57263d45b694d916ca52f4a6c94b514fa29e4c7a8a5d14b263d435686a931e9f533ea498f50d7a536435a733ce67263d3f2e94d8fca9f333e6498f4f839f064c7a9d4cf45263d3d867b0931e9edb3db498f4f6ba5363daa7a0cf41263d468e94d91a29c83390498f4f219e424c7a8dbc6b5263d33d622a931e9da33b4498f4f9f8d7a4c7a92ac6c1263d495e35b931e9b471b2c98f4edd8d864c7a8b2c481263d407e274931ea68713b498f4d21898e4c7a9fcc4c9263d39be235931ea0e311f498f52f5896a4c7a976c4bb263d3ff694d8ffca2e34a6c8b8516fa53645ba96ad31f026e4b5441951fda63e38c40b991fd026e4f2c419883b10924bb497a51fd9c62063c7aa83371091362e7188d8b1ea94bb694d92ec9eab4c7c7188455031939161dd8e44a6eb386c13793749e933d2441d5301a5364c7c7188071260144b67188faf225a47a27a4d31f09ce4b8c41c93c723620d047a48f55036620f48f885b9277a213c41f840303b651e49f18f4a9eab4c7c41c92e309ce3d247aa8fa9231a3b9c75491fd20e13d56348931f09ce20e47a48f550806213c7bf8e6e9eab4a6c98f84e71e9220e49718f97278e46c41a08e9d1eaa20fc0ed93f928f24d7e8ac91f120f93d5698f84e71e9220e497193c723621e7c3cd901906823a742d685b3107a213c7aa906506220c5c9af87bf1a424d0c6f4901f263e4a6c18f8847107a139c7cb8161036645948ac8edd1b46495c9ee92551c623e7c424818919e633d48db93a92342343c91a4f55a63e139c9718839278e46c42d9884f0b5a20f47aa8e9d03664594a449355026e04c409c884710663da4a1992749e934c7ca26cf1f04163d529e3c839036e3b9c9e3534ba5364d2a8fcc83510764b8c8fc944ca78f4c7c41c81e1068210449e38f5d215606bc0db9009107620f441a9031107e3d2497191f9247d4f1e94d93c725d610441a0883903c2082c0db883b106a40c484f92e322b23d2c3dd93f8a78f0d0441c81e104163a740db883b106a40c49718f4aa5d74c7c1a0883903c24bac74e8fa910764f1c0db909ea78f4a6c41c820b030638c49e38faca5d74a6c98f834110720784975884721b620d49c6909f106638e471892cca5d74c7c276931f107210449758833026e06dc41d8835213e3cac9719408a5d74c7c94d88390682078410592eb23aa06dc8b78e8510754bae98f929b10720c7c208834103c2082c7d48131027220ec23e92ed279e2124975826d06f63da442781b7102a4fe48ac4d2ba5364c7c6958ebb1c62219c94e916e9e974a6c8b791e922c54e2e9c5931ea69718f49a554198cfa5062a2ec1db290620fa84bc3a5080a0f8a738d31f26fa065c738531f906e4a6e94d931f1072))) (q (q (ReplayFast.packedGroup 6 0x20ec8388833111e0474085811f27b63ea420781972342507c8d881b3107a4b0c9de91f1109e20fc84b8e4520d2076c76782d705ba062c98491811b5a05ac8364e71823e4f6c2078839032e39c441981371f2e44f483e4f97a7b63e5c41c93011fd651749a74e71823e4f6c41c8197081e3ea49a7945d1ce244f29a7d07d107144f6961945d220e213a6f8c27700ce37c27cfcf9f22794b3e16692cea68b4d149a78ef2a7d721049f58f149de73bcc9a681e11fe646829a7c19b269d3ed674e879b1f69460e8c18841268a47426d5cdab22dd3b46348901f101e3b426c2cf49106a4d0c6c28d891e4220ec9e788331e82211c02281db204e36c437d922b1c3618f434983411a560dd482c8fcd1a76088c77c4d2b861e0c54695506da0da211c8138f0d1bd2017c81682231a4e059c65e5027866a409a9a6d34d21b63cdc42093eb20324d14727534d906a407c79b8839269a20ec4578ee910793cde79b884121c63cdc84893db2512210441d8ee9906a3ba42ab883525c620e48048e9d1c6a4fd49b1879f1cce4f747fe83e10a5216ac8d685c51f713cde9a28f49106a4fac79b88389de7104c2088841268646826d5cdab1ff9425e0ed909699a33344779534f9e3e4ea278ac84126863a8a910c81d1e913c7641a883b25c63c7420892210f3e3a749b18f15269e075c1a090aa9e3b20ec2ab8f1c9e2b20d441d8f1525c638bc3cf93631f5e399c9ee8ffd1c620d047ce83e50a523af48d5528590524a1441e91d19e924742722c84f081243dc7229068a50b4a1465dc5b9278e453a942c83b109e4a14423868b197642c46c18f49106a4a1442387bd107200e47af4cbb9976360e3cd8d82997732ec6648cc108063d2441a92d301524a1442393090f7a3b3c41c90351f524dd468288492832452a682cd051a063d047cc8f52a6eb4dd46d18848a5a74a1442392d31b0221247a0840f278e4d0c92a92c3277a213c950883f1d9e429c87b4f418d163d02950c84f278e4d0c345914f0c6e4a848f893b305a23a0a6c0d2d3216220ec7a48835250a211c41c80391b021eb47b0914a9b034f1c9848e9d1b02213c87b9089107d36069e38d80a2974f1c3d3884f1b0646342c0914aa5a742c441d8f49106a4a14423879b26121eb441c80391b4621249698f619c7641c47b08f9310663804006807124823792969c83b0f360d0441c819725a64c248c694830b0220fc86a93eb225a4df26d1d285108e20ec3cd83411072065c96993090f5a1eac6d190631aba49dc9be8f61268649126aec83b0a6e1d2c6ae90e51ada15646b588331ec237bc72050639b464a14423883b0f360d0441c819725a63d2441a803926121eb43d58e9b109e418c29b874b1aba43946b685591ad638ec7b08e41225a36d441992b11072065c94288470806076c90f8ebb062e46749a48cc1231536d66da934322e1418e6d192d310761e6c98487ad0fda49dc8318db32026378293bd3c71c6233d493b927f28ba20fc69093bc9bc320ec3cd8db31bc251ec70452d390761e6c98487ad0f564b4c789918f20e23d8441f85590b0220cc92b90d527d649fc718807110923574a6687eca16320ec41c8fa921623a743cd883f21ee4f1c4278d818b72452a6c1d3c71d3a43dc41f85ad2295506671d90711f254ac641c8825250a211c95894191b0636046ca8efca8334ac441d8e6f250a211c4128f49106a4d0c41d872b036620f4a0c8de71bda4ac496a88251e9220d48388833036e36849de883f06963a1a6f6c82525624b5494288471bda21248db93c725324ec48d893bd1076213c2db91f1107e10140ed8d72a317462c6688f90a5634d0c4128f49106a41f49428847104a1cac9e38ea323624ef441d883f2562076c6878f5d28064a6495c94a310654d9e9719366a50b4d0c9e39285109e204496192e4a50b20ec942884924aa4f3c419925119c6101476e4ce399c620fc41d8829253e337c942884924aa435c9a54cdf83b64a144248cdf19b6336466a8cdd24ee3d541a3833502d6414a9a5c829250a212492a92a110764f3c419929f278e4684671883f03b6336c66a90bf2696513c41c8e3123fa3d54349907702d6482285fc1db068242fa76ec83b250a212492a93cf10664f1c8a7901910524a7c8d08f4919c620fc1d281db1dba0aa441c92531efe3d5c766909b05ce49346a182b7056244fc91e8e6b1bb638ec7c7509b855220cc41f81db00760b2484d9167197e44fc1108f909d9b20ec942884924aa4f3c4198edd19c620fc9e3882923424a7c41c8f7f1eae494c972914f20320e940ed8cdf19b6336466a8cdd05be0b6c68793b3214a350c74e8ecd0f8a4a5c8328e0120f648f69e38839026e209494f91b11e9220fc0ed8347063248f49c59479227e3d2c71d8e6a9eaf1014671883f074a076c41d92851092337c66d8cd919aa33749288f5720e24f3495c8f671f6634b4a25929f283e34fc7259053a0a620e27abcce3080a494476e80bf018220fc0ed93c70076337c66d8cd919aa33747ab88251f7a46c494f88391f920d1c19a92b320f648240078f91048246fa7e4c83919be336c66c8cd519ba40b47e48173233a41ec66082231f2135ce9e388251d46152c8d88d73253e21243c683410f261e449c5947924ee40e46cc8f4b26a63d827abd2531071338e76e8839278e06cc41e90898b5a) (ReplayFast.packedGroup 6 0x3c2293dc3a5057a210493d84f310420b6c1c591b127624ecaa63d4c70192411aa10ce3b08ea11c492781e5201e36ec7d7840329960e94420883306720cbc883883d103a3f5c8b093db2842037c9d88fef237633cc856516180ba01941d28839057a100c8b090e70192032c97d9201233a0e6c01b801510a233d41ab81f920560ffa7ebc40329960e9415e884109e6531c7eb8cc1276203240678115284221441ab94c8a01f0794807883f0aae3d6a807c39f074a0af4201834107cd411ea638cc1019e21429a2c4f32689330641c8cc1106537a641c8833220e37a441e9047201e39346789408a15b42b41c48de8998300dca048cc11c99493e0f2924f217a493c87f8feca49f208c927863d29323fb6411924f1fda38ec23882bd1fae407c08b884127b6456c94d8475106620e409b81b5107a4efc8f8883f21da3a7280fc1171082151c80f4feda49e3fb44178dfe9fdb11a423d8e3b08e23fb47eb93db293e213c94d9107107a0e9441f9383277d527e409949e9fdb208c94d847510660efc883883d1bfe13cc8f88fed0bc14a6e94d8dffa706210294dc82f253611d42388e3b1bfe42f49b1924f09e637929b1d3631bff4a6c23d84690c7a13cca4f8dff2706213c2798475106611c471d924f1f7e3a8c78f8fed10720d1c0da8137107a06349df883f270a059c0b88eb9270e0e24a048ead1d4e010401b92e322a221426ffc84f1bfe0e2c6f390171d4d379642788331d463c7c2a38fed107206d409b883d031a4ef441f816b02ce0af47eb915b022a04246f282a31a1a37f46978eb9071242b2686c3991a1a3ab475392e31ca54d8e9b193db249e11c471d82bd1fad4a6e41788b10802213c2799363a7623d6e7fe88389bcb213c0658de4a8ef0e04a3b5383837220e26f2c0d3205637941c58ea69e7f1a3479f5415808620d4a0a9382a68b20847514d638b5a16cc41e838d109d3cfe35f8f3e9f6b20e441481b9108145be01b919c9f630c6c7d84ffd836a20f2883c1b510713a760e2818ca81320e4452919c9bfb37f414650938702424a9a8c1bb037220d442084e70bb933d66fe837f05194f6618e8838a5f70a8c14e8de4a03f045c08d8ea2a5c7098c000515181fe00029e3c839278e21040db93c71082104441d91511072067441a92e3203e4bec9ec8faf19ea07841a09351107a502474e910699eb4bec41c93c722a2407c41d883525c6210467a8ffd22de3d747da8d63268a20fc0ed83a5035e3d6c41e884926c64a6a7dad151107620d497192fb278e21048c693451f6a20fa67ac83b25f620e49e39151203e20d49718841068233d469f9457268a20fa67accf510920d0441d93d925f620e49e39151203e20d49718841082206742b692231c924d1441f81db074a06bc7a38fef107a3d749b191a325ea38dc94a86911f3e47e48ac88230b0e4adc3e085fb108d4f6697d8839278e454480f883b106a4b8c9a8883d27b220fca4b90f6a5f720d497d933925f620e49e39151203e21049f481e1108220ec3cf8e9d106a4b8c20881af107a0d0482a8ed10d225042768c1370682213c76893f710924f2c8b68fb7108e09c49299265101a1ddc81d53e990761e7c74e92fb109e20e49e39151203e20d4971884108224fa40d7883d26c63c747c18dab1d8a3b4278ed3c7107620d49718839108210448a88e9d203e50229f4d3c703c2210297dd3c7108220e497d8faf109e20e49e39151203e20ec41a92e3108210443d393e91d3a1e7c2b68f1d107e076ca21884927ee203c98f5443a2a24f1c4208f1d107e076c41d879f1d3a20d497193631072407c208819d28863f2c6d5916f1b1e38dc7ae90ab26ce451ca068339108e06bc18f92daa7d3213c3d393e8a03f20ec41a879b26a220f440d869123f145469e3883922a2407c41a53c790724f1c41f9343109e20447a4883520fa4f1c41f93431976213a9a1d34325da20ea9e3d3c7229e20e42d6883d288a3d246c6534390724d0c4148f49106a3ea42018f7f109d3ea641c883b1f52476c9e3914f10524fac1a09343032e51748388e6f1066460c41e93bd258647c441f884f03b649fc9f18e3100e24bbc8b888491c3618f46c28f6d217e211aa2ec829278e453c41c8f49106a0d040cb907d268651748f88f3aa3b7476c41a883b25c63d2420988391f5240c40cb9221278e0d0489e91831079476e41c91db22c6520c83e516390720d048ed9163032e20fc0ed91e91f52103c0d9883d278e0d049a1937d2279476e414883b20e220cc41c91db25c638ec1a08e71278e3ea420781971b2220f48429429109d36469218d9120ca4702842c83b20e220cc41c91db278e0d042078197210a50a696194291d363cc49fc8d210d2638fc7e65085a10a20e41a08e71278e103c6f882cf22ce408c9d9914ea2cf20ec8ed92e31c764f1c1a0840f032e459c67390a50f8a4c2442391f70f224ea2842d3c71d7a0e948424df19072065c1a08e71107641c441993c71f5237c49a193bc9f9b212442391f704e20c7c3c9878d1f9a33448a04df19be24f1c1a0840f250a20fc0ed83a527d635140c5816710a209a496783551d9e35041bd4e71823a042c08f93db107220ec7d4840f032e4a1473890711066425c40e91a1283e46c40d9883d25864ef48f8884f107e076c6a2818b02ce21449d283552301425e73888391052)) (q (ReplayFast.packedGroup 5 0x1a44206927326a2139ca268839290e3cbc9c191b106820e04883883f03b63d749af9476a20f4d442739383236216b4883544da89a4d469398836a12720e40da909326a13d7641b8f5d1dd549ce9c1884127fa49caa43c471290e20da797c1bb24e620dc41a883b08e2139c7978f5b0d2220a47a2941322b217840d78209109220f419f91f10afe51dc8c64f2f9e5e477441a4f2f8822100c42784131eb63cba8eec41323ba3d6e9fe88350d2220ec7ad8e3b24e620dc41a847122b2359c2a3917f081a0cfc9ec517fa4e620dc42486c124e645fa71dc83909e638ea9ecd3d921f549ce2069273276a078c879883509e61a444148e9f24e620d4279882926d14ed69398829106a4ed441e93bf107e0774279869121e6497c9398829106a13cc9b4d0f3073e4da29dad0f3106a1a4441484f31076521c9398839276a0e7418f8311108e48ec765883307c20f940ee832f23623a8ca55883ea76b0d0441c90f3107620d4a4393b5105213cc9398ea329123b7c98d50f3a70620d48799106a95752ac78f8839203217442d685b3216620f4921839d1ac6518a939c839037649cc41a84f31076521c41093d91c6a1a4441c91591d52467c41c9243037220f48d8857f23194ff60dd8838a12715fc41e4edf87023b7a7aecf5d212538ee0dd8834a90f521c4248e3b03ca10341cf93fc9c7720e423a9487109238ec0dc883310824d142798faa9c7711d4a43847b08d238ec9c18849268a20e4419806f1082452419f840d103a0c741b78fb10d5e4ee29a2cf1f26894ee642093b91e3e13cc18e88331c3609b498b88bd108e3b941bb9415109e0d347d2835122ae06ec1148de8a2934f648a45345a68a21027d8cfb125ae4c62a43d38327b2103441c81e51082521c27994cb249e11d4419847b08d23adc8d88ea31dda461c1a0945521f60ddc70d94a52942213c7d28841248620f49d891f107c60e649d954879d6e2104a4384f32762441aa43c3411d6e532c420884f290e20fc27993bd220f441c41e54cba996213c420880b220e20f427993b0a9974f649278403108211d441994cb0d7e13cc4108ea31e3e40a4a6b884110421afc3b38f3f1d7a1e6c3f64f3f88ea20cc420882109e63cfc4238ea31072011c78f91b10d7e100c7888839108240642018339065e441c41e85ad276242b40998ced2811532ea65883f201e20e442084f3277a3ff2807c81d1081532e41c8197249e100ca65900f03ca210423a883308e238ec6dd8faf27560ce41979421220e207441e8fd7277a4f6c8b053ab8806532c1d28839057a20cc1f3837727560df41bf834d06ae09dc883883d298e49ec084920122de) (ReplayFast.packedGroup 1 0x7dacfb51bfe4d449fe8834a6a320ec41c81bb26a2521c2739273231a3b9c8499158a4e7))))))
set_option maxRecDepth 65536 in
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 2531, ReplayFast.get4 done.1 2010] = [0x200000200000000110001000000000021020000000000000210200000000000, 0x200000200000000110001000000000022020000000000000210200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ ([0x200000200000000110001000000000021020000000000000210200000000000, 0x200000200000000110001000000000022020000000000000210200000000000] : List Nat), Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 2531
  · exact hg 2010
end TripleACollective

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[6,40,48], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleACollective.s0 := TripleACollective.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000200000000110001000000000021020000000000000210200000000000 := TripleACollective.collect (Q7.OrbitH7.ext p d) hc 0x200000200000000110001000000000021020000000000000210200000000000 (by decide)
  refine peel_all [45, 52, 57, 113, 120, 125, 168, 184, 188, 225, 249] 0x200000200000000110001000000000021020000000000000210200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[6,40,48], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleACollective.s0 := TripleACollective.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000200000000110001000000000022020000000000000210200000000000 := TripleACollective.collect (Q7.OrbitH7.ext p d) hc 0x200000200000000110001000000000022020000000000000210200000000000 (by decide)
  refine peel_all [45, 52, 57, 113, 121, 125, 168, 184, 188, 225, 249] 0x200000200000000110001000000000022020000000000000210200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  by_cases e0 : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1)
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
