import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3345686d)) (.fork (leaf 0x1021e43b839) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3345688d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x134838)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x4f01e)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf7de825a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xc0d7a2f2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12a64d276)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19623445883) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x129822)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc728e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11ae2e26e)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1422741081d)) (.fork (leaf 0x1b22644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1035ff3fc)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x122814)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e684ce)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x20220438861) (leaf 0x148689510))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1722dc5a8b3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114621440)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2744a815) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfe5f525e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc7d8830e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x132e5e27c)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12b8a6)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb7d68236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xea1942a845)) (.fork (leaf 0x1b627c4d893) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x109e0c416)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x124818)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13d673282)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1f61ec3585b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdfdb836e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2844f897) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11161b434)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7506a)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfb5ef3dc)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc4581300)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13d84a)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12a8a4)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11a804)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ee36270)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda1ac1682b)) (.fork (leaf 0x17627c4e89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106605262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x123816)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x130830)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcbd9031e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x134e624c2)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf3de0258)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbcd722e2)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x126645274)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12266)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x12589a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1428d4)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdedb624c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x6704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12e82c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc2d7e23c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x10616d) (leaf 0x12c651278)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2444688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xea5cd252)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xb1d5c2b6)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x138840)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xea1941a825)) (.fork (leaf 0x1722844c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1318b2)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xd1d9c244)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1408d0)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x104147) (leaf 0xe3dc037e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63cc5d8b3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x115623444)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12222408809)) (.fork (leaf 0x16e2644b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xff5f73ec)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc9d8c240)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x133e604be)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf1ddc256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb9d6c236)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x124e42274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b627c4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13ee76282)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3b85f) (leaf 0x144858))) (.fork (.fork (leaf 0x109145) (leaf 0xe0dba372)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394568a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2744c895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf225c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb5d64234)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1398c2)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x108e0a264)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd55a3246)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13be70280)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19226444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe6dc638a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x118e2a26c)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xcdd94242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x136e664ca)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x85)) (.fork (leaf 0x16224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf5de4258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11d88a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x128649276)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2844e81d) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14266)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x141e7c284)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4688b1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x143856))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12681c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10fe18268)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5702e)) (.fork (leaf 0x16625449883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf8dea25a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11e80c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13c8c8)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19623c45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe95cb252)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xb0d5a2b2)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11be3026e)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xda19416825)) (.fork (leaf 0x1722644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x103e003fe)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1386694d0)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe35bf24e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114e22442)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x14620c11803)) (.fork (leaf 0x10e195) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfedf63ea)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x120810)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f4bc)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13e2444788b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf0dda256)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb8d6a236)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13a844)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10a60d418)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd7da8248)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13de744e6)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x146685286))) (.fork (.fork (leaf 0x103145) (leaf 0xe05b9370)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x2bb))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11f80e)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12f65727a)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19a2744888d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xed5d3254)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb4d62234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11fe38270)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1622b41882d)) (.fork (leaf 0x1762744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x107607262)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd45a1246)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13b66f280)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 1 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19224444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a8d3)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x117e2826c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x101dfc260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x121892)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x13666527e)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023e478881)) (.fork (leaf 0x1a224447889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf4de2258)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xbdd742e6)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13b846)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c440871)) (.fork (leaf 0x17a2844e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10d613266)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xdbdb024a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14167b284)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x145683286))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xdf5b736c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b3))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x110e1a432)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x72064)) (.fork (leaf 0x16a2644a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfadee25c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc357f2fc)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12d653278)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xeb5cf252)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb2d5e2ba)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11de34270)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22e44c889) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x105e04262)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd259d338)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13a66d280)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0x128820)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da394668c5)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15222414809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xffdf83ee)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcad8e240)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x1346614c0)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10ea1b)) (.fork (leaf 0x11018f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12c828)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbbd702de)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x125643484)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1338b6)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd9dac248)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13f6774ec)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x147e88288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12789e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c5b8a7)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12f82e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2744680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xeedd63aa)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb6d66234)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x121e3c272)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10960b414)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd5da4346)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x141852)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11e23445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc8250)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1378be)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x102dfe3fa)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xced96242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x87)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12d8aa)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbfd782ee)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12964b276)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x14267d284)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023c4748d1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdd5b3364)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x5602c)) (.fork (leaf 0x12e25449883) (leaf 0x14b866))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf85e925a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc157b2f4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13c848)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1298a2)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ee3cc738e3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11b62f26e)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7a0d416825)) (.fork (leaf 0x1422644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x103e00260)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x122894)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13866927e)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x20220430841) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17a2ec5a8b3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xda19422825) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x12620c09803)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfedf625e)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc8589310)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13365f27c)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10f18d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf05d9256)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8569236)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12363f272)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10a60d264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x124898)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13de74282)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x102a03) (leaf 0x145e84506))) (.fork (.fork (leaf 0x102145) (leaf 0xe05b924c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2844f88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x111e1c268)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x79072)) (.fork (leaf 0x1aa2744a893) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf025c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc4d82302)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13d8ca)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2744888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xecdd2254)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb4561234)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11f637270)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x106e06262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x123896)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15224444809) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba36c668cb)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xde13c1780f)) (.fork (leaf 0x16e27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x121812)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13f8ce)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf45e1258)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbd5732e4)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x126e46274)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744a88d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12422)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x140e7a284)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdf5b724c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x110e1a268)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x6a054)) (.fork (leaf 0x13a2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12e8ac)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc357f23c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10c16d) (leaf 0x12ce52278)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19a2444688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeadce252)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb255d2b8)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1388c0)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22844c889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x105603262)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd1d9c336)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139e6c280)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe45c124e)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba354668c5)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xffdf825e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xca58d240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x13466127c)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x10d18f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf25dd256)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba56d236)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x125643274)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x133836)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xd95ab248)) (leaf 0x1722dc59897)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12781e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x63e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x113e2026a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744c895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf23e2)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc6d8623e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x130e5a27a)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xee5d53a8)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb6565234)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12163b272)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b62744d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10960b264)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd5da4246)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13be704de)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1922a444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe75c738c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13783e)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1541a815)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x102dfe260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xce595242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13766727e)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x7)) (.fork (leaf 0x1a224446889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12d82a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbf57723a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x128e4a276)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14426)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x141e7c4f6)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144681286))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12689c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3545a895)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x5b036)) (.fork (leaf 0x1a625449883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf95eb25a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x11e88c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12be50278)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe9dcc252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb155b2b4)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11c63126e)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644a889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x131832)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xd159b244)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x140850)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x101147) (leaf 0xe3dc024e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x17e2ec5b8b3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11562326a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xff5f725e)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x120890)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x133e6027c)) (leaf 0x1ce38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf15db256)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb956b236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x13a8c4)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd85a9248)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13e675282)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0x105145) (leaf 0xe0dba24c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13583a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa25449815) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfc5f13e0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x11f88e)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xeddd4254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb5563234)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x139842)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x720dc1a833)) (.fork (leaf 0x1b62744d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1328b4)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd4da2246)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe6dc6250)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11862926c)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1025fd260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcd593242)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5)) (.fork (leaf 0x14224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf55e3258)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11d80a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13b8c6)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e440879)) (.fork (leaf 0x1422744681d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613424)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14167b4f4)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e638c59873)) (.fork (leaf 0x1f61ec3986b) (leaf 0x145683504))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdfdb824c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4d897) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11161b268)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x73066)) (.fork (leaf 0x1aa2644a893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef25c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc3d802fe)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12de54278)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19a2744688b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12a824)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb355f2bc)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11e635270)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2744d893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd2d9e33a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13a66d4d8)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 5 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1288a0)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3946a8c5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19222424809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xcb58f240)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x134e6227c)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12c8a8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbc5712e0)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x125e44274)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1ac32863)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10c611266)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12581a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x142854)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f861) (leaf 0x148689288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe25bd24e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x17a2ec568ab)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44e895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12f8ae)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xc758730c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13e84c)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19a2b44680d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12b826)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11b806)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x20230440841)) (.fork (leaf 0x17627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10aa13) (leaf 0x109e0c264)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd65a5348)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1418d2)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe7dc838e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728e3)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11a62d26e)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1035ff260)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xcf597242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x4e01c)) (.fork (leaf 0x1a228448889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf75e725a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xc05792f0)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x129e4c276)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615428)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xdcdb2362)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14267d4f8)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2242211c42310fd10a643f864709a2140a213c4d70a0507c62c481f10b351096373823482b3056444244238a06243c28044218d16223a20fc1ed0471106e1148238881321fc3238408880b1fe440084051119106633f88290f69105637685d109ae1222209c8470be1103e444826111c60972130c2611111037606e85691119102643f876b09ba140a202c2e906e50cce446832b0666028c1a7823688072214077839305ad089638982250e31100644388490be10fe6077833c87e720bc40943ed8d121c4a1efc71b12621c621edc8450d9e1c4a0a9c15311090f4e417883305250f463d187a504690f3e283887e87930fe442a8886878f1c8c1e3428385020a0c11943c78e4e08e21e2c50b10fd0f0e44381b7119a06ca1e0c2f50f4222321dfc27b04ee08ca13fc27f04fa08ca1dccd0b1a350b861708b62876b0b845b043af85c22d7a1d5c2e116b90ea61708b5a853f0a7c53c43a7853e29da1d1c29f14e90e8614f8a72873f0a7c53840f381e629aa1cec0f314d10e360798a66871703cc532436981e6298a153c2a714990d9e1538a4a86cb0a9c5244363854e291a1b0c2a714890d7e0058a3c86bb0bdc4f5433985ee27a219bc2f713cd0cd617b89e4865f04fc4e442e585ca26e2194c2e5136d0b9e17389aa86170b9c4d442d593360c2c16a898c85f30c2c4c4420f90ee083a175c4e710ce18e2171cb750d162dda170cb5700022d6216bc14f11090afe4e089c300fb128403e888a854f29041298a4281e7297c53080f1910a03c407988870ae2223a151ca4f118e294214fca6d04d229ba0a5ca2f145a28144608a068017002c50d8a2a80170ca40a582f713da0b7c4ef82eb139e0b944df82a705460afc16b82e1053e002c68c8d17129d002e005895c853f0a7c4b542e185c225d216bc2d713050afe15f899285470a8c4d142a785c626c20a5c2f705be04fc17282e71402280c4f889eb13b627744e989cb137226ac17c82d5054e262c4c6898712f6052c4bc42f993360be44cb432985ee0b7c09f8a1714322814503832713fa27ac4ee89c9138222e44e14327940e28144f788bf13e10c2e1858977047625e2185c2a712f50be628b888085ef278413289e285bf04fc17589cc827f0bdc17c82df05aa0a9c4ce899f132e262c4c6898712f604fc4bc42f985ce26b217bc2e513750bae17582e705c626ba175c2e513790b9e4d28003134d0b964d9823d13690b8e15182df13410a8e15f82a313210afe16b82bf13010b5e17082d712e50b8617082e31a2e34544a642e38016256a170c29f12d10b7e15182d5131d0a8e15f82a312fd0afe16b82bf12e10b5e16b82df1a2a344c4a542df8016256216bc29f12cd0b5615182a712f90a8e15f82a312dd0afe15f82d51a2634444a442d58016255a15fc29f12c90a9e151896d054e0afc6878d0d12890afe0058952854f0a7c4b042a385460a9c6888d0f128d0a9e00589548547258c14fc87b12bd002e43b89508013002447d800a853b002447c800a851b002447b800a850f002447a800a850b0024476800a800f002446f800a800b0014457800684d30014456800684cb0014455800680070014454800680030004453800284a700044528002847b00044518002847700044508002847321f443c889a846f21ec43b8898846b21e443e8896846721dc43d889484632014005422f9006002a116c69b000d08ae34c800684531a5400342278d26001a112c691000d086e347800684331a3400342158cd6000a109c6670005083633180028417160c00341ff8b02001a0fec57d000d07ee2bd800683f315dc00341f78aea001a0fac573000d07ce2a8800283e3153400141ed8996001a0f5c4c7000d07a6262800683c3130c00341d3897a001a0e4c4870005071624280028387120c00141ab8902001a0d3c47f000d068e23e8006834311ec003419d88f2001a0cac477000d061e23a800682eb11c4003416f88de001a0a6c4430005052e21f8002827f10f40014139800e10ec0024137800e10e40024135800e10dc0024131800e10cc002412d800e10c4002412b800610bc0004127800610b40004123800610ac0004115800610a400041118006109c000410b8006109400041078012108c005410587460022081c39f00110406173800881ff08f400240fd8476001207dc239000903e611b800481ef08d400240f584660012071c23100090386117800481bf08b400240cb84560012064c1fb0001031e0fb8000818b07c400040c3820a0012052c1030009028e0808004814303fc002409781fa001204ac0fb0009024e07c8004812303dc002408f81ea0012046c0cb0001022e06480008113031c0004087818a0002042c0970009020e04a80048103024c002406781220012032c08d0009018e045800480c30224002405f810e001202ec0850009016e032800080b3018c000405780c2000202ac05b0001014e02b800480a30154002404f80a60012026c0510009012e027800480930134002402f80960012016c049000900ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x22421b8c371112107be1298554836306c444341b38366221a0d7c1af110d001e00381ee836b06d4443425b84b622221bbc377112116063dc888c8aff1eec446457d8b3e220a2bdc599110515e62d088828aef166c44145278f7a2232292c29d10e1098e131888884b3096444445238f662232290c5231101122611e84888a3b149c440445f8a3a22021b2c52511010cde2908880807b00f422f888285cf0d9419b8a371472052c4408a1b1442282c17389ef09d227c219bca1b066d15d660c847d183515ce323828c8ae30904123823287b7088410f83db111d15b643f8459088115a63aa89330eb513be448837506e621ac47384ee88331064446456185e608ca2afc89106ea239c1b945378a6e266219bc3371449009e0138cde8ab3009c66e42bf857e2712286c50d13a9154e0c788c90325154644582d30cfe1c1a284c23d04f614222a7cb010c0e2c0a2a6cc190e52306a2a5c787110115263b580290eae1a8411a45478492090c3ab4545967a0b7c59d4543961e2c445808b0315ea237457645418be2221a29ec84b108a223c10f83468a77139c316450f8c8218ba277c2490ea90e661cc8888888f03bc1a2440185060f2a1bcc887036a06b41a280610979055e0ab888486bf1c94390889e8683205c367888a8673221c0dc81b4865f221c25c8400864f0e5c087837885ef114435842df8cb62202153c0db09190a8e0ca81a70d5d0a7e15287291115097e12f8888827f0d0444740dd8476111a06dc0db01ba220a079c6d90daa08d204fcbc704ea2f22005c2a30a760a7c07982e514ba0a9c19c832f001604fc16f82f7147a28fc193835f13e227bc5178a2d1382270c04f84ef10fd0d7e4e489dd06be27c451789d30a1e22021afc9eb13b227a44ff8a131436289a197c32f13f20d7c0a58a0e86730d7c0a58339142628a40058a3e8a77045c54342a395362a6429d8a8905462a2a29dc2e514b20e741d38367822e2a12172c3670a760cdc51482e50672285229dca3b066e286c512433785ca2844507832705cf0b544fa42e585aa0cbc4fd42d5866e14ec29e82e505ce14dc16a453d857e271a29dc50d13ad14de4448885132e011c4ca45359692001c5a54529970600145c2451f972209245c9451b989e1e2462645178a2e223465887fb195d145e65783831961009e0138cdb105a3362013c88d004d144e67d829d19f90d7668180091a090ce619789ff06ba143416f89da865f0ce428982bf065d144e28689d8857f270415f887f00f6270a08bca7b022e29ec2c68a7c822f220c53e811711210b8e4448b7716ea0b8c111888e835b06b4443450d93a2119c4e9450b945a28bc2a58545047114260388068889f1a843b5844f0d61141e3b584590d3e1ac2280c0b3046d13ee3b9876f113d13e636e8493091113de44687b9125e1eea27ac811127220620dbc1b7110d13ce0428067031913c6416888c899f167444144cd8a5a08e2265c17702f208ca264c8290f2a206a051c0a3046d131e32581db11051316284887e898722ec0c844c18376034c0c944bf87c206fc0c744bd869e0d4411b44bb86120c1c11944b38d7e1b2411c44ad911619fc3b286d71052129a124c89104922222254c88b0e0624bc38244a78dfe222a252c7b51119128e0dd81b4812706b40d98093094306f411b449d83be18ba24bcc930fba3252247c75d122e1d7a246c18d116a06421c1c3831121121e1248372890b22441ba88e506dd0f061e0836e88db124c281414f8b6216b444f4091910a22242268397086609640a780df012208da146c5890ba618ba01ac8451092223c201888680671a7c11a40298dd61a7c3ab402799b2336c1468831111500960128027009600cc43f80351106220432384d1005221a4241888708da2222241c6570b9a18ca240c88f07220dca23fc6470c5d11f639a872f047105561f38292806f232c0aa4029910a00a40128037009a1134448425d84ba222223dcab71599070658081c11605104e443856d082511e638e890b0e2d11de44882fb072211ba215c7071115072625a81c907bd109644882fb03fb0e4c2374037806a220c0138029110a00dc400889106e20e5c44441f183fa220a01bc42b110e1734019887f006a220c3238037000608ec42488810f1e134432b84b908ea17c4291852b047208940f8842488eb221c44181f503fa17e2239c55d0aa90db6448836d11de0dc2238c2e9111911be1b68890885b330c1438cc488572224442804b004e009421688cb085511b6442846d119605541cb889088db10cc448446b8f0e0f7a234c8151252206a233c4bb1101118e5f58c0088c331641428c5a888b3394222444d91120e5c12e41f783ee33ba222c1f719d910d621a888a88871f5c3ea889e888321fc32384d10a09106e10c821b0d5d0826104841a887f13c427a852288371a0c44641fb910616740fd859a83ff07ac20d41fd83fe07f42cc441b883608e20fac1f5110510a6214887e887b133c244420f91c22234341820e8877158c11c443991120e5c12f44298ed610a220dc41b04561aba21bc4dd10ce1d6a21ac29711c20a6220dc1eb083510ce442839702a50d4e649835319290a3666c83e919b507de674828d19d507d60fa81f70b3110c62ea85d3046910963748424885722142158154885f18c44948636885b22140a9842b872e)) (q (ReplayFast.packedGroup 6 0x8ca0d9c88d0afe18740ca81a30af506c60d888cb0365030608781fc817f030405f889c8c9718b448f86328c8b131c3194425884a221231ec58b0b1208d231dc45101b903ae075858488e716242394637911619fc301449b90fe126c29583ce8c57139c43f8767093614ac32383ce8c532234293857f0cf6159411c46258cea1642311c10f110619042c6863687d30fa41eb88168c43012c02780ae8c3f08cc26580cc8c3b1f643ed82388c33043c441858d08fd185e17a82e905f6223441588128ac30eb42b0407d80fa21fa0a9c2df0c6500de442803702a518561ee856187d2204a1b7c36f11a60dda178c2f10ac1184e0f281e71139043632a863d085d00e601c809d021a00c20c2c657110d060e0c281830465183e16f862c860b195431d863283c7078c3194303860a0c0c119415d82ba058411b460d80f20a4a305c3d707950fa641683e9111918260ed84828c0f137c24442d985b21ddc445424b8496093411946058f3a1e7c11a460391161d94253460190fe02dc03a80ac8ba331d464343ab98d231141d545b597ea303a2d7cbf5181116b65e68be28b4f2e8c5db453597462ef228fc5350a3d168e5838b1a8b432c1c590459f873e2bc22cecadb15e1166e56d8af686d30da45664117822e2aa22ccca8f1551151608b8aa28a6f2a3c55145298a2e16d46194517875216bc61043a9871616b4605438b8716169c5fb438b8652168c5f24329865215145e7432985c614a45dc42e385c60ca41c583a916d90b8e1718ba48653144c19485a11665144e287859f1639143e21e859d161110f61cf859b15e50e7e1cf859915b90e7e1b48537159d0da61b0839f15710d8608b83691549045e1b08117152110b6087811d0a1e220a202c40511210ffe3748491047a171c25a843c842f0ffc10b42d585aa174217cc2d514420be428b8a3486c30b541b085131445009e21680268b8710b42e1451b8a36170a2ffcc91194117f66478ca08bf7324464f45f9991e327a2fbcc6f190117d66378c7e8be730f41da45f1982e30b22f7cc15185917b660b8c2a8bd7305461545e997d6300a2f3cbc317b117965e28bda87470e8c5d742e1964e0b822f1cb2905c1178657f8b128bbf2bf458945db95fe2c522eccad515cd002e0058ac48baf002c56145d194420d8216ac5d105aa27da2e8c9f314190d76679835c874f33c41ae439d99e633da1b3ccf119ed0b961728aac86170b94555400b85ca002c55742e786162a4a172c5d106ce0e9c1ce82e705ca296a2e8c30b152d172e1858a9486bb33d41ae41f799ce07da013ccd7004d170e66a80268ab3334c2ac45b999a21562216ccad0859146e655842c8a1b329c286445b994a116a1dacc4b07690ebe62483ae88c3311c230851b18a511862308c5e8b6b30742d7cc070b5b2fcc2d3cbe10b472f2c2a2cbb50a530b8c5d043a396e60e8a1d0cb7107410e365b7838c8a3f2dac1c542e38752147c2948b6905c62de2294c529170d147e28f8b9485c32ce41704363966e0d8a19acb35066914d65988328875316841d48535165e151459f45358a6a2d322d0cb190b3f2c142cecaef0b372b642cccacb0a6f2ad41cfcaa106d3045c546436194660be208bc517022e0e7c1b48a5314620d8208bc11714fd145e50f851393e6282215fc987057d0ee64c282be86bb0ee41ae85131a010d761ae8d0887730ee428b851319fd145e1ae8d06885b10b46608517196d10b62168cca8a1b143465f8517196914362168cc888b7116c65e85171965116e2168cc6876b0ed428d8c56876b118463143af875e146c62a43af88c231821d5c3ab0a3631421d5c46118b90e8e1d183ab05c62e021d5c529171d0e8e28f8b9c87430e841d182e316fd0e8e2948b8c8743147c5cd438d871a0e841718b7c874314a45c5438d8a3e2e621c5c38b071a0b8c5bd438d8a522e221c5c51f172d0b86170838b0a8a2d1a1c5c53516a90d8e1da83630a8a2d121b1c53516a50cd61d783350a8a2d0a19ac53516a10ca61d583290a8a2d02194c535169d0c2e18583a305ce295c1c6430b822e2a0a17cc2f907420e2c1b18a5485f3045c54042bf866a143415f832906160be429b430188b600f443f42f58602223c17a879b11190e6665c839919750d063c7888081d30f641f583e70681024e0498886819b094c08c80e901991546167888b10521542034c23d00da01a22cbc8670a7513e611e84f8898706ec06984c3098111ce12984728947221c07284a288db21fc26a846c887f2114447884910960fe4443441d887e220220ac23d08290e56415879d102500261ca800905ba102c20e450590fe141448283c482131d5c48a875e81ab09a41a880e702ba0354084409984ca026219ec33d111d16562fb88868b27168c44142938526222a2c8c0010cdd163e3db888c882f001434e429d853a105a056c0ad10fd140e281887e8b0f141443f420180020802142c2850f250cae195888c8b0b094c06642918522222a14ac29511150a5e14b888a85370a6c44542998532222a2c1c2690b0d155611e8068814f029c43f40a9815221fa055c0ab10fd02be057887e806308ec018432d865a2232198c33111190e9619f888e868f0d1c4474345868a223a1a1c343111d0a1e14383a482a30544442413b8276220a09ec13d11050dd61ba889086df0dbc448437386e6) (ReplayFast.packedGroup 6 0xc0e18182008acb18742b2858e88b7116c2fa4273892e223a137c26f04e622723ddc7bb0a9a222a023c0471109017602e8061031d1f0e3988c3508c11f063b28546836306c444347bf80ce02140c7406580ca02040c747bd90fe0f3c47e84c48f7730641558c1a8f73008400f80b710fe14cc44047b78cae22023dac631124e18ba139cbc704e62f22137cbc9178e09bc444427384e6222238bc75300671a8401945bb89ae12442dd879281771c5c43f40b5865e02d405d84bc8f67220c22c86510aed1ebe07d82368f5b221c575854f0c9f2bd4585414191061164327403b807605840a044a1837612823d4c27907ba0f2a19ec33d01c60d123d3c88d0ac612923d0c88702ea07e4112479b8dbe1b8c11a47938dc612dc244479189ce1e3a353c37f0d4d150e588854315d62bd23c7c6e10f0e15a2264c84509911bbe36b86ee884321fc3b584590b0d088e11184208e770f4439d40a7809a0144053478b8e5a31ea3c4c0290eae1e163508430895b01e42564783911e0e4c19e477f911e0e4c1a2435986b21f7444744eb89da13ac11a460380f201ec30140eb823203aa3bcc4ed0ef11dee2e6884910390a56445829b116e0a52136c0f504da08da23fc63d08fd1de608a810b0ef1150632b85408eef1ddc446443391122214021839704ba014c219407d911a20a43ca877680f701ec03e47798c8218f431747778b1e2464293476f8b9a211c40e47698d121642312c79d0c491d7e067875d83ae062a3a9c4dd0ed61d5a312c69f0c491d3e2c683728e9b077c0c544e5911a08d430284e48e931db43b282928e8f139c440474190fe1164204473f8f2a1cee422881c89d3139c440422b89d222020d0c6b9034208ac11c44e189c2197239cc66d0dc2205a39bc847102102ae05480650155133629584cc8143062c050818e808f011c444422384462222332ca1b029517ce1ee829288bb1814312445b8cca17ca1d5c45d0cca0eaa1ccc39908b5118633284608b970ee42e5451f8aae147a171c3b90aae0afc1718bbc871b155c1c6450f87720afc2878b208743155c1d043a38aae0e8a173c3b905cd045e15f83b9022d0b961dc82e487170afc2ab83b9071630222cfc3b9057e167a21ec3b9057e10f21d4c2bf0aae0ee41d44329857e0ee42ab832917c5151615f83b90a89144e1dc82bf0a251cce15f83b90a1e2c6a1b4c3b9057e0da21b0c3b9057e0d820a5c3b9057e052a1cfc3b9057e0e7c57b45d98016176228dc3990a35009e1cc80268b870e642e1450d873214322fbc45d0bed17d622e85f4875f19941d743b58cca30fc1da473188ba31aa396c45d18d9136626a84d904691a063bd852484131a04104888a81db03b42c2472b911a08dc25e820706591ca6447872381de06d238fc1c1161d1c5e05788b101591c3607b82368b27220c2c98919099d05460a888d302b11c2e4488397023611ba383cb0103a22c0a382c5cd10922042258c4b10e2d1c0e44582cf086914ce517853314591c0606d856703251bfe2e684830cae247c31646fd8f2a18742bf41d383a61c6237dc67d0471193e32785768def0afc1dc8a9f06d11bc603c807b094d1bbe3b28756889321fc05588b5015d0376232844901b91b7603981bd03251b6e07781568db318c431a84e308611b565d98bd70d9b2eec360cb9f174d1a6e5e98b9f0b4d175e0fb85b9088a1b321adc7dd06b6223a185c64700f221fa005c3b90bae0c2c54e866f0d82002a185c30b001519be0b28a8888bb224463282f518cd0ee652780db14a10e661cc8890857f0afc34d887f08ba0ee22abc5570cde222a332cc4318821994369c77d10fd1b3667c835c8d830b9c172404187220cf2012c041004a00c235ec7ed0fd608e235dc2cf058d139633a84a4845313842728234843708ac10d8714843308a410c871c8a4308ac10d871c82eb14840ba845e8cc321fc29684550cc2240c2c346b78a5e14c444f46618cc221fa01fc025007e00c21c1c7fb07062232356c2050401089e35982270d61080610f8200879b0f341e546ab84d608da354c3f7079501ae03f806a8d4f0dec44e46a59912325a351cab102e62aca17cca9f0a6d0b566068c2282970b540a582f8863b0c741a2469d82da02e4003469b877200f415f4699974e2eea2d5cab10b562aca34bc0ad009202a20b2cab102ca2aca34ac3c708f20f7c34384af047104fe447813f11c60d12349c727095e1c62348cc7719110846445868110ee08420e3c073038e154a347c367074d1a3656b8ade8d1703640c5468387b20f2a308cb010c222c0a33cc0d9066107e62ca81f90a81088611087128cef091411f82328cdf2d941048b668cdb21141fe888e8ccb310416c8c428aaf2d943408b66865f0d3433241ef8aae07ba05ec84909720cbc0fc8594816f28bc51680b7017a08da335c58d110519a66088c2680d701ac2aa466787220dda2bcc045007108861108200833b15dc0ce8578853f0a7c11b46658696227220fcadf15e90dbe1b78890844b220425c8719044a107c290465b90fe1154359865b034e240c262466389221222225c44b01b9147628e890b066d068635881a10d71198622a852d0989121644883810909197e440852b095e1482193c381064d197625a848889e30e5c23743eb87d613c232dc1a70342161a314c88d0c3a18a2329c09b013a))) (q (q (ReplayFast.packedGroup 6 0x2c2a2acc885153e059419445039846140a29cca2f145a14e405b4445804e0e640fb8559073a11141ae45e189be1782460c269100d22fe2a78aec917322e428f450b8a16225229dc6570a7522ee31c8c8a91731b0c2d14503875e1e2a0cac1950a0522de3db822b0c5922d63d681c116150ce644381e5067122be591836286b7324c1ad8c94915b16dc321863291572aec43b48a997a221ea29cc2690a71229e0f28006914b235c0d748a3831a230c0c748a188f62b82361c47b0b3917de5e38bc90bee1b0c44f485d8ab211122d6c85d0b59226e606886f97a221ec5fc426b978e09ac5e4469b8d3621ea253c829094d1eb65708aeb0f5a2bd44374899963e0cd2289c5130a3d225e22a86b290e3324c4388c94892b12d424a4895973e0ca2449c2d1053921f62d385ac8ce719cc3b4486d825a0f1c257846a90c3114c2968504907b0b7c0da47278d0e11e2258c4cd0a090f3e39384b0832b06541e74607892612d4303468f804e156434748058d9e201234dcbb317522eec34d41b7837206da253c67f094d03b6446867d10c1033e06780ec902b19b41fb881a8fd32c040e68b028b0b033c2c2475b84ca08e21e6c3ef07991a3e0fb84450d1d1c7e4478c83191220522dcc5b908891b9636587870eb50afe372871f107a0afa1d5c6e5107a1c7c1d546f78e3e20f437b45ad8dca16b2171c71f107a1fa4171450f907a1c7c28745e98dca17a2231c6e508c5045e41e811687171b9441e871f0fd20e2a2cfc83d0e3e167a21ec83d0e3e10f21d4c6e50e3e20f43f483a88a8b20f42a24513907a1c7c2894733907a1c7c3994369907a1c7c1b44361907a0d820a5c83d029511ee38f847a873f1c7c41e839e8bb31c7c2ec400b8e3e002c56a8ae883ef21b40fb444590da111243dc6e517cd21e638f8ad290ef1c7c56848758dca2fa2194c71f0dca20f45d983288baf21b42e185d690e70704575487186b6099435e486f961a2b5c2ce4465905201e4445444b88ca112a2d0c5a106691f3641587cc86430fac190867f0a4d10ae33f842a90db21b44478ce110a6338a436cce103be338a372cbdd0dca2f7a2a1cafb0a8521a616f863283a30f3c47f83c4839b07440e682368e3f2b1c0be8ac88b9f221c5768af90e3d05f62e7817d110d21963c58c8a90c322343ec852690bb169c42dc5a30a3d216644687d90eed215e56b81c115be193a42ac0d903ae1b72427c38306e1164611a879b0b21213606880cc909722241cb824304b1210625081b68ccb199441ec9ef045627c2416cae115ea20b233cc461177d155e44683810cf1145e2de85bf046913de06b818c8857222c3b2842a87fb046408d82828773158c27b4333911a08dc103833285370cd45858b1e814b029411b4089811206b2033c29300ce0a6a15fc7e907fa0ee42ab82bf0a2e30da19ac7e906690eae3f483aa8a3f1fa428f43638fd20d8a2f1c7e90bc50b863f482e086531fa419446b7903e1ada41dc4d30ed61d8241cc89105d2016e1c0837280af015c02d81ac869303bc1a4483788b2220a41ac87f0eea1164281483384860e5c1b646d597821b521f9c6d707e520c643386e110210cc644680d706a20cc2346cb0f0a86153c346482f87d620ac0c5435b86b20d6c11b42f585ea22422d9cab10b662aca416c1c11615205664b8c99092e31cc2e84807978e2f2404f86aa900b20a439f44e39122138c468847690071ce42e984ea9003171c15347fb800a08e23fbc86708621cfa020c041111d1dbe433876e8fe3223c07787828f23219c3c845c7837e06e444e45c58b8a171c11a47ef978e12cc5e447ed911e0e6c1fc47e9965a076c59542e585ca2a7c55347e78a4624fc252453f87d620a414b45398a7214fc11c47e389a22202076c17705fe03b23f0c8d703111f7e25c81748fbb0b1c16882cb11391c5606580e10531199e07f80f905310fe644783f707f1138e17d866689bf137c271823482bf058c0af889c81331c4c49a871480cb08dc250807700bb01943df805d01311f5e2a68c2288e3223c41484708f930f1c11c86870e391bee44688290c3a1bf403e85630df51e260c888bb03251d9e03b82368eab1b843c387548e632c040e68b028e5b222c14c88bb0535178632b862c8bb717842ed8b0116062be457688dd15d51b1e3b286d70ec107862c381e10a05194643586308bef2f1c3638bc88beb069c0c3836486f30de444743b5876a17da1c6c3b50be90cd619a838c85cb0b9456045f78e5a17da31cc72d18f914a61fe8c1f186d0eae1d58557057e0ee429443a187422eb2230c3a117550ff62308730875f30ec1d741df90aa0ff444341db83b6220c0ef865110fd131e31e84c70c71024621980908acb04c42b24303802a0c0a39cc9290f111176093845c8dfb1bf444646ad847e09dc356460d91160f9c306472987ee1ce2375c849110e21143368728817b02f444346258b1a1092060c0c1112112562df84950c0d166641487951025111e44783f7088d090612087c889c31b8c270433f8dd61892075c2ff01d505460a888848423223c06f80fd067d083e1078210896f172c2cc4415896e10523adc76709a61d6a3eac84510351f4e43387528fa3212440b47cf85fa0bfc11947cd8b82204a3e5c845111d1f2617e82008f8f30e41d747c587fa206a2b2c5651119163e36884b507bd) (ReplayFast.packedGroup 6 0x62403985a58d3a08da29ec7e10e991326087883887f70f7c3fe8209111a1fe43b282f7110200d61cb807d10d60d7c297888f10521b3c27387870d8e1bfc34f8431102e1ca445f860f087e00d408180c507f5082e105857c86bf1b3c264433785461b1419b878d06bd14c62b1852304161692297c0f90196224a1efc209072e14f443f87750a5e0f7c440452f89ba219c35f82f70a0e10c430c846e87bf0bd443f84590eea191c367856d09a214b42978531045a0ba4447884506da043c3f686590a2a144434a83df03f61c943ff87f3113d08b622c8775111a20a43fc87770f4e1abc11684cc8a4b217c41285248a7b1ff403e853d11010bde35082f68a7b219c36784e70f0e1b1c350869f086214f417a8471106114f61cb846f06ee1c2c216862f117e22341898323063e23043c386cf018a14f444984f50b1e205a460c21709962322238c813108a11c22c7c3d109c21be42c748bf8d9e20a440988170c0a10fc11e88b5818a083a22bc89d0b8e07540c743fb808a132a004c3fb03ce00220a7c457029e15f2449c88f01de0d0a3fec881110e1734433853a8fdb191c268842e8f430d043d047dd8b82201202dc10f00b51f6e3c384e70ad11c8e2c6836c893f21fc24f87408c47139c31146fb8b1a159235fc38306ed188e2db86570c45083e08d820e839f0e0c1b941cb839e072c11b42f985f219bc4554387870e046404845f59946143216ac18100d1009623983c7008a221c121888d07be119c25781b104720b540dd81bd000a1afc11b8025056e1132239c88d0ac61f6c2c043ed8ac613320d5c851111a11cc25c865707da137c25c817510a2223434981aa8773115c2fa86ae80bb01cc02e41ab8c3a0ee411240398d3e0bbc44687f905f6223c17a824308ce12d403480330c7a12ec2ae811b008a00e42c080310c3a0c0435781ab0af9037606e82348d7b12d4389467381ee128222fc04708bd193e0bf81810ae102a60ed86470151097e111825e8c57221c1fb80ef0359178e1e385630a45172644383f70e45145e32085170c5d06160be817b030a192a2d8cadf0c9e226217cc4b705f21e622b5c2230e2501f603e888089371ff41bb43d5819603d412d40d78376035a0f7c56b03dd0e1e1c3825884db16342374217872e1c2c107846e8207221c07781b50206100a03ec07d0f21040e02184a080fb0e5c121840d0206085c10482fb05de223c446807d07aa220210bc21707fa11ba10bc10310fe13744338647081a090c1cb846f06ee043c2c68619085e203c40585cd110e22041c1887f09ba191c104862b0b92085c37d888d04da149a1eac87f09ba191c31585c90c3909b635e8446842f195c443817b10fe191c2e48383081a1a0c189866d088e1dd422c86cf0ada126c0fd85150f91083e08c823281af035c24641038486103436788670206221c2e6820f05de040c44385cd10ce1034121839708de163429d8880841f2234339888f0c4a14ec44041038d9e09b4446810305f6223c10483888207090c206839702060ff4237410384da22343fc8243081a1b3c104839708de0ddc087838902f6223c22387ed0d5203e408180c507aa085c10743898ff220a43b288670e7e17542e980330d62178c22888b084db1034121839705de09b41fe846e84db0f64177817b081a1a0c1e683f511020e5c121837706460dec237858d0232219c44984e70f0e041c16d86c70fba1a7c350865308620314216849d04c6123436e81bb04d90e1e06282330236024210bc387042e0e22142c003094206c20a7c5b1029e068c0d5835f0509224e23783770b1a0dfc1bd83230b8e123443cc5c10c8218d243bc8171286204a31ac62f122618d243ac6430b2b1374317436396160d8a2a7c88710a2232a296c87f08aa14b42c34485897216521f1cbd50bd10e8e42d854f07450a06177848484cb201c13287ee847f08fc140435d87c6224a0fbc1f706b9140e6458c0d0a051ea60bd87a890d3168445f833490c3308c1d7485d86821b1a419cc25075d1dbe46087ee88bb1d94433845c8ce720a43b745e38f2e19ca067c113019d0e9e5d48b9f0bc50d9e1b383a68203040444e4803829614da2e8cbd50f590e6660285ae817f28bc05f8a2c804f31e46448c9d0a1a009c0fb835d10ba0e6464b8c9906a631c42e8445d900a200c34f868908b920b65cf85e28e2f124c38b476f8f2a1dba27dcad715be166c45a428589f60a122f1c53510f62ecc2d343a395ae10f442d88730e650a061408200873b178c1d142e185c20e8a0fbc1f707390d9e0fb83668bd321d42f447f790ea2ffa3d6c87517f90b96172887886c72c941b14799957a21da356c6e10fed129e253888a8b93218443f432187060c822b2c83311210c0e09a856480230044181445d822a11722b0c2f50ac107460e8887e8adf08ac43442ed85da1ab2239c5c90f3215bc239459f905a1eb228fc59f0a3d232e2b78540919301b43a64541910e12e42a047338e66147a463c1ad00c206d2461cb0b0b4120b6461882c918b301460642d5878e187416a8238916310c4402450f81b6062a19ac50f066921b626183dd00c91a2e1ec868a8d1f11ec2cd45a3826a21b22cfc59f0382168a33ec50d07321a3a222c50d08890b56343867d082d04f616a83ae827704f4458813a90f72f4c43d48ad89a2195c45648c3917e)) (q (ReplayFast.packedGroup 6 0x9d410a8133056e0904329413381de099c43383970c960b7c099840304ea099c43386ff0b1a1274012888f05d200d415c819e85a30d2c1a78351065e171c30981d5038e1692157c37f080e07741ae427584ce219c37f888684d703643ae426789ce2202116c887111e03bc004887f072e154c11081bf05960abc35383768443223c2a98697037a128425e821d068507be3028812833f223c0778009023621fc1cb8241041e132c03680690aa6065c0cf83790d2e0b2c168813e81e703cc440414f84ea1aaa079c0f310ce174c2ea828e81e70094433839701e6053c44040f390fe191c26e862f0b16162439180f3081a09aa0a7c8670062139c0128867072e103418b814f085a0db20a7c40d004a0f64177886709ce0614367868307921bec24e8327045a00d41cb86350c9614ec08686490cb2221c35480d707ea1afc44787870b461b1c11086a100660f4439d81ef10421f24001814f00ba036c180832d05b6099c0718262862f10341fe836c81bf097406f825886030f6417780db054e0cac0dc83cc84d721fc38b8740845b220411685890b160e5c0128723081a03cc43387da845b2204433822d081a00c2116c881004a08b41778867072e1e543ce879f06ee178418b84b0847f191c2ca422f89ba1862116c88110ce08b42068030845b20a40128867072e1b3c40e822d10ce00c2116c4e7030a0f64177836d0236046420086ff0cda221a084c787021108960be847e841710c440941ab88c617aa099c61904d6192a05ec013002e02f2084c175044902f61848216804b220444687f90cfe009443f877508b21abc323846d10ce13442b68829045a1e7431e847f085e0c6440685150a22086c084403981ca08da012c039111a20a4012867f0d9e180c4408765111a20a443386cf00fa221c1af888f017a00d41cb84e700620a3c160823d0baa090440987290c96083c17a87f105be04cc201414980fe06c2099c0bd111a1e7426f8045008620a4367807d110e0d7c44787f9063619fc111821f043a132c25081ab101a17542e0843108f218f422887250e420434357822f111a1fe433f86af008e0b7c0a48651066e157c0ed83c70e02064c2918133041508be1e1846701321e3444f822f0d8a178a0d5c8170c960b7c37540ed83ae2a2201cc025081a219c36587db110100960128867110200c636587da804b223443386cb047e0bd41c4823f06120c1c32982fb111e0bd43658765111a1fe433f88810f0e06ac443817b00720ff415c8283076201140188025089a0c0436486ae807305ec36588670eca220427387870ec20bec44785a306120c1c32982f5111a1fe433f80ed00720ee21c4c829017a204c2ea828f110108fe4468867072e0e9c365888d0cfe08fc4478388874f20a405e846f11021b2c1cb8787051e08f425a85d5041e0f6c21f8816847f22343fc87650cfe0bdc4408035047e1b2c3b2886709ce1e1c3b082170d3e08f411a80bc8637192418d426b85be0b5a04fc8a9074e09ac04f87e910b512c62238886844308f425a8221042d123e1248765091d11c617388ab153e2a9a21dc1db0a790d361a78311062a0d32116c88d0cfe08b2202c38306ed0fce111884a879b0f3435340ed911a20a4446861d0afe03b421d410990fe191c2584035806a092412188670dae1d940848880879f170443383f286d7083c2b2422d90fe08b422c850480bb128402e8236863f0c8c18f848c842b05dc42641cf8466132c42640cb8c8e0daa05ec88d0ff215743cf8418806b00d4440407d8b9a1f4201ac07d006a17544948589051d01f603e86cf10ce0854433807d006a16242c5858d123e08241cb874f039e032c4468313017a0e5c36783cf108a21dc27a87a307a2137c25a865d0df211aa1e7c6cf111e03bc449877f0446077c23c88170df2139c32e828e842b0bd423884f48343223c077877e817b1b3c44388490cae1c1437f8817017a137c10a821308f20f3c37981a081971b3c1cb882906be205c409888f109210fc0ef879d0c0a221c06280cb09be08f40a9810302ee0f7a1fdc87f09a2191c3ba88350ada1be428a85110e310f7e1078233008a100a1b5c4d90c5d05ae0b5823685f303e417c41e585be1fb20dbc1e5036d0c6e3b98524827f223c09f8339065d00d6440807d006a0bd41ef886b0636211427a85d50ba60a3a18dc39700fa0f7c01a836b05ea223c174888110d62234447840508321574367882910261754147c4e70f0e0a3a17cc0cb074900d601a83df05f2220218cc53111190be643f87750c8e1164236886b0ada134414686510a2a0a3e01986c6806b22041fd83df10d62e7c3fe807d0d9e15346028ccd072e1f6c58b84e70f0e0ac4162810d0dfe1b1c02d8aed0d421a7c5448035176610c428b82e718e618d42cb8ad705ca076c32386490cb22a7c0e085d915c62a9c2ef8af90cca0be41708b0f10ae22bc44c8461174e2efc36a8bbb0bca17a42f5828f108a21dc2c78830851f1d943678209072e223c29780ef0632223c1a983970a5e3214651854d180a0fac41085f711521fdc6088c27071a17e428d81f70b72143464d8c8b0f160ebc6118c0d17f22fbc102828f0d2e12840c48553064605e434e43198de21ca434b813f09420c6c18c81888d3b083c1b9469582ce2272307c7c31136308a1a6c34d06960d4419785c70c26) (q (ReplayFast.packedGroup 6 0x1340be822b0c960b7c015807b05861d2c16282bd056609241c5888b01460e5c44440a384da18bc11f82750c8221fc04e88b71102221c0c284cb08de22240458293052e10ec1028203018a22340cf8259028e018c44787950265018e44380c700c6028c1a440c78cda1ca44a08810809b1d44115804d0dfe2202026c891009a00ac3a882c5049208ac44480c7072e10b423740c7910e00ac448838b111608ac3a8804d00f60b0c3a582c5057a0acc1248889072e09b4317823f03b621fc04d821701160a4c1a380c5033d022e1f583dd10ee205c447866d043e1fc2026c1c50ba600ca015c04d0bba00aa026c02b05ea1d443a58891009a00ac320822b11221d44317858d05ea1cf43a582c50492124424c847f0002083444483970df60dc444683830ace1f342c08625017a223c32984730fb218740458880809b21fc04e809b05e212ec3e6888c80571a8434f889105ea1d443a5802b07d6082c1ee888b00622222015c04d112201ec3a8874505861d2c15e82b3049203ac48f863d047a070c0e2856f11120e5c018888b052e0a4c063823300560e1c1a882ab0e3503ae3a882c300f6013444882b3111200c414980c70ca621fc11f843081230274329824f05e2031c447888d0b320a4a045c4cd08a61102026c2c3058a0af4159822b0e961d444448087011a022c12982f500f609244488565017a03ac026888d111e04fc4438091038a00ca048c88b010e023404582f51026204432585610a7e19b414984f301ee221444482df056e0242052c157005a0292130c88904c222cc131428984120a2428784a487170e2c444439f9112043c124839708dd0e3e31e851687170b14124839708de043c018888287130f740bd8347911601e41498297014203dc02e4343911e0d1c466834285930bbc193415f910607ec31a84510861021616682c902bd018e0428063035d0dfe16f86d911010a7e18c83f70f510a7660d87bb053d02ee441855b0281020e203829c80df222c167806f06fe02ec14b80830e190dfe44582cf00de0a4a03bc07703190df6330823886f723fc35a410782c2041a1bcc2390966225a1bac88b07ba09e4149419182f6171c0c84039806e055c0218038805b055c01682d686e7195c440419f9112010c053819e86bf2104443435d90ce1b8403e89410e090d46111825882d714141e2858700f605ac149434d8cea1da218cc31911010d2e4448391043e096219bc25711310cd603d80790e810c6e0ed830b03150c66435840d0dc21f6a18bc0a700861132049c01900c6024a18ac75304920b4c44443019056181440e42d3872e016a168c82b05971b8439f42b785be010c44082370cae128a081c885021e0e5c0814267872e099a15ac1d709420174069848c850f320c63c8c890e3e3274222427f95be173c57d868c84eb076c0be862e84cf00c402d88828277220c1c080d902ba043c09d42578cca172c55388ab15c20e7c2cf80c8849f0bfc17e86528483326c0e3c50d038d08b64428157067a0572112c891021e0e3c1be83708293221c26584a102910306060888e844310f4434421395da1cca09dc13b110501b6036826a839f0bc40e741ef91220ba41c98374838f170c2eb85b910d60d9a0dbc4ab0911067e444825b11ca09820b5c2d30da50516006827f00e215520a1cab115662214351816a827f173439b4133908a20c2083c173099d040e0b08043006d03ce56b888715da07041c540c98cca172c55388ab0a6e11ec27d8ad7087a0cd443985a0816705f432540318062219c05986cb0f8102ce273888080632204018886701661b3c3208495051a0a3a05ac63d10f102ce2738880806300c44404099905207ba018c04d10ce00c2026c007110100d6019883a800f001c4228867006a174c2ea828e806b03cc1338867000e13d43d286cf10ee0a3c32e84b50df211aa012c0d700b9001e13a8267000e00942ea88670ba60a3a012c87f0c8e03cc012888f05d21b3c10a8867072e18643038153006a05e4112800107bd00d62018043006a21fc323883500f61b3c30386eb0aa6204440b86f907f611e410984c6806b223c0de84a1097a08744494007800e17542e98867051d001e133886704ea1bfc012888f05d203bc10a8035072e192c16f80070cda10fc19e821f0ca60f7c0bc81ad020601642c68619093a067a003c86704ce09d432582df004a1bfc44782e9006a0e5c0998867004a223c174827501d2099c37f83970c960b7c15780ef0012085401a837b016609d413388670dfe0e5c012888f05d203a432582df000e0abc00480350b1a186431a849d013209040648893069e0d441a68315020e0b2c21d80b500e60b0c2248237009a010c20740b38806159402180450166194c1ef84cb047a01b41bc83f108ae0b2c14785890ae6127411041338e9e0dcc1bb849d0c320264059c88f0582090204cc11b111e0ba407782150ca60f7c265819f00da01640db822c800f0094157826710ce09d437f888f05d203bc004839706820b6c003817d027e077c1f882d11126088c127821d0132119c0db889d0d4e0a1c0b884a10786050c1b9400785b60094157827501e6223c17486cf0012099c4338035072e192c09982df0086011412b8893087e0d2c19784bd1022171c0ea81c701660d3426580070482051415a83c0826700d4447802505d2) (ReplayFast.packedGroup 6 0x38e075819480c32214447844707f2038c030434f911e08741a78342888b17945d98bbe8883199429b42d781de0b5a215c54f0f351006446867b0fb20e221fdcaa711550e261c4888c87bf1e54099407b80f612b21edc7e711190f5e34286710b210f3657c8b0e820b16cc08243c995ae070428943c78c9a217c3404141899a05021e2c3eb08ca0a4a0b0c8670ea9056e021816102b5018644380ef005a1724315806101490506321814085af0b5c44242598cf609621b4c369110504264408657097204221ddc89107220eea1e1c891048611da1ddc24308dd07e64438657097207e216bc39b05ad0ee637186bc87631dac43386e10a8d0bfe11a803305fd0e9e60c82a118350e664448bb3100e179a1c5c5d302650e26293891b0b010e1e3ac893b0ead0d2617a813310ce1b841a441d18a3a22020a0c49903a1030e441863d0ff2159c0a0409782da2272047c097011e040204ac0c3012a04021bdc8870b9a15021b9c3d1056d0da622c857686a3018c335846e804f17fc013434d8266223a1a4c617111d090664585fb04810cee48f857a866f0bd43ca84808637320c19d8c84835f09e43054159821600cc14e4157912215c42374101910a055c45981588103014407e85010201017e02f8081035d04162d5875b02850406082810081cf15d40018194814b02940738236861718143e642ff8f36080a179c3d102650266367809885b3181441581c485a70fac1eb807c83df0e040f742c78dae0262161c8910486138a0d6c8a503590a7e0be829e856f21143ea892510210ace1cc8c24853f0ef4408429d8b1618ea145c8830c7a15da123c891048e1c2a144c5c10c86054a143c031110509d60ed842e818f0fdc0634267910a0e4c36d425986f61ae2129c03f046501de1f3807683bf077c429888e844307043088886841b0bbc17d888d111e094c106824311110836367820d0d3e0884177888d10520bec356888e84431b3c44482430d420836177888d0cfe0bec44782f5041a219c3b488b0841b0eec18483070ca60c6410682d910ce13b42a58760841b08342738880841b0834163886710b90526145828880df01bc43f40398072221200ac0150291032611080c884af0f7c44242538dae1172122c2fb053d08fe1b4825684330da419b421784ce224204fc09f1111085610b8890841b219c37740938042024a105c2d3112105160c0814484071e5c1a642018c820c6a0fec3930991016e02d8890817b02f444841ed8486123a013c027050d074e215888a838b206449e8812838709241a841b785e608520cfc2450af106763688494832b0a7460c4185803a00640a1415d8046007c0a141478b82190c31a413f910e132c1af40918dda198a046c0ab02b9022e3a38152805f098c0178258810f122c0db4063912211bc468837680af22343ca882b0c51001e1d78c23184a15345f885ae800322443a8874b058a09241158185110e001c00080570c5e08fc442864110fe027404d80871112005c0c2822b00021d4402b862f047e21fc04d88850c960b7c003889105861d2c16282bd056600c4445807900c6158404840638c8221fc4488031111601e41cb8887049211bc0458297052610ec07b80c5040a09644468043028e018c44787950265021e329820f039e223404483eb08ca2244124843b010e085c4444089912221dc409888f05ea07f202bc5d50ba600ca015c7950fa900064428891058a092404682f5123e001c0c28887112200ac3a8873d0e9608ac00085890baa00ca000c64b0ade204433680010912119c044805705fa1f2a02bc6530f7a14444404001800e0614443874b05ea1d44408866d123e15bc448863d0002222409f8885110e0bfc077805707bd04fe099888e811b09b41cb888881130234044400780561d0412482c5000e2214448809d013612ec13683971111001e448802b0e7a08ac09f81c3013a026c25d819f030a221c09f800311221d4416182b3049208ac0e2819f030a221c09f800311220b0c1598249032a076c323887f110201344428007111106560c28887027e2244015873d058a09241158195013a026c442836f073e0e0c0ce80db0c3e00043c241c58c5e08fc44281db10fe013444080071111070e43f86470329067e3a8822b0c8218bc2de85bf006504fe0c28887112200ac3a2873d0e9604fc0e2822b03860b0c162817b0d060f240cf86931101071639e802b112204fc0c288870e8a1d2c446822b038604d4162819f078e12a4440869307921ea20e1c3070612194c440887f0a561ef20cfc88b058a08ac3d4829f0792223c0e1888b07ba0b0c159807911020a5c257819e83871ef40f681d2833f1cd4235413f911222441628249110a02f409f8751033e0bd418382ef05f6194c446888f10fe187411f880b0eed067e4488885072e1d441628249045611bc0cf85c10859067e44888850062222c1cb82c5049202f40c288870ea20b0c15e82b30456067c2ea85d30065067e317823f03b6067c43f83890ca6010c0628258827f00ac3a0820911221d443a282c30e960b1415982490456027404d84bb110a00c410b836f033e08041c1862f111e203c405860d027d067e445830b06e906163a8822b0b9a0dcc325413f911a1bf430e88450ac61ddc10c823881d709a42ba40a390461ada026c389111500ae44288910ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c2ad84430a8622bc222846302062a7c5038a1b021e0594602888f01de0e4c6428ccd0fe2068419e80bf0432148c5d38c110be2023401b804704a22ecc0e88bc717761804454835b17f2090443e851f06ba2bb2046c1290119017e1aa82cf01120b4420685c1082220ac0e282f50f2a222404a8881111e0e4c087855f01de040409481250ab608b403a80ab016222b402f409586aa0b4420685c1082220ac0e2879505ea0224444888f01de0e4c3ce879f1106220426f80b50dfe21e4216849d0dd2100c01688170ace01140ef81a105fa025411b84cb118d0b461688525111e0bec2e083488a4b14941aa85411111156e3708867018d14d643186590c6514961688355111e0e4c44188810a4a090c444452584da154a1a1c1df0ad60d0a044c355110e0224206835c86ab22043c840bf817e0d5405b435f89ce195c32542d98b820b6203fc07f06bd0d5e09680e2838f0c646668ca3038d0c263098266817f02dc1ab80be801f0c2400744eb8a4a216a221c14b11422a7c401438988860e221e1c40d0ac905062d585b30a6904d643f84d1026a050218ec7e305110c3e187831c84a719dc1294139825a21f2098c02300421182096c12d02621fba09bc13702721fba1cac01900361182044c6e107860224448882b0b82219c2168813072a1e7c2754089878602242ad4567911e205c30b81df0679022644888670dc202241218888811320ac2e080888ab70f0c41585c110ce1b84044824902c22202223c89107260ba4223455588de213c1b682f5080114d63fd8142830f2e7c4168535096905be0c3816f0d5d154e43388788797127444143c38786223c16843c387861e4444043c391220f0c1e58883006222221e5c2c311110f0e445827911220f2c1e1888887970f2c44343c391220f0c31188808a6f04740878536890b12145fc454b954e14020a0c13702810e465768391110d0b462e0886705a105360a685c08593090c20682c88a83090c28e453d97e217421d8c64310be209c34042f3849205120a6c867029a195c440414d911222441cb82df008e221c29e8627029a04741d882d7111e150418c888107fe0bca2a0c891023a0db4168888c8a7b190c26e862e8a472e9c29140979832306c07182a90542025a1c8c8a1072108be433822e854b0a940a1436395be0d8a291c3a10a4514de4418567024514c644882ef0415131e3fc84c6860704c409a8139060514be44384a10dd513e627c84930e1e1c22295c4a9153e2a9a25bc88715da070445c443d8d9a12da1d7c1c10b610e4657a81c105350ace56b84c8848316d41598c29075e0e34120434d911e0e4421e433385ea0ba41a6433186620cca293c0790be51476448839700c512c65d384b08a1f075c06c83810077043c01d44d389a61e3a0c1c86709050336287888a801f003c0c180cc8283050443f432b975214d2013c6391916009a159c32b056510963da811d084913de440878709ce195c3ef411d823a2212230c80711110e8e28e8460837706ec27b406d874601b2292c1050d85148e25b851d97662eea0b0c4e702c10dde353889d080e0dda091c8830ff20da2065c123024e1754065444985ea1e5422443d787ae1e6454f84408a2f199c38a83a48a27223433d885889931a3c14d84af03821322287c2cf0c1914164408a1b0a661512280c8ab0cde052a27dc7810ec61d8221dc6c30cde1262068c88b0c1a0f9c102843b01a2194a17ec2fd043e010227ac88f07220d0a279c033028913c62a5845e89b308f431e44cf8f6e18ca1e5c3f702f60f2a264caeb0d85131e22c876b0d65120e2738482897f221c57681c106c72bd41b1414b82961e6454f8802891311ec45084891511045e2548116896f2f5c3d644b597ae1fda230cbd70bd10e861d08bc0888b118422244b188c22f02257cb0d11310b961728ae2895b0b94572400b85ca002a255c6f70b35126637b859c88f71bdc57043d78cca12da147c6650b95052e0a584b6846b0f5c11a40a5814a221211fc867051d005600c8014819308fc064444789322242089c11308f50a061408890878b007c22343b990520f120acc11102b10a7e3c383b884eb0bd414f422b845609d20fec1fd1121080e34f86df040512a60a585ca879b221c57681c107990b361668882887b223c174834e80b718f402d888287470fac1ec8468870f090c4484213887a084a0a2c76b09ba0e1a009c01302890c9e273888081af05ec06b4287864e0a1a109c3a3042501be03782cf0d2d129635a86b304121d22195c5b50fad03e607c832a893b0b7c32544998702043c2af42b397e216d41594303911a20ac3ca8057047224b4181449589a21bfa247c87f08b20782201c58d0805122e444824308710d666498c950fd60d6408288830913059444243cb87ba0c6417d83ca890b21ec5d985a6890312040bd8886890322144488867076e0ef40be8249072e0d4429d888088ff224421684f0867700c44424155911601c40aa42cd867615f20ecc27b1052222a041c3e503b20b34041447b8612161223bc1d7098111b603c84be822b220c08a810b0ff21176228828a88a711145cf846084831e2c1204449841622321e0c8490909030608782f507820e04446879501810186443888f05f60182223c019004201921f6c2f503be0ecc23440eb90fe220c1b483ed0ad9) (ReplayFast.packedGroup 6 0x106c40484788287223c64184970d49041e43f886709a62202047c8911112041c43f83d9110a22043c883191106191c17780650ff211641cb824309a200c4136888b03f60da413c81af048a1ec43d581df111e01943fc887f08b20dbc3f6832502d6133428885150d0e086c20b872f011e1aba083c889020e221c4408319110a220c110887e820f1e44440408f8efa1cb203fc395039609ba038c3c1110d000e60c8c1b074e000c154830880cb22140e7887f00ca01fc4468889088e01c203fc889110600c444840718dae1f4c124889105d2085a032c885111a073c038807f00ca21fc4468885039e01c432384591112010c1cd889105d2090c047811d11020b5c3f6888705be03bc0a88053020e103c15d86be811f21fc4468885039e01940388889008622441748647077621ac44084d10dfe0a34443811702a61754168407f888e220a038c7911101019644681cf110a0b4c223887f1102220c32380710042073c445888d11120b4c17688850736224416b82e90486221c07781b7011e01fc43f888d110a22240e7839b11160b4c176807111220ba4121888111060b5c4438065011e0f9c3a782c103860ac40ef884500ce0c4c0d04065848e0d4435f806480ff18d40f2817d00fe095a047c86b080a091c1a8806589960192038c2d3110a22340e784471512281443f888111062a7c2208647111a073c445888905a60bb45f8828f15ae09cc5cf8b1705c20b94442814104fe22bc2298463176619e456f853306a631cc448824305ae221c57681c115ea301414d8241174e2eec0a18bf9181a0744038886b1436126442d808f038e07240e14071911a0f9c44882e906620e0c1cd824706a20854265836900e2036c0dd872a85af1254435822085a71e444404141851e2a7c04b40ab95ae2a241eb8adf110602ac1b08140844322442b2811d0cae1fb20a0c29b0e0e2b5c264829b04420502155c39506ad073e4448885039e0b4c448831910ce223c1558243089221fc1798880839f21fc0e788670dca2202155c891039e222419d8882839f0b5c43f8881111a073c433888f1112221444882ab04861124179c84510620e2c2ea82d085af1e4444041cf85a6219c43f8881111e2224442888d1106224442281c389a2134c37f88870ae60e5c44583e705620cd416887870dc20b0415d8293047a0a7c41d8205039e01140e142d390fe2204268886709a62224442888d00ee174c2ea82d18f0e1b8401a414395ae22a44168131028612da03bc8910c321592032c021003e00641f3807700ca036c3d94161976612bc34c809e811f21f4047816085572244087828084b722441cb836d0aca0bca070c0e104b50a064488319050109ce172800a84ab044408584db0a9107a643f84cd047207a4262422995ae281443f887d045204dc13487310a1508a656b887d02620e5423087e9045109062e8843d02620e543f4829a82c3281443f888114360582114c7b9065107be502850510fd009e1d5802683db1b041d141c9908a32120b3c49309c101de0de807682c314cc194415d84820aaa0aac1ef0bfa125c642413f86a609ca02fc05f01c504e6445827b02a9037664481f7193a0b4204bc09707ad023e0ae846080eb08a406e405f827216ba01cc05f111a00e4365889111021e1c44481ed00ea017c446889100722224018888311021e1c36581ed0a6101d61e782f5042d00e602f888d0072224409085c0807300e4441805f111a22244408891021e0e041cb84870abe058201cc05f111a170401c8121112100e644086e110ce1f6c4488889072e220432085c110ce0c7404788450f0e139c370888b00be2234167838709de15941a184830ef2192c18c82bb0582102c1e8888705be21dc270807907a61c0c10381c9086601d415082a9046e059c01c408f80be2234447808f05d22242047c88f11120e6c44085c10dc2219c320888b00be2234448831d011e0b4c1f4888703be10fc045811703420954188874f0aa5023e44086410b82219c18e888f11120e6c02f888d0f0e139c370888b09de1e4416782ed0aca120c32582c1110e0b7c077834f022e00b4022808f06260254233813e811f223403384bd046e023c19642ab833a0b5a0e3c1c50b5e0e3441985f910ca326c0e340978cde0fea001c09700060bf20b3c1670d4d02360a5866f011901d64458075055610d21a1c89110220c741e143338bfa07bc1a98c8283c731dc0f1431d8b1a18d217ecc191836065415482a10d290b5e0fb8c9b05a314340bf42bf8752309415f4251984614a2120c6390bf5086631c8c8c83df1e2c2fd41e38f1632320e8cc131851071660885ee835b17642ef400b8016176a0cecccd0a3505fe66685b882b30ddc44840d1917a0342094c10f03dd04962a0889082430bbc199411785ae2212048c4d701210056293888a801b003400a4113835a221a080c2fd111d02ae05584aa81070e1404140bf82fe044a05ac4ed02b102ae1eb847a812b0d0c1a2405f80be2242046c11711550226090803680bf0d541688411081a170441581c50f3e220402f819d047d017e1aa82d1058a22241aa82d1081a1704208882b038a0bd404a8b9f162e222c50d84a9001602243ca88810a56140425685db05c20b3c5f8879f0f3a137c4478393021e157c2238c7102ca328c203840b00be0b7c18e849d03c6)) (q (ReplayFast.packedGroup 6 0x18cc20e8792804f222444283df0976011411d840d072e043c4278881110e214426e876b0cae12e42a781f908561e8417f844d010e047a008c003111e0014032817d07be05ec443885110fe13743b588830c8e108424780110ea20d7c440401191061fe422c876b098e089c0d3823903f22202001c003000a2244444864f0022138c1db401190fe00140be8065110a222400181811122193c0bd888709ba1dac44180a30c8e1084445848f002221ac267401191061fe4323845911220bec1c984dd0ed608541a8842504fa00442c9857703f6212410481a30aba113c35886af04721e6c3a1852080072ecc4448891110a0e4c6518b9f140a0a3c56b827305ca2a7c04b827f073a2b7c43f84dd00ca00140be835d07be055443386e1045e221c57684bf190a015c063817902ee07040778af5088a19e4421883f162e0a6c0808881143607bc0f68ba70466095c299879108762eec11d804503ce022c24e8161096a016c60280370c7e220c54581c511162fc40b185f702ca15640418003004d016e3ba86cf105219fc04c805709aa13e202bc0d310210156438835b025a1c1c2d64005800a2242016c82b0b82219c3b586e104aa0c2c21b88170e220242002c05710ce21fc3b58885000a00b402d887f0ed6015c26e802d00aa001202dc88d00ca190c2e086e1069205ac18a883702850156370873907bd00b6444888510fe015c1cb8243005a17041a4800b110100b6032887f00ae00143ca886705e62202002c88510fe137402b88670ed6223c1c980050b821b841a488890a8e2204005c86707fe0b44088812b028e0b6402d888c800b019402b835d111221fc443888f000a22042998ad715da281454f81ef110a286c21d806509ba015c433876b0dc21e1c2698129194620ec63886a10d3e10c42ad8c05014a223c442888701de0ce45cf81c1051e2a7c04b8ad715be2bb457a88c3174e2ecc5dd8009095a002c13f839d097e11141d083a31436040c0b2808300aa0b7c24e864515162c5c03f84c30792225404f8195030e2fec0164055911e221444380ef0202002408180cf021e0e4c13388c7036a044c12b822d037e015411e827b0ac2021404c808e814b222c0b382c6805b03cc2f58669181a0e34419825101b90016444806510fe220c0c8888111061fe443f8647111e221444380ef07261374433876b0dc21e1c41d86a1086208bc24e855b022e00b40da88c7008a0294002833d01d613643e7415590461fd41e340dd98ee08640ae8155092e067464280dc834321143ca88290d9e11a20c8c7f90cea141a069c941102d01fe098839504de01fc1f087891146034c3b3416b84aa0dca094c12903fa21ac2a3405780ae219a09ac8870b6e21440fc888080c3089c0304089826a0df2030c1e10cb608e202bc8890112015c0c880890b8221fc321806109ba2244140811d0c5d0186044888d00c2022402b888d0fba05ac447406180c222420c8c49f110505ae448840d0585015e044887f1122015c0b5889100ae0184044416b911a137443f86e104aa0bbc18c876b0052151c2e2847f1109018643f84dd10fe22141cb882b0632190c2e0816b051214dc165806082d716dc26e842d0dc216ec424825b04aa0c044464077910e21fc456888080af2204448888b04f2022443f840d110a13441cb8243115a051c32181350b8201dc144811d06a20c1429a888d109e018417a83ad07620c0c2008057099a1154330816b0ee208241c4415390fe1dac3218459016a0e3c0a1c87f0922109a044c08911220c6209fc13f18e105061298236823f12cc12c8378820f23140e8408f91460a5c3398292811302240a9808f0586222202fc86100be20ca044c88901120194414888f02a62244121867f10fe023c442810f072e213c22782030d59022644481a1011e22440818a9f17e228141478ad704e62e7c0a18153110a2c5c17082e51102050413f88af088a118c56f83970486043c1b8822502ca30141d981c105de31c4445808307ba21fc268853319460194447849719061dac433878704061b843b08bb30d4219e435684311046207c50d81ef0d1e0acc12081c5020e1e1c43383dd0cae12e40d7860908be0b7416d80890321041e57684b70d362fe460681d1071a17e40838bf9181a0744576886702ca328c6418b9f15ae0b7c32a8659094617dc0ca887d10c2009c0d9811e820f192c32281071516130c1e28229032a1dbc01341b3866a2a2a0d7c4b90cae219c278860901be21b20d0c881111e211444384b90cae21fc268888f0b9a104c37081088287054c0478885024a222208fc5451946223c24b8c8315ae2bb425b887d0b5e094445d8c9b0cfa050c63b8c7918e20eac140868b023e2a2a013cbf9181a074443083b50b5e094401341538f222202083c8810f0e197a051c88306762222047c08f06322242047c883011e222c444889100622212047c87f11020194448810702a60914447808f0ed60c9c3ca887f1106191c3fc84590846123c2c3852d0c3a0684239856303ea07c42c185a90cea0a2c0d980a30baa14d20d0c84508b213340d088090a25068626681ff0e4d054e44488871102195c43f85cd1122041c4418647011e019412181530c4a0baa0a9c8870cae21fc26885cd1106191c3fc8459111e1e54423847500e221fc22c876b085214b40f481ff0a26) (q (ReplayFast.packedGroup 6 0xdbc44583fd063e0b3c033401391021e4418c8885111200e4446800307b2035c0db82af02f60bbc12180dd11161ea413c807907de0fd400a80c3040e194c11b86bb0086007c16d823308ae004c0b881a503520542020c0410f22220202cc0ab00050106444800d110609144458031110900fe27b883d02e900ee0bd86e102fa219c1ef888f018e03bc0bc81771102139c3c38569001a220c24e8889111e040412b402b910e22040fc8108804b139c440400d801a221200fc09d007d003e44582cf00990036440800d110e173442488670dc2000c01c81d70f0e0dec27380f1001e22341ae807b081a02fc29d818303e6009400f888b059e09e4149802b077a0c1c050865301d613f420a803480570034443800f111a0d7420681251111007e106801e804b0f741d6888b003f0e7c363400f801a221c2e6865700e22124433800301d2003c1ae82c91111003e01c81d70702036401d812109ce219c07c81cd091a062403980b302750036007888d001a05f4090817702f2092c1058888801f00340bd88670dc205f400183df00ae223c0ef80ef1112067c08084ca801b000c01c81d71112090c0cf8881001e223c06786e110ce009400c801f004201cc36e885500ba22341f5800d000600e400c802103ae007c02e83eb111e033c0cf80ef04860af415d82b9018201ac40a8062801b0034444888f001203bc06783970006067c12181d7021e08cc3e78101043e0fc440a84f504c60cdc060812f070a0b141588068804b2204007888f111201b40018881001e223c444819f10ce1b8407783970486043c08f834d00f6010417a87cf00de093c03e80db0072000c440800f111e22240cf811f00f6087443386e101de0e5c12181d7105e064c012802b111e222410e88670dc2090c17a82fb0f9e0fb43bd8813047a0e9408982f90422174c07f805904c608fc156829880570fe401584f5018203f415d826280fb223c15d82b9055a213c08b8419102a145a037c88f111208740118263019a03d410883ed07d620a40ec829480db040c01c8003094208dc06a847700f62232006c09b00d60b0414180c100fa20540064069810202c2031c101046501064478889043a03bc1cb82430f0613d42ad80fd0ba61754131823f05720ab43334025911e222410e82430332065c02082110f9e098c15c8068801f000c444819f04860094007888d00da082a012c025000622240cf88670dc221141cb82430072075c087879500f613040c7826b03161d7c06d8063013601bc206828305aa213c0cd81970832056c44582cf068d01be04d823d0f0e06841c58469111600d40ec806e80c7000c01c8889033e01ec3af81d70f2a219c37088450f0e0e5c1218233014e090c20684bb00c5029e0d0838b01a6222c01a82cf077e0d1c1498043014e031421c400f87d604ac1f584e70f0e0e5c001819f0486043c20682c907ba222c365867f0252003c427876502360a0c1b8806305ea12ec190809b05aa1874233816f05460d92095c867022104a61cb8243021e036c42783da804b000c01c81d7111a047c06c83810076009208fc88d023e0d34444411f825201b4001811f111104a644680f907ce222c4448243042e221207cc88d0702036407c855680db000c44682f505de0bc40bc8867108a1b8415b806c823f067c442411b87d60f7431b81eb03a5045e29f80f7077100ae40d802b087e087444741118dc200aa075c2970d2e1efc38640dd85de090c14340d38dda175440840c9910e07045768ad709520b941e680c8807300e400140cd84c200bc3d740c982960d8a061c88b040a033201fc24d023600fa05dc86706bd005644582cf0029028e03c81dd07ca063a046c17101450216041808d010902ae01c8884814b0d9c43581f6811f2e7c04740a382d208da045c86f026204dc04584ea813f21bc045885a812f020c04280970d2102664328082812f04fc639408b82620e543f4405b8cd2041c2a6808a800f016c0838c0d000d024603281ab0a46306460d87bb054a0e42047c32b090902361a98c830d21022e5f8886e811303241098ba905c5021e44284a90a95021664e85f48107326c2fa407f9946067203bc3e30389019623181c480c30f8c2f5405f87c617b202dc8a917f500460ed862e8017002c008401788762212007c017001d0036010800c8017002c244402d903e20fc40d4029980a0afa013c6e70f3a11a2005c08d1109000e0018888800b301402f40039122000c002817d10fe002c013888308b200a4206886b081221d4248858909e500a60058027005221fc26e82ef000a22141cb864f10fe220c22c876b0006190c0a187230d7e07ec05d803300c100a6013888d10fe220c22c80030c861dac0c881430185009e005800502f6009c43580770005009e00580270c9e0012013c00b110a043c271888f00060e5c2aa800510fe13743b58881011205ec09a400b800600140be887f00161dac01386e109ba219c3218349110a00a43198315029a054c441402790fe000c005802d1119002e1218003000a05f443f8349110a0e5c005888080230acc0b280aa80070044444800500ca05f4001888f07be1202008c01110fe05144334011800a2244032817d0006223c1ef88890c9e22140bd818110fe1034008851d004e1d443a58745110205ec44384dd02fa195c25c854f006a) (ReplayFast.packedGroup 6 0x34441803111160b3c01c805900f6001c15e803d05b60b743fc8099110e2204021801d0032219c370803b003e162c01b808d02e6012c31082cd016206440ee84310c2a200200fc7870dc200a431080368037004c44880491112090c04c888700860e5c12e8053006d004e37080031122046408e804911120034441803111160b3c1218099110e2204012804300b201ec4338787009e000c4448099110e0124440878700b2224401d800d110600c4445801f02320efc08e82cf0ff2090c0128007008601ec00d801910ce1e5404980970406004c01685d508620fac411803308a201fc3b084a50462053c02e844d0cb20af40208630809f223c0778029009e0af41a58652809f224434b862103b6023c0a840298ae600a2024c7911101001e4488881000e00343c840079102013c02884e91112010c44883970132221c4338883000e281c02482430ae6097401b8341023a1b8401440498f222202014c0cb0069001e00188891122220c018888b1102001c1678790800f000c4448891110600c45f88395173e2ecc04c8a1b00722a2406486790ba2052c00d801d016e0d84033869910de041c00c8aed15ae221c0e081ad09520b941e6839d07320194440804f00920144021839700b201ec0c288670f22090c2458b1704ba088c25b8c05057a0cfc43e8c0d0152001c1da8a9f006e00a408e807d06fe0c6c0a840598006224401c801d0032223409d888900622fc45d9807115120e5404c8b9f00de30bc3c88a1d0192301433c85d100b21e4450e814b0072026456b8b1700d9016634c805b0f8e000c639806f185e0e545cf8bb3013200e4448807115121e4450e80c90cf2006c5768ad7110e07040d682e705ca0f341ce801907322224602806108b6052c02c888f003a223409d803117e2320c03b88650bfa00440418c93192a1f9403480670d3101be0018059111e004c37088910072007400c888d027622240188bf111162ecc04c8aed15ae221c0e081ad173e01c454482e705ca0f341ce81b718e6006c05b8395030a219c00f8881077e2c5c2388787018622bc03682330102148c34c8c05047a016c437803514360e346068a07153e03cc014883300ed0166001809915da00e456b8887038206b45cf889100e22a2417382e5079a0e7444681b7003a006409d8c7300b20e541c982e901de220450d80c9029611144448bb30062010c33c888b17e2174403c80650dc21e443c382af003e0efc004824305da2c5c602823309961c0c329806d0a121a64233805b10de0e34606806f0f0e1b84422846b0e260a84154825f04e20562037c09500de0cbc1d388608133220404c85cd017502664488883001a1e444404059800607540b680b900b100be0018039056a0f2c017408f85be10ba045cad70116023a000c0010255025e0008110805b000401640278002009a02bc00100ad024e00083de802700040094085800204ca03ac63d00e9020622284b100e5019e56b888715da0704033407f91060b342c980db0401016e02d82ab0cd101f645d85fd012e004200bca9f14361512005cad7002e002c34c809f011d00f601e8459015d01de639888d03c60ccc042801080e7301403040718006143c446404d9906223c4468c71092e0132030c06100ee153429e406f98e622344478c8506a60132032cbf1180a0192036c88715da0eba033c41f00cd01a613280e70c1d00fe0d8846704d2039401f823880cf2c5c14d406387aa0a4407d80e080bb13ec086889e80b306e4453404d8bf20264008c011000201fa020c1db09fe02b2017c8490a5d00ae23281168017002c442401587ee1f12009c7a507150046052817f00030004448400f953e200a000c001110e173442486e11102139c015400180ce003444188670006004c020888f0dc200043b682cf0aa2129c44586f504061fe440282f708610006000888900ce003444180311109000600780671112090c3708041111e21140bd800d1106219c00180130f2a0c9c18c888b04f20f7403c8015052e220410480f70dfe1e1c000811d0c7a221434483970aca1fe41a884730766018a000c0670006222c440878710ce00344418041111e0c9c02c807907ba09e414b8015001e1b84422801300da019c001888b04f2005410486e1001a220c020888f00261e540008769110a019c001809b013a12ec444888b00f20f7413c8297048600344418041111e004c3ca832706320e5c24d806900ce003444188890486000c04d809d0976004c18c839709360af402c888b00f20f7413c8297002a03dc0bd8867064e0b7c0088889072e00bc45a8432802301342508011054e0172036c06d03b610bc146820300660bfc22587f9053a057c23e85190e3101b6445807907ba05ec44180a1031603ac06d8647024501a602c888b04f2005403c817b10ce18b4217822b101603440a4400f80ce2224121805902f6003444188670006004c020888f064e08f408581270baa22c4356864b11160fac23282df04f20dd414b811711021bfc442800f072e019c121817b00060c6408e8351017a0ecc18384a30126194c0a0400f8022032c034800f057a0c5a034c88b00f2004406580a101d5019e3c8888080c71c4c38e8467050a11f202ec8830baa10c430d845c8027221400988810006223418c817b037a1e44444803907b20bbc12180dd0aca)))) (q (q (ReplayFast.packedGroup 4 0x3014107836d08de018c036866918e2011434c838d0f9e21bc09e804c800b12840c780a303b607541468a9f003a175401982ff006a08d44478c85140e14e40828009002e30141eb8a1b0016022425b80130122016c6068895000a16bc1da801f00f900060008c85180a003c4438039180a321458b8ad705ce0b941e688af176619e457681c1035a0b842228023004204c41a6819506b617440398a1b18e219a40a5838d00da17e434c801110de0092007c4a1002a0f9c638800f0002223c04c8887112200ec4408791001a220c3c384e70dc2001c4338c191836065407187350e5e00fc0ef80c7004e17542e9803300e9003e50d8b9f01322bb401c8ad7110e07040d6889111021e4458b82e1001a2a2417382e5079a22bc22281ab1106001c0a5801900da19a4014838d181a003a00ac003111e03bc44187f90072128400e818d054e006c2ea85d30c0a139400a830e801f2a24430807d10ca09442fe85af0022020c1ac8055001e1b0a014c699162e022c54f8802804b140c041401f84a20d5c15f401d805e015a00dc003031e0a9c0ed8114803300e404c8ad709520b941e688af173e148c0368a9f010d004e0018ad709520b941e688af110e148c2e8806d04de052c076846c800f000c4488049004a222412183970026006c15d846f05ea) (ReplayFast.packedGroup 3 0x1e44006888300622fc444583970132221c01d807b1512139c3708007173e219c5d9800100062e7c04c8887112222043c88b1700722b5c0068a8905ce0b941e688af176619e4441803117e2222c01d807b15da07040d682e1088a1e1c27386e1000e219c1f58941000a000c1f588810f22224400688830062222c1678243072e0264443803b007201ec00380b5008e006c250802b0572037a002c00500060fac5cf8099110e22444408791162e00e456b800d15120b9c17283cd115e2ecc33c88830062222c1678bf104860e5c03d8aed038206b41708445000e008c098802b032a174450d827705820ae413d805f0296)) (q (ReplayFast.packedGroup 2 0x2410283e700f2090c1cb8099110e06dc370800710ce002c0be817904ea132c042820f02ae08ec02283d105760fcc14f4005800a223a005c003007212840db86530376063411b8323061a157c1b7820f058201aa004c00311160b3c306813904ee0b041b5400582fa05e424e82568003222400188911102) (q (ReplayFast.packedGroup 1 0x22042738791001a220c000888d036e22241cb80310486222c03c83e700120814103800b000a000c422889111021e440068883111200c44458001111a) (ReplayFast.packedGroup 0 0x442800310ce224404c8887000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008806000080040000000000000000000004010000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008806000080040000000000000000000004010000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008806000080040000000000000000000004010000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 76, 86, 174, 187, 205, 206, 215, 219, 234, 243] 0x8040008806000080040000000000000000000004010000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
