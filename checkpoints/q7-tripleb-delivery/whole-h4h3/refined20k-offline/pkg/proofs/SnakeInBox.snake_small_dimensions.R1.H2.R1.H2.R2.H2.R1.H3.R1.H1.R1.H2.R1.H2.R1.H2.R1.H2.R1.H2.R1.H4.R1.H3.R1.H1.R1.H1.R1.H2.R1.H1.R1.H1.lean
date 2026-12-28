import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b846))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba56d236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023fc778df)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10d613424)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x101dfc260)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1288a0)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba354668c5)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x117e2826c)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de39c53867)) (.fork (leaf 0xee1cc31853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfb5ef25c)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1922a444809) (leaf 0x146685508))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3544e895)) (.fork (leaf 0x15229c52889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13583a)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd259d338)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x152874))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1328b4)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13a2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeb5cf252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3a473867)) (.fork (leaf 0x108a0f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbf57723a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf75e725a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1121ef)) (.fork (leaf 0x14624c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdcdb2362)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d452825) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xea19422825) (leaf 0x110619268)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee1cc33857) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xce595242)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe7dc8250)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728e3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11be3026e)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc6d8623e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfedf625e)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e22442)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e821) (leaf 0x154878))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10ae0e264)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb6565234)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13a844)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbd5732e4)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf55e3258)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x10e615428)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc33837) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x121812)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19222424809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x102dfe3fa)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11318f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe6dc6250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1378be)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc4d82302)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x72064)) (.fork (leaf 0x17e2844f897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfc5f13e0)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee35c5b897)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2043e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd45a1246)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e899) (leaf 0x153876))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xed5d3254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb4561234)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x121e3c272)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xee1d439853) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc157b2f4)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x4f01e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb25a)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023c4778b1)) (.fork (leaf 0x15224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11161b268)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x122894)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x106605262)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc738e3)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11de34270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xffdf83ee)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1368bc)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10c611266)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf15db256)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb8569236)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x125643484)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbc5712e0)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x102a03) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10de14426)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1322240c809)) (.fork (leaf 0x1be27c4781f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1025fd3f8)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe65c5250)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x118e2a26c)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc3d802fe)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6604c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfbdf025c)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19623445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2dc4f897)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11361f26a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x123816)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f891) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12a8a4)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1398c2)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c63867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc05792f0)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf85e925a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1161ef)) (.fork (leaf 0x18628c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12681c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x110e1a268)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac658ab)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcf597242)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x151872))) (.fork (.fork (leaf 0xd619431823) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x129822)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3cc728e3)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x138840)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc758730c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f81f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xff5f725e)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf24e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac568ab)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x115623444)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1722dc1c837)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10c163) (leaf 0x133836)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf05d9256)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11b806)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11d80a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023c460881)) (.fork (leaf 0x1722644a889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12d82a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdc5b1360)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1348b8)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe75c7250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11ae2e26e)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61cc29833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f88e)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x79072)) (.fork (leaf 0x14227c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12f8ae)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394568a5)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114621440)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd55a3246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822844e891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d53a8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb5563234)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x122e3e272)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x11e88c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x5702e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12e8ac)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da3345688d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x111e1c268)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd159b244)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x107607262)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea5cd252)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11ee36270)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d439865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x130830)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c1380)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762726c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10ce12422)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf25dd256)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x126645274)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbbd702de)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3946686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12589a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10de14266)) (leaf 0x1be3746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39857) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcad8e240)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1025fd260)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe5dc4250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11862926c)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61dc39863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x5d03a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfb5ef3dc)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1358ba)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd2d9e33a)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f891) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x108e0a264)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a824)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb2d5e2ba)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x139842)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021c434831) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbfd782ee)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf7de825a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x2023c440871)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x110619430)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac718cb)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xced96242)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3945a875)) (.fork (leaf 0x14224446889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe7dc838e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac728e3)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x107169) (leaf 0x11c63126e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfedf63ea)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe2dbe37a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2ec568ab)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e821) (leaf 0x1548f8))) (.fork (.fork (leaf 0x103163) (leaf 0x10ae0e41a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b8a6)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3a473867)) (.fork (leaf 0x1de1bc3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbdd742e6)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023f460881)) (.fork (leaf 0x1422644a889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf5de4258)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdc5b124a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x134838)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121892)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150870))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1035ff3fc)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11518f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe6dc638a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11a62d26e)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61cc31833) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11f80e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x73066)) (.fork (leaf 0x1be2844f897) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfcdf225c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12781e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17a2d4568a5)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11462126a)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141852))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x109e0c416)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeddd4254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb4d62234)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12263d272)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5602c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12e82c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023c4748d1)) (.fork (leaf 0x19224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11161b434)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d638c6586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd0d9a244)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619431823) (leaf 0x106e06262)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a22c448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe9dcc252)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11e635270)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1005f93f0)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x116e2626c)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd85a9248)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xda19426845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10ce12266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf1ddc256)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb8d6a236)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125e44274)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a4738c7)) (.fork (leaf 0xde19c2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbcd722e2)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b817) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x104a07) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10e615266)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21dc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x102dfe260)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10d18f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe65c5388)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c668cb)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13783e)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfbdf03de)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x19623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be35c4f897)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123896)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c48821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10960b414)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd2254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11a804)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12163b272)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xee1d439863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4e01c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf8dea25a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x13224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12689c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x122814)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224446889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1298a2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac738e3)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1388c0)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x133e604be))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xff5f73ec)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2744888d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13683c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124898)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x10e1a1) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1338b6)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf0dda256)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb7d68236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x125643274)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11d88a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5)) (.fork (leaf 0x1b22644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12d8aa)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18622c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b452825) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcdd94242)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe75c738c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11b62f26e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc658523e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f88f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfe5f525e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe25bd24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e2226a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10a60d418)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb5d64234)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12363f272)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c63867)) (.fork (leaf 0xf61dc39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc2d7e23c)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x5a034)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfadee25c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1111a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x111e1c436)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f899) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x132834)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeadce252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11f637270)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1d439865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1308b0)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128820)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762744c)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613266)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb9d6c236)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x126e46274)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 29 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7be15385810b6e15e20f4c1ef12e607a227ec17b123913e6344868f12711376458892c89b70d2421d44d98a42245a26bc453085d13563d987b7127113463b484d0857f1e843cc8938857b0af415f825289a708843a884d18eda0a02267c525122d12ae490845300d606ba1b7c35d12560d441b7892911a212aa266c0ed01de099a262c92108aa01bc0d744c391aa230c21b44b988aa10ba255c6cd106a1fe2253c7130e2e0982252c42f09470ae415b825284431d341108750867b0cc419e84a18e221e4224fc29b0542099a24ecd931b450e861d08bee89370e845f6449987422faa24bc3a117d112561d08be686370c6c585449386362c22248c31b160d123e18d8b04891b0c6c581434186822bf2245c34115f5121e1a08af8890b0d0457b447986822bd21a1c34315c111a61a18ade88cf0d0c56e446586862b6a231c34315b111860058ad086f30de453f444786f229f2216c37914f510861bc8a78867f0cfc52f437186e2293a20ec37114990dce1b98a4086730dcc51f432194620c8419c8a22882f0c8450f4413922a1b6a200c91509890ffe48a84c2845b08b4369892887ef246403883f5866a037a159c2b304a50f9e11e828c8793158c2b28938878f0a1c274871f09bd0eb66008c03047f08fc49343a197c600045f2439d95c6163c572439b82ee24721c1c91d007e249a1bfc7e90fd609821bec91b0bc6178437e8275097a00c448b4375923617844cd85de80eb01d4490434395aa0a9c56b434195e22bcc099c91d0266248219dcb0d161e0ca60ae891c86372bfc1558b00862b2b0455f8a9512c62a5a005ca8300160ddc1bc8abb062a29bc53f8a8f00160de419f8abb062a2af45518aa5152a2a5c5458a7d06fa29b218acaad155629944ad8a6680170dfc1c1837915020ddc539837514c60dc452a834306360ca419d8341062a002c6d08d9f13c9002e00589f2862b0c5450043418682282a19dc33b14310ca61948a2886370c6c51c43438686291a1c1ca8315250dfe1bc8377067e2a9c5548a95152e2a0c5478a7f14e20df652f8a5712aa2962190c321141a0a145074321864228421bcca75055229da1bbc33f06ea298219fc37706f20cfc19c8321146628d45168a21144628745088149141d0de61b98a4286ef0dc4528437586ea0dcc1a18a4486eb0dc452943739476000c51e437194920a1c525434386360cfc51b431b86520c6c513432986760ca450b433b86820cec504434186820d0c6cf8d9d13c50d0e00589f086830c544ff433f86360ce4512431b86520c6c50a432986760ca4503433b86760cfc6ce8d9b13c10cfe00589ee86770c544fe433986360c84509431b86520c6c502432986520ce46cd8d9913bd0ce600589ec86530c544fd43218636280c19083291b2e36544ed4329801627a2190c31513ed0c6e18d83211b32365c4ee4321801627aa18dc9f9062b244c4fa400b921e279a004c0091332002a188c009132e002a176c009132a002a16cc0091326002a169c0091312002a003c00912f2002a002c0051292001a155c005128e001a154c005128a001a001c0051286001a000c0011282000a153c001127e000a143c001127a000a142c0011276000a140c915122224d2133c913121e24ca130c911122a24c2129c90f122624ba128c00b12160022127c00b12120022126c9050015092e481800a849323fc005424791ea002a122c8990015090e44b800a84831f04005422f8dce001a111c6e5000d08863718006843f1b84003421d8dbe001a10dc6b9000508663598002842f1ac400142158d5e000a109c6ab001508462d88006841f16bc00342078b5a001a0fdc5a9000d07de2d3800683bb169400341db8b46001a0eac5a1000d073e28a80068373144c00341ad8a22001a0d5c50f000d06a62868006832b1424003419389ba000a0c2c4d9000d05d626b800682e71354003416789a6001a0a9c4d1000d05462678006829f1334003414d894e000a0a5c4a5000505262518002828f001c2508004828b001c24f80048287001c24e80048283001c24d8004827f001c24c8004827b001c24b80048277000c24a80008273000c2498000826f000c2488000826b000c24780008233000c2468000822f000c2458000822b11a4004411388ce0022088c4630011043e2098008820f094c002410584a2001207fc24f000903f6126800481e7092c00240f184920012074c2470009039e122800481bb090c00240d98482001206ac2230001034e1108000819f087c00040c5843a0002061c21b0001030610b8000816b085400440b182a60012048c1510009023e0a78004811b0534002408b82960012044c1490009021e0a38004810b0514002408382860012040c141000901fe08c800080fb045c000407b821e000203cc08d000901de045800480e702240024061810a001202dc08300090166040800480af01fc002405580fa0012028c05b0001013e02b8000809b0154000404b80a20012024c04d0009011e0258004808b01240024043808e001201dc045000900a60218004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2482147c28f124d09f613e892484f309e449247418ff624a239dc7fd1251177e2ef891a8bc3178448d45db8bb6246a39cc7ff12511bfe37f892486230c4447e4297852e249a146c28d124d1cde456892c8e6b22c4496472d8012241a38cc8a9125919ce33989228e27187448f470f8fea24a2386c8b3125919be457892c8cd722ac49640e181c2246206fc0df123110c6218892c83db07b449141e983d2248a2a6c54d1231154614384de8a9f154448c45498a9224622a5c54f123112fe2a58918891319bc49144678cd6248a216c009091100c60188925097e246a1b9c467085a2b245658ac1157e0c54386842d15920c5455f8ac11596156c5568ab115362a0c1b9470d922e03d45558ab115362a0c1b9442d885a1c34387842d15060dcc54e8a850842193434a841d06721a9420b8a1b129a2872387c42d152e2a6c54183728e1b2a5454d8a8306e51c2e495845b125604c423040a3814e028c1294705922e19fc27884d88aff245c25d857e8e071e2c4e387908e030d5412940e581ca2462352c6a5145d11062208d668dfb11046b2442d885a2ada34ac69514b519363268a688dd3222443246e7924201c410481ae8dcb1c0449246e39a8222346a146e198aa0a8c62b46df99461dbc65242158f1a08543a646dd8df609b43c646db800a099a369cbc904022f1a364cb9b16fe2dda35ec77712711ae633e866c8d6f08f41d8427f82620eba13dc92504fe252c13d46b5857a10ea359c92108b601a40d746b1924206d40d783af00ae18420f8c0a9090207c20bfc17f12391abe45e88b912711ab615f87908d571dac3b3893889af135c49646a188b606ba106c5b70b7e0982100c2010d42083448e46a18d422462100c92304022482316c1a50346094a149c293124d12a62e085c304c10eae1d5892a88c3101c3164377850a12a21a1c5850c390d0603f80d304a50cfe38f871b04c10ab662a82ad18ad0c6e3c789c90f15002e35586ad06360d041b88aef0686002c541833f1516118418a8a9e8017118418a837715462ae40058ad28d5b0cec58c46ab96362caa234c33b162d0dc623486ab085a2ae41b8837715491aae567842d156a2aac5568acd1582259455f442d86e22a84541837386422a1a1b8c321067e2a32190c42d0d561ab41b883730d4a0c82356c69514b91aae3268a6a8d4b249c48e8a2d008228aa351cbd5000e2f5a34ecc0f000a304234dcc1d0df6307a34cccd3066e33522f2c91b0bca24a469b88851a71179669b83f11a7111062f28d63088235822f2c5e51259111e6c183111b090de66c580091b190dde19f8a9106f219341bb8a6e867f111c34c8695067d1a663268a6c8d2b295c48f84f314b10cee586833b1246171458741af835e2482345c91f1182193e2c6861c8c9b299403a8a6682f712bc28e4177924a1bcc3d484b10dfd020e48e8177010605ea325c2a904cd191e11b826b0449097e000825f0c8d192643b885e8c8f08a411246458c46247a1e2cd1b078a3472321c4af0951190639284e709bd18fe29484d88c7b1efc36e463b92521fec4e187fc8c37186c48f4639924206d40d7806904ce07040dd89368c6f01a4133463597162e3432d891e8c67328c3bf8ca48c6324b41148929117e1c94455462b925a22a44e588b085670abc15941b7836e2482220c4410c5624a221ac435125918be49688e30fc222a2073c2db01ce0b82316c23d074d17763eb87d904c116f62ee891a86530ca42de89228c57234c48f46299232152c0ca861f8aaa0a0230ac8bf1251148e29189168c2704bc0d7461187720eec133460f812e026c129460d86da0dac12945ff924e0cdc14b45fd8d9e1e7c38e88bf0e99044e0028115022609522fdc75113861d4a0cac9190a9606542a4456f893e09e20f3c1e703e225dc33a456d8fee24a22b5c56d0ade24e22b4c837106620c441a82810ad215ac49c45f99a3620e468e45f18ef61e04140434f90ba17c42fc834f10b917e642e87e7125517c63ed892887e30fc443d892483932e2c0e48b8c8bdb17b42f8893881bb247449385a108061594146817701ba17de04182668a431ccc29045eb8dda09822f3cd6908be35aa2f2cd61118a358a2ecc6830cd9175637787e910bd174e4b3817c8b9f1f943f1826085230a4449345cd96862d522e3c5570ab2165a2d9c1e7124516c61e589368b5f24740c0896909f916b620382928b5716d42c185788b53352c16c8d4c8a6b248c0fe85348b4f346c68e8843108a0a022d2cc791915168e66f82d319c1166e6b6859a81c7246410180e28b43249c20182908abf157c6bb459b8abe35d22ccc833106224e219bc337124d165e46f88d71271164e414892a8aff245c341851e8af7246c34185bb03ed15de46f869f120d07de48d85dd03ee176a2bac5bb10c915ce2c482808acb247420184fc8ac7346c1de8d1c8abf35c41768d728a8b186430b82608a5b1cbc296453f8a3a245a29dc5bb10c914d6491819b03c914b639682608303060448e4525835a07ec14041bf971606fc5c6450f922e1a0c28741e583ca248a290c73104c1146e493829512fe0a4228ac6f110c10a5614a89268a2710cc49645118d861bfa287c9170f521472286c25d04ae094a285c91d02620ff41cd4509854e18242c085788a0f04c41d34505925a1824281c8c3115513fe2f285eb09a1) (ReplayFast.packedGroup 6 0x13ac3d484d88f371b3c3cd487b922e13b42a984d890db245c3d184ed0aa61a0c26c47d192521ce439d86cb0b160a02111c73b044615b23e7c7cf0fa20982362c6c50d75218e33e85bb0ce9216e2778621039e1d4242bc04700920342424c45508be1c6227ac835106e0a02271c4f509c50d5e0ad891b065217621a3c357068e0d744948847918219aa41fc20103fa19c20dbc921036a25740db45d3923a174c27e483b8b7621d4434470186a61c02417c23b0e8d20b6336819b124120ae4968455085e20a60d0819f04a51f7e10081fd08cd1f0e09587448f830d9c1b282528f7f24b445f87d50cd51eb63ee87df04c11b4637c878a845b08b436889248f4f32c464b8c7b19051e6e3cf874c8e131c2415189248f2b33ec688479399f6343224cccef199612623c3cca71971121e2438c988efb31fc64c472f98fe324a369cc5b18e10eb61d68c448d4730c4622469b8d461a6a35ccb91174d1a965c88bac8d3b2d945bd45f596ca2e02246c48d16a917965908b3686770cec59845ab96422cc22d4c4950f8632a224ac4870f823252243c4870f5a3202243c4210f4e31ca210c4210da63172210c3ad0d3a311a1d6c3ad0842121c24a8bf8875b0eb461944218b5210843cd8bbe8b53167c3ca8ba88b3f167c3c98b928b3f167c3c38b7c8b3f167c3be8b668b3f12343528b56891b11e42468b4488f30cec23c8b328677118c19d8b2282c3056c49181610d72246a26fc72f09ca0a1c305850109bd132e15387df0c2e16aa264c7bf0995127644984c8892723cc2cf441191f617d21e9c41107a50c861908492882f0c8455884170bca2b1a231c32108c6127455944418b5211023e4c5a90f911f163e287c8904f346469448259a2e34a2411cd191a4d208668b8d26903f33d4683481d99ea341240accc30b21204e6508cb4901b327c65a4803994232ca3ffcc9f19651ff663c8c8c8ff7314463347f998a631a23fbc49718790e865d983a08feb2ed41d047ef97122e7a3edcb5d16e1002e0058b4c89272ac4231432189260c845444493950a2a721bccd7b06f1122e6bc837888d335ec6bf441d9af235fa1b8c3711671002e1b8800b16750dce20e8b2486e31f6c234849309160dcc1b88aec8fb7107459447d3883a2c9a1bccd7d06f1157e6b7855e8883357c22047c99aba110237ecd5b0df91f1e6ac86fc8b5334d42d447c59a6616a234acd310d291a6669786948c9b34b4326459199a2164224dcccf0935168e66685a30d3233622d1c5a319c91f0e64887c198fa1eb663787a798b21b4e621869d875a30ba24bcbff092d12465fe8490891f2fec247469b97ee121a1d6c4950d361a745fa83ad18091a7634e8c128d371a6c61043a1978a0e82242cbc3090911965e084648d472ef421044958f3612543518bbb0da62f2a351c6a317b11e6e5d28795971e1e4e5bc878796c61df65a986a596821236597847986762c7a231cac5082d0cee2f2833b091a11e45738ac308c50cee19d8b108bcb2abc24eca8515310ce650e8338888f286c19c4379893a0de42238d8886f30de46c8449d893a17942238d868bcb0de46c745a98b5235242f28d3e8b5316a46a946958d2a351c2f28d3c8d2b16a46a8464d8c9a35142f28d3a8c9b16a46a745918b221a6466e45918b4633a224dc49b0d32336a24dc5a319cd126624c869919ad12662d18ce2892f125c24c83ad1819126634e8c1a892f1a6c61444918922125c1d68c0a892f1a7460c44918d36309a247c48f09220eb460444918d3a305a247c69b1849121e243848f075a301a247c69d1829121e34d8c2287430e8424386d317a5121e3518be0890b126c24286d317a112163518bde88cb126423286d3179d11963518bdc8843125c21086d3179910863518bda883b1074248837315d6121a20ec33b1629105e20b848f090a1194574441786762c4a19cc4210c9a1a5420e8339082e1a9225ec591123d0d8e25e8031122d0d5e1b1892b06ae1f4c49446bd99921e9466344a5925a114425246b7925a1154252411b854e055c095811a8d4f328c65286330d79138e14384e309bd191e49584510d6d10264328409124d190e00086468c830a1c3204615850a190a2b5c22d045218543a7405d850e01bc02e4569906220cc2b58568844b0004114834b044918961538155025a046a2bbc28709bd002600485768c4721bc44488628b67080435342bb925a0aec25c451f8c060f1a267c9170a3e268426741eb924616cc4b681ea8a2f247c31289a30c4510de27782a90cae1df428b4433925a10dc4c38432887324b421c897308651dfe21b892c885f10bc496477b887224b21d3c3a712551886310891e8bc7178c48d46bb80021aea3bcc2d911391dde3fc89288eeb2094495476f905a24aa3afc82712550bb617688f88dd70014375475d904624aa3abc82b12551d4e28e89168e93147c48b46718ce2248a336c66d12451d1e000822485a70b4c3e447078e0e24923a2c2a702350d1616983448e870a1c02e40c98192245a065c0cb122d0336066891681a3034448b427784ee2492015c285005505f60be891c84eb09d44924255800a09521ccc39912510e7e1cf892887530ea449543b1876224aa1d7c3af1255105616c841482f305e448e40538006014a2cec133122a16722bcc2a70af106c60d88920836706cc49041b5836a))) (q (ReplayFast.packedGroup 6 0x1c9c3c641ed83da25840f2419d8336067438c497d924e0a4c4be829089831c742604749922e1ea425d874893e31c744f7c7a30f19184e490845b0c2516c668d8d1d078a16c24d0cb8b0cb22e322b7c92507d215ba2c7c58f12350ef61de83cd1256099c42189a093db0c7449b49eb924e0cdc2ff8291046200dc13349e9846209524f3c9811a012796201839a93c7212c27a892b025e0eaa4f0c4ed0501277e49583fd074d277630f854a93b70efc41c892a92bf037c4af80e0823f247c08f891b0cfa1c4a25ec929097a1c3a4eac4e70d8e098216fc2e112fa0b7a4e5c12b035d26ce09a81171366248a2d0c03f0b41271e3d2878c935b26b44944565924e247401b84030522012c2b249c1925222fc3e689ac937f19fc48f49bd8cfe13c43a949b79096000c13349b38cfa225c33649b18c0a230c45a49ad8eee26b439c47818f0213d44d5c00305de099a4d4c605123d15be492825b0add269609683a69347047c48d891f0cfa181446187129343000c14049578db21aea3eec8c111691b163ee86c4836324840da89570361267e3d4878c8d8b1bb4362499d8f161b4437b85448d171a2c48f499984120e6a287c9170976143a4cbc7cd11c622d2345c6050d1508be073826682eb1c1c0ba822f050103960ce892081972464076806701c9016e065805b01990fce1f183f2932b24b40cd84b893270cd403882da8c3f154c30f498f8f521e3a485c10704cd205648d83e91252163444285da8dc7246c2c688750bb50106020892681eb0c5423180f515551af6485874e8c9b1af440a44998dc61af424c4447888e19322d1c6bd0b451f4e1ce87d28d370edc34d448f876e123a2cfc39d0672167c5d64491876e12423fbc3b70fed0dce1ce837286e30e741b843ad86720e741db83ac892b0ce41db839d0929108619c839d076e1084638433b86720e7419d498986720e742cf8ba6891b0e7419c848c88f30e7419c847888c70e7419c8462862b0e7419c83148fb7002c3ed4487873a0edc19c84868f8b111c3e24441888e11023e4c4470f911a5622386948d33111c34c481f8dc6207a40ec6e31039126e35e849a8b231af46628590930f1b8c67849818dc633ca4bfc12f0e8925e60aa815904a525de09881b492eb1b245af8b6890d721ac43889388cb3196432a828092e70cdc3dc8927047a0b6a4b7c947068a24da4b5c74f13821d424b4c7230e4a098239bc8bf0e6d178e48d85e3135a16f2486c7a312190bc6492802d11250ba617482f1126d259649282a1005e09f2279c4f3123d0b0e16182c5035d258e560855b157d256e3e684f50e7525663d6891504c12556491815b03fa07b24a7c6cd0501253648d84af12971a342ed494986720e74596848c928f0a7414f8936928b127c119829689831e7c3c644ad898212b41bb4943923a07f4098817e928331044938c6318ca24fe3708c49185630d249ec4471a2a240c41387c90d3224ee2af87c70b3624ba49ac87911a50f0641c83c1125524ce19b828c926321cc4334915925222fc45ec6c70ad9002e1ce8b1b122a002a371cceb0fce33b21cec91b073a247a223c6e3125622f448e433992360ce41b18446925f36041bc491586e60dc2426c3fb07c11186230892a9097213442582809227056c0ae885e8b5b249c11e85ac92230cdc3dc82e28817102c1fe886681eb2b0407a8abe921f08f419582e291571f5445a44b7922e155425b88ab133e1d22455c8ab122d2436278874c921726843aa488391061bfe1f889288dcb1b9410f86fe9213247401e891d080e04c40ac839a83f71c4c0fd86209163247c34688b080c708e43a3405f80c6017a221c443120f10f421d4905874e0ebc11a809104cd1cde3e68736854b0a9413348e1924607f447049039a4634942b18d091a1d1afe35f86ba92032cf40c78b3e882f2cb42d543219906325c655431586420c5420b48ff98be23f661a8c4891f72cf42f48b3e85eb328c17a8ca4875724ac1d5897f075d23e648d85870bd2178247bccfd1a1d23d648c807101bd1fa622e84510cdd17c63f488ee839f328c2f88ca48353073c0d4875091e721e442f41ab8eaa06ac3a648f184760e9a477c6c30d750666137826904a5065e0cb819904a523b62c0826091cf00cc0bc43b797e208b45f943b5876e0ed2084c6cf1001040e5608abf02060424133440591ce2462102c205080a10b2474c18d0829239e10180de91cb326c657405f80be1d0a470c15b03c905ce2ed81730bc1236e43788771271234e106885e918b34046898d22917b35042058d42876b0ed449b48b996d22dfa459c879123522c62c38712915f13942a848ad84aa099a0bac6ff02ea1c1a455c4b70aaa148a3e8c92910e61f2c3e848a98d9e23443a648a78a0215421f9c3f307c1229648b87af097607e648b84f10d1a1d4a0f4c92303e607e40f448a38e2606a432244eb922e154c27584d88fa324a427a87d0913b24a448d858d110a1cea04ec42f08aa248204cc099013a094a44dc79d0f561662086c1b112ce06ca085c10d021624da31fc91709ce18fc2bb467188ce26cc3384899922e15a427a84b5099d21f649489390b3221f43a04095865a025418748978b7216d413044b389660dda3f6c34d0696094a3f3c7ed125a0da61b487e71255224e13c897b04f9223627488d10f35221e48b867f0aa6) (q (ReplayFast.packedGroup 6 0x94c30784a300b9021e04380b1036d2b1e494883513592b165c581c3171927de491848311051e4e22a86e688c72a0c23189f68c0f2dac5bf879281cb0394303892295871e7c55ec33f0f192a360388a8c9577289c62646f58dde1bd41304ab980de0b6a55bc92910e61ce255ac98d08692ace300860304c1118e231831512c62ab24eac68309111af635e89d50bf52ac62a280391241269649587c1047a26924e2c7c10c4915e62e085788b27164c4e28756955f11945ca8baa9553023c1334aa780fa06ba552c5a319f92a8e551871888cb1a44232469b8d221a6a242c69109091fd634887f487431a441d043ad8d220eb2210c69108412a8e4dd870c94e31ea43cb46598b16187a193c659036d079638083e907c103e619380f901d5029e48f84f114e100e649181fd03c900ae053803900552a86495823d0c8e021c1d34a9f8f521e3254ec92308fe220a54dc13107652a66027805105b50166171805905b52a4e48b87af09761d4a4a0cc4f1281140e496871d0a05101648c803f08092a4649687290e31276e3ec8a1e925f320c64e88130c9a20843e2855f125e166c3e386991a46344c4f38a35195e1e9c36f8c8e936f230448f43c193b60f0413349618f4a0c5c38e878c92ab196448f4883924625544b088e08bdf2cf42f78b3e8f272e5c5af869c8eeb0f044db420f82e6083c2f043eb87d6220c492475d92561d744e88774877b347c69085f919f21e4a156cd1b1a3a21141de42a598aa315c15682a4951f22fc4cb458f8b1e247a342c91f09d2182c38946798cf21a1449c49e1800a0a024dbc9db136d1da649081ff036602140d7475b8eb61542169c76705a5134e4f084d28bc71da42f14a8d83fe06ba4efc92b0262277a29ac92302ba14d2531c6f914c52a2e378879f0f192a2609981ee950f182c1e34951924e0a5c4a88292950b182430582609503249c203803f051927b618f89ec94ff1bc4260499b933624aa53ec407124d266e203850690f70fc449488751235148e48b8523133621ea348cbb90d222eda1b8c371165a2cd253dcc6d0e4231aa1decd1b077a347253cc68d0e25103e207892694ef247c46087128acf24a42c686cf0ac31c3c4e8856c830b061414043198ac2159c1404313861e0c6418989368dc7246c33e86e28a0f24ac22985068c0f181c48f4a758faa151445a4a7389ce15424dac867136a21724c5c92b08c2101c11e898b075129c648f88c30d1a182451b4a6f807601240bc462d8c5a285c3a249ef867e27ba536c72113dd1b0e3618a6b867e1aea534ccab195a1b7c647872e82a7246c25a81528bc71b3435e415382a6178a530c13514c1148e291891694cf1cf42b6452389da154c291494f925222fc27a895b138216244a74a6586be0d845124a638e521ee43c54a61841a18524f5c49f13d50da6495845106d21182469c87511a51fbe3f78b8316ed297e3cf871d0f2d297637c885e94b7247c46088a294b3004400b82b3046e0cac16d4981866e0b6c11b8926903f027c336481d95562a0c18a46b18d6224aa0f3c1e70cd916462c8881e891f164440e446588ca123a1b8c3711695207e4c0881e892f2604681449189220edc24b8c3e94af124461d4a27892230e224dccc1093528960558a24881f103c48e469192361a4448f4905920a24aa2b2c6070b7619f441640dd8aca037200ac015144d1b0636a86c0940f04e4503495b92b624a24acc9591251216e42d891e94ab0cac19b8a4a914f1c4427488a694a71c744d840d18f4a03424ffc0ad013627fa2f8c6ef0be1294634b8557097d22761f4889c813b181449686070139293e30184e90aa109fe495845304fd1cae39588a68d8b1cc436243bd879e0ef20f6c1ed12450abe1a582af0476097a338c6711245293630085810b6a15e2449c893124917963e985e494971e8c3c84a498df21bdc1304a4791c61c32522c8790dc90fbe1f783ed126d290e49488bf04452906461866e947f0d7c1b08252947b18143354a3b913218ea51cc92d08fe10c251bc5810e2503463cf87a301a2249239bc92d0e2a238c39b4a35997e126a282c92d0fd61412519c601143d28c60ac8a2f807a00aa515c0a91455034648b802d01a128b649686f906fe1c62515c0930942245a514c14f0a45289e3e08062944b02b41294a2389760d8c13b4a21923612bc3714a1f8b0a15e250ec92b106a1b5c3af4a1b925a120421a4a19919e0c4250bc35906b6094a4fdc9fb125128563e0892a89431e8c2504a1381420294129464d8c9a2072508c6f11249283e2fc892a8083010448e49878f461e42486ccab0b47261c65d85a28dbb096c48686dc8bdb2cf42f68b3e81ef03dc2ad891881c7246401f80e2821b04344904a0d922e13644cd8522841f083c1404a0b8e421e8c3c64a0991960c42360c7cf0d821aea503c5dd0d8e1aea3c3c7870931281637b84a88de7122410081b28bd71bcc2f54a03925a10c44c2877e93cb24740ad89e494031e8c3cb48d591aa247a4ffc99f122d04a649583bb02520eaa4fec9f504c21bdc3c540f581ea2a0c18a8aad1556258c0498a9508c503d648b8a97150603d24fdc58d10ea15b24fcc0ff04cd252e48d84bb129527de48b8a9701e9231634c8981118924363cf89248393230c48641bf839206fc49b40e9874e03a41d749f58e4e1cac13049f38dee) (ReplayFast.packedGroup 6 0x16ec48d420580f6081442f887512350efe312891c84fb2bbc21787a50e421e32102c7d50f9624b41b4891c81fb018c04d80970fce1f0413e892d01fa026c04b87c1125a1f9c03182050e66021448f42058002026c04b87c1125a09f43f38063040a1be42a281c8840b234c48d40fd8c1e0a9c10289b706c203f442f436190ea246a18fc8c1123d081649686f90a42021448f41c9925a1c743df408d88b6277a031c927012e026c49487ed03b2078c11e891d080e072448e840700c6078c0eb81d9013e025c04d89290f4a0234492831d063e08f44b0871d0df61e442ff833705360a8414f836108a2081449081310c710d860f181d9013e025c04d892900c6023449289610dee1be42a287ed123e1b443f08502839324b42528a0308a204b4572862481e72b545418b1b091902ee03c8aec811b1fb4378822680c7018c05d8097013624a43f6809f03b2078c0e480f300c624a4046809701361fb40ec84f31346189448e408d8392027c04b809b03b2075c1b089290fda249c286808c86c329fc49240f3925a129422880f3034e09dc13a89251306249a0e4c09f012e026c49487ed03b2078c0ef81c906c2247c0ef81e303b2026c49480970fda018c0e484f30c0a24a4490897f1186047a1b0c60f04520d820e4c4a514060e444bf892080c7025c04d89290fda07640f1806307e2027c116809701361fb401d81d903ae07440ef8a7f0e3a2494114822b0c1e247c0e480c91242184c01783be87e3129450183910c4a2472031c063013e076404d81e3012e075c49389290fda129453f89250a1a023205cc6a508c9023653f80b880c7247c0318097013624a43f681d903ae078c2308927047a07440f181d9013e025c04d803b1252018c3f487ed01e60fc4046891c8fd31fb40eb860514fe1c74461892501721fa44c18ae304ea01e4490891d005e101c3088a9a88c324b4228842f0582184a079c7ed125a280c1c589c51239018e0ef81e3013e025c04d89290fda018c0ec81d7124e08f40798227124a20bc4c1850d04ea00bc49084610c2520be0f1809f012e026c49487ed124e0764079822703ae02e2368c9210e162472230c06912fe184408e88ac877f25fc034811d04cd089e53f892d08a22b9a05cc23d12ca24744908407017103ce494809701361fb4493823d03b2075c37d86f112ca247420389210173116c0988a9b0d661842031c09701361fb40ec81e300c60e2c11380630716025c04d87ed013e07641df8927002e0fc453f891b124a0fa428685bb01e629743f080b9123903ce11d8225056e0fa400083f10a8a03cc05c891c877f183c312891c844f24b425289c51239018e04b809b0fda00ec04f81d903c60744501891b00c60fc4046891c80c7183c53f800107e224941f485bb124e143403182b7123a02e43f080f314ba1512031c34b00c503ce3f082270c5502e6493870b12410236312858f1346247c48d84f10cfa032401885bb0bb5021649688c1147900ee046892d0076230c48f403b811a24b404f8a7f124a24740428721124e101c0ef81d7007602e405b809b012e07640f180f3011a24b404f8a7f124a24740428721124e101c0ec81d703be1f543df892115c219a430b8619133a250c039808f149227ac12d885f10ea246a079c9290fda03cc230892d025a0efa230c60f0a1a030c13b887b123611843f082270e1911863858920844f206c2ba4085813e023449681df03ae00ec48e80850126246404d809703b229fc4928927047a118449682271186247a113c12d125a1c744938407044e24a43f683be88c3183c28682251252089a1dfc91f0c0a19ac3f487e10d61089e496871d124e08f43df8ad91222267207ec6690b861484335408d83be075c01d891d010a02e405b80931232027c04d809703b2078c22887c115de089c57787c108a200ec48e812d138a163c4938a7f047a101c23083b3011a03f4461891e844f183c251843b11aa1144251823b1222000453f871d0636249436886fb124e08944178407125208b41138aeb14ea099c550891b1022270207ec7e1124a1acc24f82670c2203f41df827510f61cea577c7c108a224743bf84a5025a27142c788d508a2069c4938925047a101c23083b3070224a441c87cb0e761ddc43d822d04ee260c13a4aed866e1ee416e4aeb80aa01cc0d94ae990ea219256fc8730faa217a0f2c08b036d069e3788ae681e7096c0f2408595d2246c05c80b7013e026c04b81d703be16ec0d387e70fda1f0413e892910ea102449680770076021407941a795d22b7c03b81d903ae077c4908aed0596069c48e803b15d60ecc203892695db24840d7813112392bae08385af8162099a042c08f010a05fa01dc03b009216ba574c1d903ae2474570442d866610b2573c79f09821e34390842e95cb0e041d94ae383b2075c48e8ae1924204c40db4adf88b624821b0ca7f124909f61b0835f0c1d03ce13380f301fe1c7453f87bf04fa19a437d885e95bb1f544984adb925a1c745204ad988b624822f3c5e712411b265c286c88b4316844934ad7838e2482476c4810cd9188625788ec8a4b1c4c292862095ab2d3c0728b5092eb2ddc5c1897495a724b41588455156b24b455a842e95a303ec0704aa599562a92567c9e71a252b3649488350e711ae635c869a8adf2494133802f0add2b2e1b1891a9593)))) (q (q (ReplayFast.packedGroup 6 0x164e2c9892a8be31c8c2f8469b94a22462209c23f08251006020840087ff01041ff455f8abe1a6a1ccc39912512bb65608abf15da040a2f3c5e71a392be649588370b2a164a3d8c7b114112bde343867b0b3124ee49d8d1a92e3193465789708247246407b812295eb06bc02b81b495e72e5405c49bd96ee181a175c4d109ea0bac140459f8a8a1dda232c59f08c925264de89168d5324a443986cf0ad9127624e86a8919f0c2c4a446298f72233a2a7c9190c3e153c314465197162e3431a86508beb14942fa455f96be157a578c7b90f211a963d186a495731a6422346eb91ba21aa36bc2570e8d0bae36b86cd0dd5081617582050d4d29a603a854c873f12041cf485b925a0dfc42d495f8fce0d2442d493195720b8a3dec7bd14d11bf611e895e88c31bc43ea8930888f110422384a50dfa11a4230837895df04dc4f7474d91aa1d32477c5c109521bd44774a8d91aa09ca539ca7304c1192e240866b118624b22d3ca8d12310f3e68d8d1d0b4e0f3c1e6864a95db001418c49118a7a147a3bdc9111231070e5c58b8d03861dea0b6c16d035d2bae10480de95cf20ac0d08340954b24b40cd84811569071e5c58b8d1342071c0e186da925f125c689439f86560964497439d873a320c3d38d1b1a3a325c51a83cf108a279c3ba8aa50c250e661cf898d07312b966168925124e310437086a282cf059c3a94ae39892108256cc79f0de21e3256bcbaf090929f653e891c95ab12a42ee8864957301644fcc04b13f12ade5a383f093a721844e9885c802b143400a4aa185722ae200ac4a3002a094a210cc5f08412a3e49688c30c1619aa546c20907ed0f261e484f4938f22c44e382769507015c03c82de94f704ac373493b927634723f9c52516d51fc63f987f10e9929d6292869c94db317c534c421190528f62cb88b493d71b3c55b49df924e08c414d829492d7279c6ab896a9383320c67e8c97121918de17182e1046218da4d5cbab08c9269e133849f04a9242e171805912152626038876892e328d441089e712d7344c6918699011525864968a850a051d1e11b874692bf016424f494985f209da49ec7bd084124ee1e683cf04cd15f66428c9718f629a22bcc57d0b2a15e22d4c5a904a524be1588317013e0c3a488c07112bd241e33e891e919f1e7c37887969193233c46489388b9b0984280c501149d0eb6367887311a215b2064c3ad019217343708c2a91ff1f8447189b08d471a8c2e6476d8eda25aa458c925062e09da456c6cd100122a64af891890b724b44618a3c8c9f247c468864e909b2e2c56b8b8c8dbf247c34688b110b60a0224ac339092a323c36f8786908329244f8483d951a248236ac4b50aaa133a35fc6d50d7d02561588317012920ee56b849e89730ac425c46518ca224e2417c61f099d204649185bb0cd91ff61588a6c8fd31f2c41d47db854e29223e3c0e5033619b20b3c16709b10d0e27888d106851ef66208927124a30b437088fe874f13c41d3477b95ae099a177c2f504ce328c1778ca48eef1c54547472d8f7a1cb23bacca3194a0bd44d581ce8da724a43668acc8bc7178c26946b388be114c386454f934e153a352ca490d231ee43cb46438c3e1362312c2a905011116222890685d7328c1758ca48bcf20f44208938896312c43a945a98946190a1dec92b1a12343c1de44998f8e11821dbc7110f72292a1cec5e7125d0ce653d8a8315aa1a4424c83b706720e742d48cb88c27179c49e45fd95aa2a0c4a445cd94f61b4a2cfca8315aa167a2d2ca7b0ff9166e53d85a4875b2a0c56a83ac892b29ec56a8a830d22125219dca830675157e5418ad5131112365418ad5091911e65418478862b2a0c18a452595aa1732271cad50fb5002e56a800b16ba2dca243ca7b15aa2a0c3488486894b179c2af44618bce166a210ca7b18e90fee56a8b5a87e32b545ac43c194f631da1d3c7af11510c7e496877b12e210c213ec61f0a4d09ce1108524844f1e8c3c6412380ca038207ec1230e89032656a8a7b15063104210408b8bce1f2449d406387820aa4425403b83be076407e808b007625fc490403b83be018c1b081e303ae076404d892701fa00ec06486f70df215143ea88bf03921bc449286fb047a183c2518015044a08b42b6891b0b1a247a102c007126d022e0ef81e303ae0764049809b00c6249c07e803b01921c7437b86f90a8a1f5445f88b515b2072437889250df608f448c858f04e6163c37889250df60a9c03d8a490116138c1028227023d0816102807b10220eac3598774840b081424f86b284e7183c2518015044a08b42b688751235089e274891e81931bec11e892d094a280c22888d50de2249406487450b1e0e5404586b3093e089c203891c844f0ecc1d388390f96081631d877710f608b413d408b8e8a022c0db40c9825e248201dc0fd124e08f404f809b012e07640f181df040a0fec0648927040a03f403181e303be1f5418f822700c600ec27985fc844f249412d884d123620ec48f889d10161b42064c92d08a210bc18d81a70e42249436e884d0bfe09cc13e403b8192027c07e81d903c600ec11389248193027c3d2871d0f1900ee493820507f603f411e803b013e078c0e881df04b6213418d89f1019209cc2ff420580c6076404d81e301fa249c10284a50faa246c1dfc8750b76217a102c3bf040a) (q (ReplayFast.packedGroup 6 0x18d646884588a2f247c2c385e1040e145a031c17300c515ce49484f50e761b4c2b9462d841e1cea271c9170d0620ba060c0c109c61f9c48f8567925a18142814459925222042b340fb944e03ea216c4590859138e060892d12421c2c38e891f07c724b430288c3163d065625f819507910f0615f8b2286c7116c11e8a9a861f1a0c33642f38d0619d216cc15b09060f8213cc18904cd072e01b8290824324a443a87d50ad9046e4968605148103ee61a8941189e0fec3fc8c9b0782204c4b840f3911624e2065c62f125503062dd80c10df6096c13680cb06a2247c492850f0f3e19f4490889901e6039430286010c061e3422182bb08fe1222079c26d06a2096c492879f0df61e3433684c10e420bcc4ca40d9823a048431640cb924a247c116892911a2163444085670ada1f9c3858920818316ec20180f3123200fc19a80d9039611fc48f867d018203943c9892112ce049422a889900e2038448b86f300e61e8c13380fb0e0903060798919066a00fc0e5847f123e19f42018b170ce62c6448b8201019622a403680c081e716ec18781cb08fe2e8423e8cb708d626442398b5f09c6247c33e84030cda20b424486050c02180c59682010d2e1a7c6ab892116ee11543858c4118f60f8c67c8443124a30b4370897b045208ac5958a49164a0c6c64785470a6615045558ac1062a1f4c1b88b6d16761fbc4ba84a515ae1fec513859b189a318c1fd8c9b1026193431a85cf050a0ddc08d83630e4203cc251878d05b204ac3d282790c7118d60e5847d196e100c48f8991061e19f423f866d105a248438583e319f2181463d84890c02180c22189250dc231046168ba116be0804524831b0a8e2aac18a87d306e22db45968b3b12ea2b5c5138c4d18c60fec27187ef094a1fec2cd8b25191e326c409864d0a662b04595822b04522ddc6ab869f0d2e08b43c38601050a00f4559833f0c6a24ca3c3c11b01e622243c34279853a09e23c3c86f10d1046e49084550a2615841c8811b04a518d611f86ba8ac3248422a806f098a1bcc0928a8304cd03ce6168925196e2d7c39087fd0f1a2a5c3d082bf01e61a9c31a89bd0d3a32bc4d586b9146a30d457289e708d215f439785a30f0e33f43ca8d151206209c0458695077a158c68f44438bd60c6c561854109650f8e49084550c061804302822d07260e5c468858d0a26046c39084a3050a2acc3e7887514921fa44c0880710010c3e2dd81cb1322247c116867d08fe24a4468858d061e248438586030c0211f424486970d3e292418d87b50f9624a44d6883310f90e260dd8946861f16ec33641cb923e08b40e587e706a224a4468858d10ea15b20b8c921034205bc0b884c48397100c0e5891f045a0c3c2b083e301ca181404e8a0301860ae41c4841507c10f8e2dd867d168625ec1c4892515b229fc408882d0e4228e2187c70b1241072e48f822d03961f9c1a8892911a2163443a856c839716ec201891f0cfa0ac404e8b43065608b45a0856112f60f8c492850f0cda20b440f816103ce07cc0e58443089a0c4a04cc099062e0c3a5a1c3e102b620422b0c92910ea23442c6856096831c2c49047038f721c0a592c7b90cda0c6c3008a488a1f245c278850e946f180451b45cd894e173220ac15f16490f0e1e1841496772c6c20b4899923200fc104877a818303040ab80dc8ad322642b484ed14192ce65248796966f162430f487d925221f443f892910fa232c2b643c9906220cc1e4444d889a10b2599c92108a604c40d74b3188a62a6a4bbc92108a625da597c67d156619b220bc5e5082e0fc2078c92b08a2004a06cc0d901e20a621ddc92b024e0eec1d540c181820a323bdc919066a1dea591c83110661e443da87bb0b3219e45914b2b806e0a844be4b29922e1a0c43686d509e92c9e48c803f08aa169c0388a5901452c960ab8252964721fc18840c18182094c0af80dc9643181433e866c963f19bc4ec866a963b23442c284f10cfe187258cc1e30cd92c5e33f866c962b2e5424240cd863a0332571cc6307810bce23f871d1259098e1348746812b098c04a4205994a0bcc1024469924e31043708ae286f311a41bc4b138cfe19d2588c455094610ea587c3811a352c360728605085d2c16582891e835723440d5476d96ee11923aac485092106ae277876c82eb06ac0ba8754961732ac24d4b098afa126a583ca5718992c16278867f03f52c0e28f8260960309843e785850ad929ee46a88bf1405122e4908455033e29ea20ec41d09152a8622a8aa086332b0418c8abe8687247c300867f06852bfe18a85aa95fb318c1fd49c58562271257dc2bd09ad2bbe46885e282172b040858abe938b114421749a5993a32ba223cd1f088d134e3dc87908957248410484aa827b050c09e84d28fef284c3078919076e245a009c013001e2692316c017002618b2376c1a300262712361c6ed02761b0a3fac11715dd15e63f286010af11b0609a81390d8112463fa849087430e8424845a58fea1fda252c3a10fed11a62528468883b129420e43c187821692564c3c119110fee1e08c8686e30dc41fd4485976212121f8cb4907e12ac622f89208dbf088436f4a61832e2b22528c0e5156127fe142852113fd20b6072882c8dab1b5448b44b18962245a3c9c79312410236046892a940f045c5304981826a281a391c7b91301) (ReplayFast.packedGroup 6 0x1aa62c688c10e75089611c82248d4324b41588aa48d2316ec479468b8e92247a342c0170022128c22a82da8bff249c19b85ff12a60a52323c8850dfd18d619b832d0f1d12de48b87a9096d189e285817f00862412189c92b0626099a2fbccad0b45179e092817f011e06da2dcc6050fb9012e02585f68b6b049431c45a9824a06ba2ccc8c10e52265a2b6cd0919fe343c1de8d251571158622a89928a2b249c2078383051a141e4c1828e89ef1454277c9d710bd138e286874680ef01dc02a82e089b3292455e447392f228ba235c6f1131d116648b84f10f461362227c32915d111162598260888727ac494435f8df6096456f89248477118c3e98b35156e26f2046c92b04760d7c046441f9a46022e34c808a87e721d442f43e592320cc40548404840b081465143c18bce346a035c91900d62baa1d8c4f70aa10dbe3f383490d510d7638f888c84f32cf459f891d120209e21abc921024a1b9a193c92d0e5218ba138c92d11c62a42135c0e50072248208cc7a11411026604c825b124a247c08c87e70ace0d441ae826b1255046648f832704e2026412d826d124a1bec3cf81190f1909c6496871d07c509ae31a892882330264136825b124a247c287867d04d609c4390871d0e361c7c44b8921113220ac23f8489165e046422143278e16248204cc099123e0c9c3f38566864f0264496891f064e1c741f143278e162482189c61104660ec2060c92d117e03020c2c545109105862f58a7082af248409886a081831eb4335409982c2030448b891f0c02055c0b0891f12421814072809908fa2b4a0abc7a303f212bc55986f713dd03060608899124103060ab816101ca02641a880c10806061439082b1123e19f4300860312420c4c49283e507d216ec13d83e114920a74150829b08e611fc235841f138e12240168201094604ac31c43138f3e17ac3c6418582c2039404c83510182247c33e86010c060c9c490809d08fa11fc23581850bd62b0c2dc8312830b24941f283e90b7609ec5928489053a0a8414d820108aa18e4092849f00d2057e54181b282af055c0af84a306ae061449280c101320fa413d829b05420ca40ab815b02be05840728351123e19f4244820106de056c0b08329123e180c1e0809902c2247c1a8847d01390f0633e8b2486df15842d4435791322482193c92108e6113c586418582ae057c251832902b6058404c818506262264490431386a2122448f86010c06110c23e809c83cf1c4434841858cfa247a0b0c09902c2245c34183570b76245c3d18351080619b423f83e107d60fa4508818482c3058423f891f0cfa20420b0c16101320d4420185bb123e19f45a1882d12420fa449287e915b1058604c8351080611f42dd82b1123e19f40b0881f0cda20b433a83f31242079c100844503e611341958312816308cc1d94099925221d4494891f013224b4302867d0d1623442c687d514ce19aa04cc5bb125202c443a87e70132246401f8929123e23442c6867d0ada1b1c1b78ab312420a14104860d00d6176c4a6814b064d0dbe494891f11a21f9c2c6835d125619f4451874a864f245c3ca88a8816324a443a83270132246401f8929123e163433e836f01ca180c49082090bc202c43e7894d0ef6245a058c921041200fc201892b04fe141c4bb8131166608e41198057016212ac20a8267031e060a1b7c929123e23442c6867d0806228c0b9851705021b3438789d1123e234445181731096191a193c92910ea026448c803f1252247c468858d0ada1b1c1938ab3124208244a6877b122d0c9e494891f11a21634111863b0cfa228c1074099923e19f449488d10b1a026434283270b7216d443a8958864f247c494867d01321a2c277858d10ea24a43ea8a43041e18ea04cc929123e23442c6867d064e1f9c04c85b90b6a21d42b686c715661d241304099925224b41938099078224a443a871b125a247c33e892108aa20b449488d1064e16341b787e70ada1cf4327861b15660a14306806f021a05cc4aa43c190ea247c33e892108aa20b41ae892b125216341b787e711a215b431d86c7078219d455982850e9605cc30684ef00de186c4aa810c864f248438589290f9616ec494887508b2138c48f867d125a026449087c712522344385887d0b1a15b431d86c715660a141e0848908fe07f435b874b02e604ac27783270c350f0641988310d2e1a7c1e0445989c6247c49488d1125a0264490870b08b2249433e84030cea189c336869708fe2c8c44e8b4289c7247c33e892d013224843e3892911a2163438d87e908fe122459786970d3e24844948875139224a4385863b062216643da86f9063502664968929123e23442c6867d08fa21fc3f3835d06d60db41b7892b08b2249404c891709e2193c43a84e290ff24b4158891f0cfa02742dd866d132a24823a5c1730ae5189e494891f11a219f4327874b13f5138e49488d10b1a15b431386c709c612bc559487d92521b3456340fb890a03ea417c0b712dd209e0378b3283ef0a6c0fb4813925221d43e586268f6321fc3d847e98e3a0aea1f2c3e5053e09ea04cc32b056202623cac33706620c6a3c3c12504cd1d26274864e8dcb23ec2f782808ce719f42c685e08c4f24a42c488370c75082e105844c89db13bc31341f784620a5a0c2c917124a2a4c25d874909da07dc2de86e50309))) (q (ReplayFast.packedGroup 6 0x87420982430c7a225444740138616247411281a1061200e4048817d125604c422d83030df6294452f8973124e01bc144898b0332004c0e48928848f24b42178ad3086a1f043f3892911aa0a1c037874310e613cc42f84a90e361e6a0bec92b0262116c37d85c315be24a44c5892681230bf4181891d125604c422d8927047a101c1d4828f02fa024431489308343068413789268343068413489268343065c49183030612091c1318287123e0684139837f0acd09ce07289b31235098e0cb83030612091c48f80e504a60d0413189b31235098e0cf82a71246247429083e30e16249a123cae7125908961368926830b14840c2421f9562115456d42118d5e28f2022c297008a0a32103c029123507763ea8084833b13841d8416382ce09ca03fc07f154d030648b868302cd00a63c487850fba1be437b821f08ba24640608307061a0be437d89210ad207742b486f90dee087c22e89190de21bec0b18859033a249418389270fc224ac112837f12420bfc17c809f144a245c48f84df08b600a20cec6ff123d058e3c486f90dee067410386f70df2084437d83070de22494493821f0ad2091c490845f033a1e143ee86f90dee117448c80c105fe0be4187809f015a28342ac8557144a065c1538a4902c6137c48f41638052237c46b88db04c60ca40b1426384c604ac48e4211922e027c49185bb165e247a103c8b5150a247a0eec92d063e23543a6891f044208b4164809f154a245c50681f91562114c346861f1446161c43d861b04220774103875710b20dd2164c9230b762cba131c7450b1e247c5428a788053249c492892b02521bf4097823d1126146c1d580291215058e0b18864848f08a4131419d92421e243ee86f90dee087c22e8919124e1bc4492830705fe1bec0ce845f1142227c12386f90dee027c49185bb165e247a123c917061e02b40558247144a065c1538a490aee1cac03a82db05be0b2448e419d8df21bdc2c189210f121be437b821f061e067446a8307061a247c4dd871908aa10ea2c1c917013e248c2dd8b2f123d15a649087dd0df21bdc10f89290ad2160c2b98916861f248c2dd8545061d160e04f89230b762cbc48f4573923e1634542868d14ed15a6183830d132a248c2dd8b2f123d117605489230b762cbc48f40c18dee1be442a845d0182215410f86f70df20c1c1868921123e26541ea445d923202a44918b2f123d0f56597892281831bdc37c80c1150a247a060c92107aa248442a821f124e1bc449286f90fba0c1c3c287890df6030422e867d123d117642a821f0fba0c1c3c28789061a207c4168167141a2a3422a843a8183030433e891e818319b440f867501562834294855114920a9c0608a2487ab248c3ee821f07aa066c04f89170f0a28342aa8853060e1e2418688490876235436f43d5815602b442989270de2249437c83070f120bfc37d871908be091c5128197054e29242bb872b00ea0b6c16f82c91239091e00b80c0843f1bdc37c85cb048e1f9c49386f70df21f743c480ad015602a448c8569043e29943f687c1125221d4432820d0b8e11742e4872b0ae5087e2b4809f015224643c287dd015602b412386f70f121bec2c1892b013e02a448c8917141a155c2ac80ab015a1f9c49382f911be238c46b892111b6117c10f892b1242117c47180ab015a1f9c493889f0ae6219438089291182247a10fc7950b2e18c448b8a0d0aaa154c3f383d50e0224a44ad84f50b1226b430f822d043e288c3bc85d10ea518c6432820d0ae6182c48f45838fce1bdc37c858310ea24a450b8719150a247a2c1c917141a1f9c2c18a170e322a1448f45cb924616ec597891e8b932a1448f45c78e322a1448f4583925615542a9894e8ae72484056820d0aee247403a81fd14b228940cb8aa68ad3027c48b87850fba283405489190aae156405580ad048e1f9c3c4884f0ad21fb450b892b111622242b985c70f2a1abc48f4569909e027c48b87850fba283405489190aaa154c05580ad048e1f9c49485690f8224ac27a86a9123d15ce37b86f90e322a1448f45698f121be437b824712521f9c2b488c1123d15a63358a85123d091e3f387dd0f0a1e2449685691246027c05680ab01521f0450b860d123224ac4948875122e28342aa855309ea160c49488750aae15542ac8553111622242fd8573048e17222c1c8650b0618ea2e4c8cb1271160e2e485cb0ea515a637b86f90b7615a4597891e8ad324b43f387dd0f0a1e2404f80ad015602a448b8a0d0f82285c48c85530aaa24ac49484f510ea15a433285290aa229242c1863a8ad316ec04f89170dee1be41798ab3123d097e2b48916818321fc3f0823709c6097c31880c090ff24ac11287bf1251030606089288fbb1f7449186f90dee16ec597891e9057127c14a42cb82fe010c55442c985920b2c49081fd13950a56493829512a60a5a3eec09f122e13c448f47cf90ea15ca3d6cb1f12591e5634983108dd7248c44b8b2e8b671bac3b7457b923621e425d857a893b16cc24e83fe8ef7246c10688790ef51e1e30288c10e691dee2c0894a8e97099c0c783748c531c443144749924619fc559866c8ba7174c0bf80370f0d010e0bf80430735119e24489b908cd13be27788608e7b249c203803f0a0e2a02387c7d5077d1bfe491860513662cba373c91f0c0a247c2c6867d14b5) (q (ReplayFast.packedGroup 6 0x252425784f101821a0c22c842d03b2078c1a08919014a047c00b86b6885b094c15389ef067e1bdc5598a8d14050e2e25d85da823f0ccc0ec81df03ae07441a0891903e201ec05280a11236245c493838b123e13c4461850f124a160c08f87c31239106e0a784ce87170e2c4f843418876078c19981d900f6245c48d8683123e0d0414280ad0f46116449087e908aa292c3c684c30a561bdc2228b02868307640ef81e3066610ec48e8341124e10ec48e88d5123601ec48b8683088a247c0f18333083602743018a490ff9106e48d807b122e1a0c222891f03b2077c389858f08361f0c490441b923616ec03d8333085a245c341841b0b060a1c22c8b13149214cc18d43419242280c58889a30f8502e62fe8b5f0d3a118c20b89bd123e02e41a0884d1342001413c4445946e247a21dc07b122e13c448f442d92362494452891e883702b4159822914490cce48d892d0e3a0ccc48c891d08e624ac1f1891e883308dc2ff438b8c32185c524433380f624b44938333040e245c34185bb071626a433a438b922e24b449087a30e3a1e5c3da86830d2e19942228541123a185404c870b06fe192431185970e310cce48b8683125a1c743d189f10f221eec3da85bb0df21bdc4908545123a19d422f870b0d2e11143f087ad145a22ec45b859711b61ba216ec8890b2d01ee0f181d900f61c8438e8ab5125a1154490411d8c06292203dc333023a027c56c8925124e01ec04b809b03c6077c0ec8a030b060e2c16e4333823a01ec04f8ad9124a246c2dd83e901262464493887b012e026c01d892b0fc214b452e86e90dee15142c182a704c2106400487e10b761e643d0841b11ae0ccc2cb441b9362247a20cc791123e244443143338cf20b3e34b86748507114c0d3c92102621ac208ec92703be07640eb891f02360f8c558892b12422474098840700861ac203dc07b123e24b438e83e3007624aa03dc1e303b20a0c199809f03c6077c0ec809b034e075c251898505ba249c08e807b124206bc48e82d1059e01a44154333886210ec558891f0e3a078c0ec89b10fc2136c49542dd92421f0c48e4283813e247c049891903c6249c0ec809b012e069c14187b9043a0c6c52482a70b050a0e0f181df013e248420d872115b2106421f843d124e076404d81a703ae128c07e828304f60e443e1891c8507248424f8069036606f403c8947085a0ccc14182dc8837247c46a809f03c6077c49381d90136025c0d381d7123619f449085d914fe106c302891d0b0603f43e1812b0b1e0e440da8645107609ea2ecc9951241069e4928a7f125a069c22a892081fb047407e45d38b76246a1bbc6f906ed174648f867d0d15172e207897c8b93248c2dd85d88b8f209c490441f91e224aa20ac92102561e4a1a3c34712550bde17b87a50f190ff66898823083d023648e892b02620ff40468069082a189a2e2c5eb0f1d160e50b8253094608a6114874689b7114426d4577925a1f34042456992521f2c4fd41818de214b2008c09b005a00420bfc91d02fe254c0c04535924616ec29686f70df20f52296c5bb09dd146e296820d0a361be4277452d8fc61bdc433451b841a173c432451792460394483866c8a032b646208c2d1575138e47d862504f1113623b844c89c31ca40cc44b78dee1be44b042478faa091a246c2cb024e099a123c8c1048d11ce4938335047a2a02233cd091016342a111c9290b1a21d411141299256114c1a4812888cb251413344618dce1634107830888bf026448d405580aa04320ccc8e3033226ec38c407792321154038820901ce038403b826688bb0d0c19f4163922e1e8c33f84f102c61c12222c7250c7d060e104803f0305110e22a88490a4224b2209c92d0a5a18ba1d8c37116360dca1d5c60116390dbe2e9891c86c717ac222435f960224a21a0c23b08c90ca638886a48477123411d4011802211ca18fc01709c50c3e28b891a827704ec3bd43098d5224a2183c26d06bd0c0e203836283ef07dc49342fd9642248a06cc00f01b10be658b892285132cac4934145938a24b209ec145027909ce51287f684d31c5447f4263881e223a0cfc367033e25fa123c92d0e6a273c335424388ce248a02fc2b9034a025c02f42258d261ec210ec7170a01068600786ec826b04d43614199948e24b20bec01b003209e200ec021003a09e20bac92b06de09fa009c013124a096449340df840206ba01cc733115d004e48e82fd0616004c48c80710412037c01f892680270684112891d06120c0c18586fb002605d400981a1123a0c2418586fb0fc200e411280130df61f84348891a8073248c01c88b3122505d64968ad308aa24a421a87cb10e623540be84ef124e17042e1825902e905f64918913007105d649488730f961e7c19f86cf088620dc0ba4091910e12dc3e840258f6a0842004c7bb11160022009c1a1044a2474184830306161bec495845b0262004c01280911246171448e82251256116c09880130df60c2c18183090342009456f89291316249a048c6fb02ba2b7c494898b124d009622d892d085e2b4c3f3892910e6217c2e28534802724ac22d81a1044a2474184830306161bec01c8091004a091c04882250612068448e830b007224ac098845b002604e439886fb0c52297c3dd892704b20a244c589290faa24943cf86cf15be118443988ef0e0e) (ReplayFast.packedGroup 6 0x476153891f023a2304302845b0c8a19540da411d923e24b426b84530e421dfc46a8227023a2c12056c30b124e0274004892903c6077c0ec81d7015a04bc18582f3001224a40ef87d5123621d42dd86830b1210241a385e0825f24b4199812f033e163c4df891b10ea16ec0bf82eb0bc10d1e2f4894286672bec496430b801224a449587cb0616238c39485b9123d0c2e1858919076e24b404e81e303b212e2185c009125224ac05487a30e2228ac4f9811f0df2247c2bc88d109e22acc524875b0d790bce179892685ff100c48e42f388be2472175c5e91235072e493849f080e072c23241e58de2079216dc9190aaa04fc332865f0836153a112c9290d0621d41128a3a850b103c021409d813a247a0a5c67b15ee052a138c041081e0e6a123c739135e1d020a5c92b0b66219208fc78f139a1e32060c7a90b89027604e8605125a180c300865f0cd20024494811f06da0dac5128a130c1e246448b87b90181047e00489291236027430186010fce29241df40c1944227f204ec7e7001224a404e89170136027c0498097123203040c287c11256047c0a5809d122e024c45389188297246c37188750a5a21945248a1f1012052a0cec6f110e613ba08fc9190f7217042e188a713f9030630687e7125a09c439483468157023c3a5409d8cfe1f9c004892903b2061408f809d01560cdc3dc891901260294050860d018206740998246833b1e0c4e6892b13b6292427288af033a059c3b18761050902ae05584a0850b13d43af4247923a1e4a04ec1d903ae2474490809d1212249a08fc5bb1235032e5af876c8157032c05580ad001224a43e0818481970ccc05489190ab2155c2aa8553015602b433f87e7001224a40ec81d7125609c427a860d048e0b6c065878909de21ac46388dd050a187c50e877102660c2c17640cb80121f9c33f80a9123209c405580ad0c1a091c16d80cb0ab2155c49487270dee13bc360886b050a187a065c927162614bc48e85550aa6047c3dc82ff019624a417982a70af2289430f80c5052a1c2417542f384c20bcc59c43338cfe027c22c430b8cb606da179c51906ed0b6e0548919023e1704194414b9252234410e863b0e72161436385cd0952052c42f42859252231c2c586530c89091e475869f11161cb207ec92911a21b4c32c863a8197009c06980091252076406589190142284c07e891d125a10520c2c247125903f62cc8a15048d032e18583b6813b1f040278b328013002404e80cb125a0d641ad8a250c1e284c48b83b71231032e04e80cb012e02ac0508917076e2462065c009019602b43f6892b142e02743f384e1123d032e04e80090e5203f404e872900121ee4531899d01960a9c1a6835b082624aa065c009013a1ca4065827281fb246405287ed142e24ac07e862e81970d641a580ca813b02740f181d9030a01441428605123d0a164968ab508aa24820c2c009013a06141ac835b144a183c48b82db142e0a140f181d905e61bdc559891e85e726343fe843508aa248216dc6170c3221020c2c09d125a181448f40fd8c32185c3348009014a1c045248927066a030207dc92704b220aa04ec09d015a00240558a17013e01ec49640f5859606da04ec09d123200243f381d7124201c407a85c10b86110c03f8a1301aa03144c9892681eb027448c892100e2029400480a1142e24b438087e703ae249c19a80c10df203d449080710fce035406282db156218aa07ac6f714260a9c0c2807e818302840ef81d7069e103c1c1839b00fa284c05b80c505190276004809d125a0d641ad860f122e1e8c0f181d9123616ec179892108aa2ad43908a4b0a661c1448f40b781a6009c129409d80121f9c48f807b0136025c50b856680f7247c38e88c302c5009656286db134100260ec81e300f61bec0048919012602a448f89170cfe1e8c4f887f509e21e344a487210e3610c446a809d01810026199807b016e249c07a891b123e249412d82590fc21bec2dd86490c46002430288630d2e0c6c38e802481eb01ec37d80b7066624944938259125600ec4f88916816f249c0ec81e300f60ccc492843b088a245c49686fb04b6246c2dd847306361c8419b878d0f4a280c0f8891f125619f4277887b016e248421e843f130a0ccc492807b03be025c286891b0b76260c0ec81d7081e113448e87c30256163c1c8817f036e06bc1be8275016a0b040c8882e816f26d43f180b70c06293c29e8862816f077c199892503b2078c03d843b088a245c04b850d1236096c2dd86fb08e60c6c3dc81f1125613bc43a8cf9124203f443d8b771a1231ec50187210f1a1e9464782a71a56260c0498aab152e03d465b8d57185a098425684c10fa60dc40058b5f16da1fbc05b802f157e0bbc1e78b1b165a2cec2fe80b912ea26f42d280fa898309d41c887c3123911ce4ca8920888b1bec5058995124110ee185807a866701ec1858332885b1ebc28843338666249a1a0c91900662b42199c07b06661bec0f181d909821b7415d892086670ccc48d818190f206020f2c7a903ca27343c74333924e1b420f8c92d03c6076401d8451122e282c21741e58de2267a0e8c12503c902261f4840307c10206044808102fd047e272872a80f701ec49040c18e26188448d407b9236077c0f1807b03b20ccc0eb81d1068224640f880a50142047c48f89170f46))))) (q (q (q (ReplayFast.packedGroup 6 0x142a0c9c005125600ec03d8009125224b41b38365144a04be48b8343049d036e38e8986800b01ec00481d9059e065403d81d5001224a406d8835032604bc00282cf125a077c0ec81d7124206dc22a81af00d20b2a0cac919012602a448b8195123e04cc3f38929049e17045194195925a0652127c31b0f461be419f8790832b248422a883c83271f9c20783a30edd04be3f38133074a1d7a07ec31b0fb6128a06dc2cf125a002449481d903ae036c09780fd049e1a5c15d892108aa06bc41e8a68825f01ec3f3800905e503f603d82cf01fa036c0978009125224b43f3819305b6246a0c9c1df03b2075c1ec839b00461834262412f801224a44458809106620c43f383010e361ab206dc2cf125a036c22a892081b7002449481d500f60e94099875d081e01940eb82cf125a249c48e888b0fce1d7c03e80fd03be07640ca80091252075403d83a5026604bc3ae87e70ebe01f407e846b0c3e249406d806501fa0bec2358925001224a40ea807b074a04cc3ae8927123a103c0ef81d903ae010404182ff12fa127c54182eb0219036e0c980db1426031428a4193911604cc494869b097e152c44d86670cca1e443c781931492287c48f4195922e026c0498097094602dc18582510d2e0aec2a6819500ea010416f84fd010625f44fc8a8302190c2e03e860f0002222c0048929106620c409987e7060324a418d86ad057e215437c871f09b2247c5598a1e85ff1bec18d42fb8e42292a175c069124103f60ec800900f61f9c167892d013e0ac41758a1b11aa03f2175c2cf125a115449041d585d6027c167892d00f607641588ab1143623543f380090122247a07ec91f0123245c33f809112521e8c4a484f108b213ac0b38acb09ea075407e822d10f6233a175c00905d6245c494831b14961be41a1833e85d701ec17588050fce0024179c929123621d431d858d123d0bae004892900f61f9c04d82cf125a025c306891b05b721d429d42cf80f61f9c004891b0b76079215dc2510aba0f220cac195123109de43a8574843f22fc38e899d1155058e38e816280f701ec48e41838e42058e3d18790828f1e743c840d792521f3436589b7159901ee0c1892501ae249c48f8065001224a40f181d903ae29ec22f831b0dee1be455981c900f6247c00489290f961f64495833f0076058a03dc07b125609dc04d8097028e1fa44904147828e04dc139891a828f29241e384e900ea248410f81af036604ac092825309461adc18f82df150608b42b58781028d09de48f891708ba058a03dc009125207640f18a7b123e00ec228816300f61c84217420783b2105450941e59252247c460891b10ea088c33e84608307035c378831a829719dc16740d783c6027c48b81d9040e1e8c3cb87e9124102764908069035e247c55884550f0d019648f8065122e027c04989190f72052c3c586f90dee002449480d71256026c490809d03c6076455985990b9a0a9c35b414b924202740f181d90e520aea06bc0650076245a032c92703b2078c04e814b1242019449684d7123a075c0ef8407124204c406180ad007e08cc48c8b31076e041418082fb052d02b64908131008625dc59980570919019603289190f72248448e814b026202b40ef81d903ae249c22d8407035e06d4061807500ae0b2c020800513b901960048929124224740a5813103be07640eb80a903ca249449384070306116c0d781b100ca035c04781cb0df6096c387891a84e712a449487cb10ea16341df886514ba1cec52488091566276a0ccc1991259052e3d18711029609cc0a0892b001224a4175809f01520b6c3bb827685d724842738009125224ac04e81e303b20edc11389190dee1be452480a50b3e0a9c35b414b84e60024494892b0f9624742fd876b0ece0bac1db87911232249c3db875908be024c0b386610cf61a1c0a5888909a90bae0a080ad013e02a40b389190cba1554514854e84ef248404f80a904e6050404e8009125224ac16d873703c6076425c4273801224a405687110f46178c468891e83ab26b448d414792520d8439c40c3818624720a1c38b123502b60568920825f24ac41b87cb0ebd047601f891d025a030e203839a815b002449480ad122e027c04989190186047401d892a8187002449480c310f604bc056803b122d04be49588370f9618ec2c5891e818724b40ec81df03c6002404e80ad122e027c0498927025e24643dc87110f161bec2698703028604fc49480c306c224a2061c0c3125a002449481e303b223543bf845312561f2c4e18929106e1d042c5891e8187030c49488370f961cec2c5891e818724ac26b845303aa08b406181470c1d07563d280091252077c13b8acb123616ec2c483470bbd051e4f184bd12fd04be0048929124e0bfc0568917013e103c04989190f7204bc4938407123904be49587cb15f204bc494892b0f96249c20788370b26075417f814710a218ea0a3c40f12520d84432412f8f1621742e189f4823b1ee4394899d0b32247a056c0ad0cfe247a056c0ad001224a42c5891e815b0c2c0568131123902b605681e5124a0c2c493809d001224a40f181d903ae0474139800912520c2c09788c1123d04be394800912521f540a3813f03b2075c35981b512aa04ba139c4d700a214341db87a304e6246419e8239150224720cfc23912a104be48f86050c89) (q (ReplayFast.packedGroup 6 0xc540768aaa809f246c43c894a80970e341c988b08033168c49e8320801f1bec00989f0800b247c0258019001224a4007892b03b2078c002892510e6013a002c0051242050409f804b0cfe24743d184f102ce226413e84b512350016004892906c20024494800f12561f2c0f181d90032014403f807d001e24ac00489290f96076448e81df03ae0aa400287cb123a008402c891a800b001400d805912350016154849f00fa003c495891d0096001419b8267046203ec2ff86fb09de170c2e089ee80ff13d4123873b0b161b34140407d83c60764004892900320144025867f123a003c4958005066e077c0eb840300fa096c2e987cb07c2246c1f5889d0b1a088c107828903ee0aa4133802680fb003c49580190096078c0048929124a21cc0ec804e80a323544608a02809f249449483a714f61b3c38d81770305012e48d804b01322472025c0091252003c49587cb1242012c5588455125a1e1c48f404b8032003c495804b001224a4007892b0f960862025c1d703b2248448e8917001224a43e5809b03c61adc153812b035e01d448f851f14920efc48d4019923a0062011c1d11241006600c892d00462464032892108aa1f9c007892b001224a4002833703be07640eb891b00fa2a84027804b030201644928021077e1bec028404b88060dac025407d80ca08c448d8019125a248422a81d70fce003c49580091252001419b81df03b201f40028019125a008c48c87bb018a248422a87e7001e24ac004892903ae0b4403f860f122e21b4112858d123d01f601d809900b3060449282db077e103c37d80270512099a028c3371056013e4908069017606ca025c36d03a900ee490806900ae06ca011c92100ca0c04103401992361f9c00489290032103c13b80991239006600280230142246404b891700a2013c143800f12560024494833700ca077c0ec81d71242247401380590032006c021803706de246c025868312fa0a3c37d823f0e1e21d412d89250f521b1406b88970075016619b8059084601f411740598fce159c48f4027923a179c4904023801e0024002833700ca077c0ec81d7004e0314040892500b2094c05b8023052224ac4948083093e01f438e8577123d01f64908069084610a40af405980fa009c11880091252077c0ec81d70fce0162040c027018a020401382310012077c0ec81d700fa1f9c49480588103002449481df03ae094c01186f1073627fc09984cb1235016604e80f48077245c48d8143166e15fa013c02715621f9c211800912521e1c48f4027804e247c3f38566804f001419b806503be07640eb84290076001419b80270c1a019421482e3001224a407f82970df61c3c48d403b9242016448e80f506de01f40b48125126202dc14c400f801e101c48e400f923a02140078065047a077c0ec800503ae020419b823d1242055c5708131060601a4165803b020a033c14a408588b62482040c1d900ca001419b81df03ae0354069805903260b8a01dc059024e010c485400f80ca00ec11e80091252001419b81df03b2075c0f18085123a101c08e81e5125a114454c81d5001e04b41b381a102fe0ecc501814503e2020441c8111021e02bc37d80b3052e0f4c08283d083ab0cdc1298027804e07520f2c009010a24a43e6891b0b76079208ec91d023a284a042c085123a1c2c490431f96ee2dfa185c7f918823132180c33500e208dc34242ff88c616aa061c131018503b6076806701d50bee48e813113310bce3888a0085d72cd455b4247848e24a2170c98912410b3e37c8a068577217c2778368825f249c00f8021025d0a3639082b10f19082e23a820a84e3238c38a88b484a3249425d8a4481e324ac20380f0843f2e0c5cc4219923616ec0f240859256021449384071239015e02b807905c10216032892b0fce001419b80091252249c11e892108b62a6410c892d0e3a021448f421986ce1f0405b81d580460a320c9c927047a247414a840701fe01141338127923a008409380f4830724a41ae835e812317bc271407b8e6622d2002c91b00f6002449480910f9a24744938005005202641df4005801224a4002891d00f6024448d89270f9a026410f881704ed04be19580fa812324840f18009000a01ec0488917013e076404d812f12521f2c4968455030603f421a88d5123e246c1df821904e5060e09c8117001224a448f8ab30ba2246a097c92708be2472083c7a301b713c42934091925a02441588182812324b40f181d901b60024494810711aa0024494807b0f96027c05489190122247a083c343049d036e21a8455124101ee03d81df03b2075c493892b123a2484385891d1242055c027819480f701ec48e89210e16249a03dc92b007600244948107125600ec48b891d03be07640eb807b124a24845708157026201a406d8162820f24b41b38365144a04ba06dc92704b2075203dc92b0076245c002823f001224a40ef81d903ae11ac054892b14fa24744908ae102ae116c098806900ea0ea41658251020a1bec493832b05290016004892900f61f9c0c9800508521c74042891e800b075c0ef80051256248448e81d900ca055c034813108b62b8406d8107124d036e002892b0076064c06d891684a32b7456f82710cce1522083c91d125608f4203890f0752041c16541d5923a249c195840703ee0b2a0caca3f0046) (ReplayFast.packedGroup 6 0x4cc1a140ab9252163404181530802131c20883c710ea163449385bb0bba098456a8a4d048a04e42e581330b2a17cc14d81b715ea02aa1a3cb7716fe248458a81dd004a0d165af8a7486871594262867f0276004422c433d923602644934333924e19fc408800507ee2482198c05102750c860ec8025155d054648d867f09e21e8c40881510a5e150418a892106361e5c38e833f055e0eac49441518402246c278867f02a219fc3d189190c6a010400488f5124105463278928829f046c09d40db82a2053c06d431f924e08f419a873c8013002440841a9835213b218ac683095e149a187c71d11690c2e5af8b69063d081e57e893f040d01fe5bf81d880e7126c03f405580e60152071c00501c5036e33f80da81130d4404441c59242127c0e2894685fb211c49642a5854a249a17dc92504ce127c07fc31701fd0bb657f8a7485c7081c16ccc4118910b360088252828f249414d8146838b01a422581c5036509b6136840305b1045e49285eb022e0982080c10106890abe49684550d410a66493829d064a0a5a148c0e50336140c48f428f8f4a0c5c3c64277867e17ea087c6fb04b2043a0b4c16907e22cb417f41d996be07645bb8a7484cb0c3c451825d850213d445640ff805e224a060c0ff0906030448f40ff81fe247a123cb1b028903fe12385bb124612042db85bf0fc203fc54289bb0dde26d43f089690be2205c38640ff848e16ec49185b70b7e1f8407f41939636064a123c7e1030508ee207840310c904264408108845f157c351422991a21d3a04dc91d0406026a0bdc68302f50896339891a843706944ba421985da1dcc3b88280841f00fc1fa420b85820b34289415f82be24aa0a2c14507e22cb457f41a7834e24aa103cc6507f507c66328ac883cb318c56441e394ae313a0efca27061507765cb848483b32e5c4d541d787622db20eac3b116dd002e1d8800a83a30dc45b641a586e22dba0d0c3710015064e2fe869c831f17f45b5416988c617920b0c4630fa5051618a85e481fb0ac407e40ad815a2472065c23b01950236037808c8113096c044413b8a1a160a08dc1a5023504e612281db04c616742498890825b10341054117885a2492077c257045103760cd85168023097400840d983ba24b2060c0ef12450276551892c812b21dc3d58794812704dc09d405182aa0362027c58d075900b60168a9708c61f4c1b88b1b082e2dbc06e891b165a16ac4908b7712ea1d543038525004a2e545bf8b5f16d100b6015892d028630b40168051124e247412d891b097611fc33f815b0806024c1a889290b1a16ec027409387c216ec40a40518286247461686f1124e248448d869103021f9c385402d805624b40a18c2d005a2e841d880dd031d00b6049891b0cfe2cec18a8aab012a00b42e4809d0c02198c2a1854701821e241b1821b00a21a4204ec5bb0911025659d831515561724301867f012a18042a38160812b16ec2444093955a0c5459d405188fa0252016c11702720b22015c921005a00ac5d183b100a22aac18a8b3b01ba2dbc1d08ad712e90146491891d03fa056c5d183b1025a024c1d08b5f15ae2db44ba8b3b124e096c028402d8056246c48e8099124d00ae48d83b100562a5c2318b3b01ba051459683b100562a5c2318b3b01ba24845bb802d09220274242414582d212444de848481ff25a4325409d96362d7c2d58b690a4a2dfc0128b9480572cb41d8802b0c0a05145d183a115ae027448d402b8056246a04ec3b1005a2ddc4908b5f16da2c6c5c18373173201f659a8025156d00ae1d8802b0b762e8c07f8143185a00ac2dd807d0de216fc2db868d0976027207fcaab062a2cec06e8b6f07422b5c4ba409d8f5214843cb8537020d01f65d183b1155a04b418a83a116762b5c5b789748057050c61686f100fa050c616887910c2064c2ea8adf10be13bc49487eb153e24ac04e8ba312460ec448e84e50aa224840a2807501fe116c09883a1055e06bc56b8197005a00ac0d0409d84c212cc49382590139068640e8b3a80fb050c616887909de24ac0a18c2d14fe21e4430885f0fd60684207804100f90686259896880fb249c12c807c8327050c616892703021bc434887e70da1063e1d0802d15ad060e43c86f110bd00b65b78974805700b40ac8265005505de18a87d282d32dbc5b586c882872c6c1b983710016247c5af8b6d0fde16944ba891b165a2cd455b8921004a050a0afc1311315050e0a18b98804b21340be85ef0049051e115827a828b002c3f78b5f16d9050e5bb8b8281bb002c5b787ee80a3249c18a8aab123a00fc19a805101b904b600587ef16be2db2093ca4910d1047621585c70f81046e099891d124207f4262411192320cc4035410f8d222492035c919007e01aa082c86f0dd100ee48c803f0b4d00ce490807104120d5c01d84cd0066099a07fc20103fa19c206bc91d031e035a077c5bb05f9035e48e820911cd03560b58052819f247401f840705f503164958239133502ee3d98146816f096c0ad8088816724b42b389d915b502be20c8926813b103c020807c8137247401f89e4810b24b438a811a8107246c43a8374810308ac133407f93ce0ff201ac093124207fc0cd856100e2115419a82310ed200ec01a8266806700cc075403581de00d4075407d924e0cac1f34059867e1e5a028c463152a))) (q (ReplayFast.packedGroup 6 0x248407d889916ee2e8459685bb0cfa355c6958c8f030214d4111866d124a30b443b886f125233e406d86010c061b84016869f0d2e292402c8927124203ec44c891b01b61a5c34f820103022494016822319f224a429a886f10ee21ec6168045125a16ec06e8b7708aa2e846ab8d2b191e0cac158812d0026008c18b8ad301fe015c0a38a9708da0c3449d82670066070c0b08b5f024a021c55581d1098a06dc123821f038206ec5b48ad7128e31ec5bf81df05e21a9c557859b142e1ffc61a80f70606326c6848caf08d2123c641807280b332dc0a58059140e27ba0a5ca9702c2093410d8ad703be052c390831b18f614043da85330a8e1a9c2cd8afd0ca22b0455587ff193619346578177146a2dfc4f38aaf02da184a0a5c91b030224940168c2d02c2093410d8ad703be32dc49388990d2e1a7c3708cf910de21dc022892d0b7603745bb84551a56323c63d81d50d4e0c6c2cd805718821ed4299853d0a8e1ffc55d88db0ca22b04555864d086e0cec0bb8b7f155e30d40a8814a847f07c468442118712127a0b6c93d1381054647d85ef02d903ee4908917123616ec17c80b30c0629240318023808a24b4059891b0b760be43018a490ffa19f43e3845509de21d44948ab510f6275402c820103022494493832b025a004c2368057140e1d2409780fb0b9e08fc4da840f0512099c0118087073208b453540fb84b20cac097829501f60a840a84183991e060a0a5cc4919f224a46ab8c8f0842052c64d8caf146a279c3098cfd0b4615f435183450d7101ee49e807a83e31844181405780d2015c08641d5866e0cac18d41838f4e052c64d417b991e203464d8c7b01ed052e16c81f0823b02440ea40d98d722aac17640b38c02170417c40958b7621dc277407b991e326c406864d18f60e72031c91709e21e8c0bd89ee808b2484493891b0cfa16ec06c804500f603644908927123619f42dd80450fc2041403187e10c0a230c18788df122e16ec33e800916261c7422c809500761a5c2ac821080c7018c2dd87e10305018e30285bb0cfa19b4492839f01650116195891b125603843858407047a04c422d89290fce0ea446083070b1a21d402280630e7501ee3f086051252230438782db0b1a21d437b873b04e6201403d40d98c0a04744908927123616ec17c800501b200ea08ec91b1242249c48b889901b316ec302867d0cea1a7c0a5866d107e230c38e80d90fc20414529826304a2235c3da859711b60c4206cc92b01c21c2c4848929023a0362097c231025d09f615882b507c508d6495815912f21fb420f40b38c0a02ca065c92b046a0ee41d440b98172032a131c71d04a21e420a5c60502950086010801f054902e62f780b884a3230c18788d7057d061649686050309093658d816882db278413c41198d0221c408c416b82d605b2125c4e90c3908ce33e860309d21872114c927066e141c499422390ea14d210cc929123616ec43a858d044618b20f1c91b163623ec17641d98caa161c30d41d58bea076203fcb7700fd05de58d818e81ff249412c82a101fd057e0bb821b12362c6c0c7834682a724a446886c71359053649487cb0f9d052632b821881b716ec1214041800a0164055824f0f4613c402088631242180c0fe83f709b214c418a408b86e606840ea87ef191e086c2d287fb0b361ffc32688210116348c68989e7146a32bc64d8afd1576036c57f82ff155600d454a40db8fe6057a055c6010b822c4a02cc05908be249a051cb7f00490166055814d0146181449686030c02039433f892701b614bc2a08a49020e1e8c0a48058829b05344934151853a0a7c2da414d815618043018a491242093c4f787a30a82052444c894881b7248448c8415164d028e0a989290156181449680e5029a24840518453069210cc21f843d0082080430086030cc625dc0988af504661ebc06d86f509e219fc0f1891b02a215ec25d8251112a09f426483fe82a7010410080ab0c02198c49080a3026213c433f8927080e05e448d8153144221d455984a711f21b1c26882288467010410080ab01ca181449080a3125a25dc229813115ea05344928929069210cc21e843f03c7249c203825902f2023c05a81cb093e0cbc1918293076a24dc1f7823311d2099a0a6c0ab0c06180452487a3023d028e055892b0c06180405185cf065205240a68263049a0bca051c0ab0cc6180c30080a3029a052442e824b0652098a051c0ab0c06180419480ab156600040f18605125a080402080a284c719fc131849d0426041a131c7a301b5078e05586030c0229243d1811e82a3246c04984bb10f21bd40a885bc80cb0194336415189de2184125815083bb0eec1894073992e32ac039415f96ee2dfc1a281dc82a309141314025955e00940ec413396ee04cc49040f7986a054203fc7f300fd0386495845b02bd028e48c832d1242122c05188f480cf246403380f701c105460f182e282672d7c45c83208157080433f80411236054437d814d0de21bdc2dd8925124e0ccc34f86970a5e14e4490833d01560cf40a886f1124a249c48d80410402053419985390a5e1a7c33f88110b761bdc01c837f04c20a9c284813305360d0c25b429b86fe246c2dd82610a121604494887501062b541848809027102ae496856508aa02ac496867f10220f1c490845502be173c13082a7149a) (q (ReplayFast.packedGroup 6 0x4ea036c0db03fa00345528af502560af2031c4550235016e002814f0c522494493891b0062046c1cf8062806300a44948005029e18a449380ff12362484388892b12be04c40368175124e24ac203802912520014388895f029e18a407f891b0b76248410e87df00621be442d8565050500c648d85bb0cfa207c0a789210fbe018c0148929124e001431480ff0e2224ac4af806d080e04c44928259062e1ee40f382f3010a21bc43082450b7a00c402d808b112607d40f984570892251a036c92b00f6114c036417581ca1814496816d88a6012c0b68af4810b218c34b869f057e021422d85650095037e0d780df02db07f406d4085925a2364042414f924e2264490414b927a052a08dc92d0c0a0c9a084c10912061a64061811b06f1052e641813981f6325c32680fd0271052601782a104e904e64108a3512d504ce64180ec825f031451a841d118a030a08dc441021f209408785631a11046667e810881db03ec64b864d01da208451a80dd159e0de469186990199045624b8822821f279c411410993ce345207ecc9d196103ee64d880c81db326c65840e783421fba06ecd550f89035e6aa87c8819b355424c40c59aae1f12061cd57093102e63c582410f1900f6203803c80af015c490408d92ba0232031c063124500b6016891c8167076448f40ad8266247a055c9d5124500460978926801b003400840a382d2063a045c92b075e069c30881cd00b501ee49680050e2a24ac002808512be2ac4036c92b080e0772031c67d0b7619b2025c20115e901164958365018900a60028063030a011448d88750b76249c01487cb0a5a067452e86f7124a0e7c1ea4029924e018c48d8005030a0114495802900da18043018a4912420efc09883688053249c4958005030a2484098836900c6001438881851256248422988d1124e101c48d85bb0dc600c443a867d0b1a05cc0228a5d021e0fcc03d87850dee00a43e383d5156608cc51881a904c20864153834900961ad203dc8d10b1a05d40d5884b021101b62dd867d11d9018e22f8926808b0114002871115b1011600280450b82170c03d87b9043a27f2022c0451232018c03686f70df22acc002891b0cfa163443a8863044a05cc34f869711a21c4408c821d0b9a134c2ee8ad513b61e64122813903b6202440c89390292097203dc92711322482022c925000a061403686fb0dee1be448d8875044a01ec49587cb0cfa163455988d1008901ee33e8927007e24841048131080e033c0bc8189124e101c49084530262082416487c702aa05642558af504a6127c0cf406d80f60014045806300d9022e48c87b9063501ee49580630f960fcc48d406d92420824002818508a604c44e9840f123619f443a83bf044a13bc3f380d704fe03a43e381b115ea16ba01ec921018602b401e882880c7249c04c891a80b326cc45386ea809308740598328808f245c3d18948800b246c0028099124d01160b9826480830cd401f80ec807701b4107400b80161fbc5af81d68047093419d817701450016022892d124e008c002802d81e224ac490870b03fa066c1b289090b8e094a002c91b000a21d429686f70b761f2c52e8ab30cfa1634468817304c90016022892d0076008c493891b030224941cf8cb7005a1b846168b2d1aae34ac647892919f224845bb8455113207f40cd8c410ff631ec2cd8005056e0ae41668011054e04ac0288415163606bc5af8aab028a2bfc03a82c103ae2da44ba851f19462dfc1a38a4901fa1ffc55d80950a5a01043dd87b50c9a2bf44378a970ca2326c6578a3513ce184c67e85a31956325c641893d15e6016405c4005804601144968927123600ec490819b03fa24a40c089250cfa001437b86f91566011c14385cf00e5011e37b86f9156624b4490845503362ad40f08011142e04ec21c82a70f862354524858f049500164938045125a00ec011891b006a2aac5968247124211540cd8929156a11bc23b8181124a00b4370889918821fec5bb8cf9073e32dc61685bb1aae34ac04a852d10de31ec0ea831b0b361eec3da865100822a5c002840f080e0fe41a78d0908722d7c21e8b6902162dfc19d815f03262aec5798afd00f50016490892d08aa066c02b8ab503c2074c237847703fa2494002802700c601bc0d982df01ce04541b78267008e06340c58049019a24da031c92103fa24b422a819b156a07840138057006a2aac596824708de11dc492839f196e1b846168d570022285c09d8b1b087204ac3e1843d008606dc07a817f070224ec31b82ef05ce02d418189371a12064459f808a80b3078c5764041873e01043d182270fea281c38d84d90b9e2acc15381ef0236004409d403b924e008c002891b124200ec06e8023124e246c49080050076245c2dd80fb10de018c37b86f915662c4c34f869700b1018e0118045125a248422a86a1124e001401d891b122e19f40318459063614cc05540fb8046011449689271236248422a86a1000a00ec0c08925122e16ec33e852d0df61bdc37c8ab3162611643d189490a5214cc565851f049e28c42e782a7029e07ba06ec9290b1a21d43e58929165218ea039c287098a2a245244059922e19f422c84f10f4625242ac85d711921c4a011c91b124e0114496802312562484070870b026224a43f388750b76297415d86f70591008e02289271236) (ReplayFast.packedGroup 6 0x1fec02c8085008a0024491892103362a740408481124e1b846208061185a050c3fd846f08ee2ddc695845503fa04bc5d18b5f03a200643f0871d084a26d43c6840f111622243cc87a30f422cb454b865100fa04b456b8b6915762dfc5718aaf127a0794001815502562c6c57a81af050a0bfc03a810912762a1c08e8cf903e2342463d871d0f1a32dc64180250065000e04280450012248c490819b153a02042408c4100c230b45d1812f124e2d7c0e880190fc226d4596807d15ae2aec370871d0f1a1e6444588890f4219445bb87a3152e04b45b48b7f155e24f40f281430ff62b8c213842501de230c0068cb708de11dc695845503fa04ec3078a61050e171c02f806f098a31ec279811d1a1204340928c83163633e417f802501fa28d4567800705de000c31981cf09f202ca003c803121a006c3268d1b1a3a0f1449d83c1104a0f2c085817d006e001c2b684950b6203e45554059925233dc40985f90f96163443a811d136a18ec03180db165a1c7c3fa840f111620cc2338027063602e454b85ed0eea1ee40a48c8f18f6086c2cd8ad715762bf44728a350036325c641893d00fe2c6c17f4035924a21e406d81ed09020182019c9a500532c2c00d4025992e323c3dc8a630e3a1f8464b877d191e2b9447180590db2255c35c86bf0e7e29d43b284fb0dc9006e5678d230d32200c486864d19fa04546878446803300244908085008a248c0cd8a9d010212044938b5f00c2003422a81fd18f602f400d8003004a346c68e893b079a0bd44268af502560062012c0850036050409f83190006002449180451242066c54e80810902249c00680bd19f231ec3708c4100c230b40a187fb0b362d7c65b8b771a5611540fe812f174600a4153812b06b6122c58d8af51556051410d8b6915ae2dfc18d81070f722a5c6478479004a031a014c92303362a742408061196e0c6c3dc80348037002449180451242066c54e8081010a1204493800d017a31ec5af806108aa006c68d8d1d079e210c42283cd1342073c00c815506b61f0c1bd8381070a10e407987a50519006e0048923008a24840cd8a9d010202142408927001a02f467c8c7b0dc231040308c2d02861fec2cd8b5f196e2ddc695845503fa04bc5d1831b0f72323c01a82a702560d6c028848b16362bd4555814504362da456b8b7f0052006c01b8103020e2a5c23c802501be3424203823d045100a649381c7155e031a00cccf9196e249c3708c41185a050c3fd859b17462ddc09781d1043e2b5c55d8afd10061934491800d1a56128c09d809716360c6c0ea87b90066323c55588e5028a28d45b4802916fe006467e41078636041c4f740c7847e037a01acc8f1246249c0068c7b0dc2310461681430ff6166c0cd8a9d1a5607f40978ba3094604ec01a85c71556342458d814504362b5c06f80ad165a2bfa05ec455033607f43e58875023a26d406d8287081e009c09d8a1702561f0c1428af5035e0e541cb838704ce127c10589e880c304e42db8060810300244908923033607f402281ed00f6056425180db10ea21e4323892902961c7414789270276025c02f817100ba13140f580bd018e04940b2849f04ea014c040414b88aa248c0cd81fd00f6128c55a41078d1a0b3c2578531020d0426177820507da0a7c08441019a3634741e083cb000e040209cc0610b7e2b0a08ec7cb0b1a234443a88d30d8e20044da871b100e1aea080c947078a0ab42d889ed05d20c9408040f18b1a21d412e4021825e091c0d280e717461294491819b153a34ac5af8b1b12ea2da457f8ad703be2aec2cd87ff0c9a2084062837901861a646918acf146a239457e820700420472020c24705d62aac13c82030081013e1de8694808b04e44958009124624840fe89270e1603c4022804f124a0b342e34135826a24d20a4cb1b02d104e6004892303362482097cb1b06e504b658d8168825334ac34c404f8fce0d24027892882371e641694019955e0062084c187078503fe68480de81e7052449240df985a03dc0a5407d96ee086c03e821e81b7056c0ae84ee81a324a43eb88bc811733dc47b4085924e2264490407b924605540d181ec80db0e3c13d40638f421a3c50c406190f21bc427b405b923616343e5817310ca0414344868f01e5016646187e1150a09c202ac91b0d561a2427f85e0809b321409c404b960e30d40bd8c490c9a10844108183025d00c652488d2805333e408489288013246c0048099124d002648d8005029e1ee4018831b0dee1be4559821d140a292400489210fbe173c153871110b6249c3148925005224a42b28059001a01cc09d40099236053c01889271256101c0148929000a1c444af821d0f720c6c52482a70dee1be4559885b0df6134c3d283b70c52249433e856500b2002449081fd001a04a4022813108a6266c0258565026205b2025cb3304a6072c0d3849f009a0a2c537802f10ae014a018c921000a053c3148925043a1ee438880291252246c2dd892701fe0964018811b04d2159402d860114922ce42968647028e012c4938029125200140a78629124a096448d8031043a016c3008a490a5a191c0a385bb0236159413480ff1242049403180df06560e7c09682d7052a090c14e829f040218e42368ad28097099c031805500da19f4332804b025609f40348ad30de60c34030805d01a2)))) (q (q (ReplayFast.packedGroup 6 0x1e8401586e1152e17b40b4821b15ae077c2cd8017080611c423d83df07ae051c62082891576070c57e8b5f061603ec557893d186a060c6418a35192e1644013856f02060bbc1548069121a04040d98157022a06f468481c5125e25f4691803f01ae2aac59683790672033467f804e802f24b458d837302d2086c56b8c2d0fc21c7404e8a8f096e0034647891b1a5604744da8cf91882206c4028abb165a342468e8afd05fe03b403f87bc802b249c38589208027001c48d8003125a0024491809f0026249400a87e1018209ac2814015924e1c2c4904013800624b400987e1124e1c2c49040138012248c04f80071236000c49689270656096449081fd0e161c7428184b70522003404e826b13ee2ac418280c1136a004402b840f004e0bea003c91b000624b4004892302b6230c0098003125a001c3f089210e16249a009c9290b1a21d438e80d10029001e001892d0e3a001c492802b185a0024491815b1a56057458d837312362e8c28184b7013a039432489b507e62ac4124840f19f2005c001892d0012248c0ad84b7136a103c38e809d1562248428180e5124a05644b681550566004c14489270022069c077832b001a25e402b806f0b520bea00bccb7002e003446b88051036249c6208c8f18f62cb468e8d090dc21fec3c6859b0f321e8c2f68a9705d60bfc10d807f15ae24f407b8132802f24844b6892b02ae04c40378234802b24b43ea8505151e00c2006c92d0e521f840cc40078012248c0ae815b123621e437884ef124e1c2c49040039236000c01480030df60024491892103362a74695845503fa0114097808517461bc437c8c2d124e31040a186e1073e1fec65b8007125233dc2fc87cb0b1a234443a863b0ad22cb441c822d001a0a9c00b81550256122c524833f02fe2bd40db81af1556023c24f8075048e2a1c10d8ad716362aec57f8ae3003609e4133803d00fe25943d28af118f6323c07f400d8032001c022892911a215a411687cb0012248c0018921124e003437c86f7033607f42518015084a2a1436b807304a50056004892300062484493800d094600642378477000e011449488d10ad208b443a87cb0b1a18ec41c8085102621f418c819b153a2cb42fc8cf7073e32dc3708c410de230b40a187fb0df62ddc6958455025e2e8c00a8131024a34243ba801d003e213402f806901220b340868b5f05d608dc541807916d2086c1db82e516fe2b5c54b8335155e2aec555893d15c6079458d80c9190a009200ec00912460114490819b153a000c37d8927000e24a400c847708de02143788cf70bf21f2c43a858d0c7620e44688569045a00540988d09024a204c43e8319165a0e7c65b86e1188230b40a187fb16ee34ac5d1849f003a000c0048921124e127c022800710261dd449488d10ad208b443a87cb0b1a18ec41c887d12462cb42fc8cf7073e32dc62086f1185a1bec20785cb051200fc1338aab046207dc12a8c7b058e323c010401d8a3604dc143871f059a08dc0578295049e1e4419a8a970f4a2aac0a480230676259463d815f134e166c163801c80531bc4492401b924e08c400d8254804b26942438028803b323c06f4015965a248c493839f196e1b846208c2d02861fec006819b153a34ac22a81fd025e2e8c2628af5036e06bc3c982cd002a2aac11b8d09048e086c56b8abb15c6009449389231746057411d8b1b05122bfc01789270dc22ddc00e8ac5038201fc5af8211127a29d414a81e50d720b545728c8f009900be24f801b134d00960bf80b5011e071405782950586269c14289650a361e9438f879080370b1414a4019808a001c49488750f96163431d88310012248c490819b153a2cb403188d10bf233dc0018927073e32dc3708c410de230b40a187fb0df21bdc695845503fa04bc0428ba303da0574227888b08ce20144038019008a002449080071252248c0cd8a9d0f9607f40f6844f1116000c493800d00f6128c0ae88750b1a18ec419806311a21bec22a8085024a05bc2e582a3093e0aa402f8069029a0f24166810d00b61c8c08d8a828033006c38e801880372c6c0d7879300ea2aac5af814515fe086c5b48347015a2aec571804b0f721c4402a876480332a1445540078012248c0018921124e0e7c65b86e118821bc461681430ff61be437d8b7703362a74695845503fa0114097808517462d7c019847708de006c4918927001a11540cd81fd10ea001c09d8a1702aa04ac02887c315ea127c00c401b99f2006c153815502560d6c02887c30916292419f8b1b15ea06bc24f8aab00ea05141e3821b16d22b5c5bf802504ce00dc01782890b5a224c1fc8d090f4a0c745788791037e323c2ff8aaf05a2182c22a819b18f6166c06f8b0f0a25006e4918927001a11540cd81fd094604ec04b805f00ba01bc2628007024a191c24f814704ce00dc0178289112605ac00d40338012248c0018921124e003437c86f7033607f4022807b029604ec3f08a8500e5009649382310456051c14a837b0586095200dc0bf00a500661cb806c800f249c491819b153a11540fe8287012e017c03784c50a360434092840f093e0a244be826702e208c41158113028e07a414c83ee80070024491892103362a740fe8045006a0024491892103362a7469581fd008a04bc0428ba30102120465b892718821b840308c2d0286) (q (ReplayFast.packedGroup 6 0x4c48b87a309e2283400b800b001e0abc08f40178406004c038891709e21e8c506800b08aa066c3fe863506820d5c1c18076802b24b43f0871d096e249c1f2878c80171bec005400f80e2245c007800b924e0cd4005803c8023246c48e8923000e004c48b87a309e200040168027141a156c2ac85570a6e00cc008892104060abc0388791067e0a9c493803f066a0c0401440138062245c34684f1000224a43e588d110ea163439d892910ea00043e589170f4628340b3825f029a222c0dc8865136a16dc00b40078002246c48b891909e21e8c50685590aae00cc34684eb1246001c016804a800f24846478c7b152a0584596812d034a039c5d1891b1232229461684a51556245c4b18b1b006a2b5c0ef87a30d1a13ac025801112460abc6208abb003e249c3708afd007232dc5bb802311fa29b464b80fd146a164400a8c8f18f62a540b08b2d025a06940738ba3123624644528c2d094a2aac48b8963163600d456b81df0f461a34275804b0022248c1578c411576007c49386e115fa00e448e8b77004623f45368c9701fa32dc51a859108aa066c0fe802b00021f2c46880f1055623ec2af8ae50e5e17dc0038d09080e0d2409880190b8e004a00accf9007624342fb82f5002a1cba019c031125a1f84461871d096e26d416e870c805b245c01983b7055e248200ac151045d004e00980148023245c27887a3123628342ad868d0a7e2b2c013891d003e230c38e80411242249c52a800f014e00b449084551246066c0fe82ab124e0ac400880570166099c24f81b7006e0354144402d82c61364295802c809724a4468800100560532024c58d010500f64938919003e245c101803f080a0d044ef8067014a0cc4133403b8232043c01d803d06f101163d189168083245c1108642807b030c01e80410ac6342447b4033918600043f0891709be09c43048328805b182c320402b922e1a3436a4001923a000448f802b000a248c0168926805f2334017402b922e00ac48c891f0066249c000802c8087248c2dd80aa800f24bc412803b06f2030c01e800700833494094403d9a4604a201dcd2b018900e62cd80fa806b028c36440138026249a019c049124500c643b8062805f1eac4388310804f009c48b402b9256007c18f891c802f1be43d18a4909ce09da000c001123d004e48e8407054200dc021801712f100060098001030a24a448e892101c2249a000c91f122e004c4968001076e2464491892b124200c449687150a0a230c37b86f914922a1401c84a10ec619ba000c91f124e0004490892901c2247200dc91b0d1a006a000c927002624b438a8921124624ac48b85050f7e1f5425b860b06522464015802f0002234c48d4031923a249c067815503fe2424394801f0f160cd43dc873d0472284c0358252805f2474098809a805702a448e80cf022225e2013c4af03f1004e009891d000a247a009c013123d006e2df8a2080272474490801b122e24ac01580e5123a24b4490845b124607f409881af15ea182c00f802f124e009c043849f0026246a00dc92901c2249a009c91d1256249c203871d00261bec00d40138faa16344698875122a247449081fd1256116c0988af50816244c009402f80de247449181fd1256056c04683db032a2382015c91d0056249c070892080570724494401f803e247a010c0211245001e003808a8053284c0754027925608f420383a8804b1aac013401f922e246c346892509761ea400f84f109620094492402791921d42012c91b012612ec43c81168043001448e401f922e139428e401d89fe1aaa00dc927047a295414b4019924204c40fe845315e9005e493823904ae0a4a00ac6110162099a004c47f0011002e48c8203014200ea004c351016d001e2b18a0e8007000c49680091746248c48d8b1b000e1f9c00a8c7b00362484493800d0a061c7425b82910c16027400c8c41023a2ac446f88d71a5626d467c840f100a205c40d8b2d1a3a04d4684800b124a30b425286e10ff6166c00b89250dc2310461680091746002c25287fb0b360a246478b7712460dcc001809f002201040e18b5f04360c2c5578ad7127a2c1c61a817b1906060c64b848f104203741bc80cd0d32348c5678b0b16120bd41778ae504f20b8406c4017996e1e343d187990f422a5c2f68016803731ec00a80070fce246c001892d00122e8c37d83dd124e31044da888b0036249c0048923124207f400380d30df600543f3891b000624b41378259032e249443c80c1122607b200dccb70e3a0274545878d11ae24943d187990f4200ac3708a970bda1fec2cd801680330f6c4414015800e1f9c00184b70012248c00a8929000624b448d871d124207f446080070fce19ac43a858d01a2244c3f380e50c1607b41ed88d2802b249c07089208027032c07a40079236000c4968013000e1c74001892d125223043ea88750b1a1cec09080150c16182404e8805024e16fc4ac4015925a1eb426e82170e662014407820d03de049a003c003125a1c744958013000624b4494891b0faa21d400380091246027417e8ab101ca182c304892103fa04c40da8af51492102c07482ca8027001c58d83731236000c49680091746248c0098cb7002a1f840068c8f0e3a140c25b809d01ca24845bb8ab111be235c0fe81ed18f6249c545878d05ee249461687a30f32) (ReplayFast.packedGroup 4 0x5413080110429005648b891f09e2000449487cd09ea054c2b94011803e001c1f48483122e247c278826d06aa0d4c51287a300222382009c9170f46009a008c0e50dbd003e48f88c3122e13c4305872503f60102004c007003e247c48e80051246003c0048926801f246c48f89290b1a000448b868d0f4613c4468861b141a059c0d6814c800f247c003891b124e003c30086030025003e0038917123616ec33f86750022019417c800f124e000427880470f461c4422c84a1076e00c425789f30176084c19b87b7004a04143f28a7300ea101448e400f800e246c493800f0c02180c009400f922e001c48d85bb0022000417c8921001e24a413482ae8027000400385bb149213bc4378095122e004433f84f10f461c4422c82f306520cdc3db87b3004a2474109857101c6010a007c917000e19fc00087cb1236006c2dd83bf0dee2acc33a80130002001c3e5891b05b6222c1df85bb020a245c33f802f00221e243c2800e8027004c48b80070cfe00bc00087cb002213c43d1871108b2234425087f10ea2084c3db86e90d55004e00087cb000e245c008867f0f461c44468813d0431004600380051239003e27885fb003a0122005c001122e24a44098aee800f2484008891d1246001c48b87a3000201c400a800700e2004448d891d1246))) (q (ReplayFast.packedGroup 2 0x1c440b3800a800b24740048005123d002649189211236247c004892d0e3a245c3d1891d124e00441018007066a00fc00f825b0b42230c278868d0ea20884506816703720a04155849f001e048a008c919123a248448d800f923e001448b868d001224b401089270f461c7400988c309e2029c0158523001e) (q (ReplayFast.packedGroup 1 0x140008922800b001c48d80991239000e001891c80030014004891f001a0002004c91d000e056c23f8917123e13c4002801f124e0224022891b0d1a) (ReplayFast.packedGroup 0 0x48f8003124e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008204000004040000400000000000000009000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008204000004040000400000000000000009000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008204000004040000400000000000000009000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 84, 87, 154, 174, 182, 206, 213, 219, 235, 250] 0x400080008204000004040000400000000000000009000000010100000000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
