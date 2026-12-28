import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x11562326a)) (leaf 0x1de2c4578ab)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1e23b4668ad))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15623c45883) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x14ce9228a)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10716d) (leaf 0x7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1c23746689d)) (.fork (leaf 0x1422744a81d) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13365f4bc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc217c2d857) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be35c4b857)) (.fork (leaf 0x1aa2d44a893) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1736df2a0)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21dc2b837) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3a473867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13a8c4)) (leaf 0x1622bc48831)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x15e6b5568)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e61d439833) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1822844f89d) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13ee76282)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2b3)) (leaf 0x1ba344668c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d239454869)) (.fork (leaf 0x1d62b45588b) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 28 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 44 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 49 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(start h 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11c63126e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c234466891)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x148860)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1be2844f88f) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x13866927e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e859) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1816fb2a8)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1021e42c839) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722a452889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x12be50278)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b617c2d81b) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x340580a012223846010) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x165ec4586)) (leaf 0x19a31461845)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14227448821) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x145e84506)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xf61bc3582b) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x17627c4d88b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c6384f)) (.fork (leaf 0x12622c41803) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2c45682d) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 30 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 51 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 42 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11862926c)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1e23bc738af))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2444688b) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x15069928c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1de1bc35867) (leaf 0x6704e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13f8ce)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c6a859)) (.fork (leaf 0x10f195) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x17a6ed2a4)) (leaf 0x1b232462889)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1de39c53867)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13b8c6)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b819) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba3646a895)) (.fork (leaf 0x16224447889) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1626bd296)) (leaf 0x1c632c61883)) (.fork (leaf 0x1e61ec39833) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d639c718a3)) (.fork (leaf 0x14227c48821) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14267d4f8)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda1ac3184b) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b62744d893) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 29 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 45 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 57 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 50 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 41 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x139842)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023c4778e9))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae35469893)) (.fork (leaf 0x19e2444788b) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x159eac292)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021c436831) (leaf 0x15222414809))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023846e8a1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x13b66f280)) (leaf 0x1822e45b839)) (.fork (leaf 0xe619c31823) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1422644b889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1568fc)) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15e2b45588b) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12fe5827a)) (leaf 0x17a2d459835)) (.fork (leaf 0xc21742d81d) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b235c63857)) (.fork (leaf 0x1a626c49883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x16c6d129c)) (leaf 0x1ca35462845)) (.fork (leaf 0x1ea1d439835) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x14968b288)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac2582b) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1422744d895) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be33c6384f)) (.fork (leaf 0x19224444809) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 48 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 43 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116e2626c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3946686d))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1962ac45883) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14685c)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe21bc3384f) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744a81d) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1346614c0)) (leaf 0x17e2dc59837)) (.fork (leaf 0xfe17c2d857) (leaf 0x3e83f07c0f51c83505a074))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x176ee62a2)) (leaf 0x1a232463889)) (.fork (leaf 0xee1cc33837) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x125e44274)) (leaf 0x1622b448831)) (.fork (leaf 0xc21642b819) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e635c69893)) (.fork (leaf 0x11018f) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1616bb296)) (leaf 0x1c631461883)) (.fork (leaf 0x1e61dc39833) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1c22844f899) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14167b284)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe21a433829) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f636c698cb)) (.fork (leaf 0x17627c4e89b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2bb)) (leaf 0x1da374668c5)) (.fork (leaf 0x1021f43a86d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63b47586b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 29 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 33 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 50 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 41 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(start h 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11e635270)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233448851)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1576a7290)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10c16f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1181df)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x13a66d280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be3746d89b)) (.fork (leaf 0x10d197) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x184f022aa)) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1d22e454889) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x12de54278)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2981b) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a625449883) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1696cb29a)) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21d439835) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1c629451883) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1448d8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61ac3184b) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3446784f)) (.fork (leaf 0x18624c41803) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1da2f45688d) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 31 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 60 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 35 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(inc h 52 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11a62d26e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e234467891)) (.fork (leaf 0x19a2344580d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x152e9e28e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x13766727e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646a859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17def42a6)) (leaf 0x1d236464889)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15229c52889) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x129e4c276)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61742d81b) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1a224446889) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x164ec2298)) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x102145) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1c22844e899) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x144e82286)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1762744d81b) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1d638c6586b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 30 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 51 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 42 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x12263d272)) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b635469853)) (.fork (leaf 0x15e27c4788b) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x14a864)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61d439853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e639c728e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x141852)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x10b139) (leaf 0x1be36c698cb)) (.fork (leaf 0x1722644a889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1578fe)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x13e84c)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x16a2644a893) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x16fed829e)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21dc39867) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14585a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43582d) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13a26c4681d) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be33c4784f)) (.fork (leaf 0x11e23445883) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13683c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fa3b4728ad))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15626c45883) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x14d69328a)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe21bc3584f) (leaf 0x4e01c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1422744681d) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x133e604be)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2b81f) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee35c4b857)) (.fork (leaf 0x16a2744c895) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x151872)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe1dc39837) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x125643274)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b635c69853)) (.fork (leaf 0x19e2bc4780f) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x15eeb656a)) (leaf 0x19631461883)) (.fork (leaf 0x1e61ec3b873) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d6394718a3)) (.fork (leaf 0x14227c4e821) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x142854)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2744d893) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2b7)) (leaf 0x1da374688cd)) (.fork (leaf 0x102a03) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 44 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 37 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 33 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 49 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(start h 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1388c0)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xbe15c23817) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e234466891)) (.fork (leaf 0x19a2744680d) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1566a5290)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10116f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x140850)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10218428821) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1101d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x15587a)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722c454889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x12ce52278)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xb614c2581b) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13625449883) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x168eca29a)) (leaf 0x1ca31461845)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15629451883) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x146685508)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3446788f)) (.fork (leaf 0x18622c41803) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2b45288d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 52 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 42 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13783e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1ae1642b847) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344678c9)) (.fork (leaf 0x19a2744688b) (leaf 0x1f63cc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14785e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x72064))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x136e6627e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x16e2644b893) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x153876)) (leaf 0x1b234464889)) (.fork (leaf 0x1ee1dc33857) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x128e4a276)) (leaf 0x1762d459893)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1f63cc71873))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3646a895)) (.fork (leaf 0x14224446889) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14c868)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1e61cc31833) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e639c718c3)) (.fork (leaf 0x1c22844f821) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x142e7e4fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xf61b43584b) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c6585b)) (.fork (leaf 0x1b62744d88b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc3783f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d62ec5582b) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(inc h 34 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 41 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x12163b272)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19e27c4888f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x15aeae292)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1d439863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x13be70280)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31823) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x104139) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x188f0a2ac)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1f61ec3986b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2b45582b) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x130e5a27a)) (leaf 0x16a2cc52835)) (.fork (leaf 0xba16c2a81d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1b235c4b857)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14f86e)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x149e8c288)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d61ac2582b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x17a2744d895) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x19e31c4784f)) (.fork (leaf 0x19226444809) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 32 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 48 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 36 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 43 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11762744c)) (leaf 0x1de2fc588af)) (.fork (leaf 0xee17c2c857) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x14f69728c)) (leaf 0x1822f45689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x5d03a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x134e624c2)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a815) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x152874)) (leaf 0x1d232463889)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x126e46274)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e636c69893)) (.fork (leaf 0x12223c46889) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x161ebc296)) (leaf 0x1a631c61883)) (.fork (leaf 0xf61cc29833) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1822844f891) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x141e7c4f6)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b634c6585b)) (.fork (leaf 0x13e2744d81b) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2bf)) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 29 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 45 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 50 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 41 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(start h 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11f637270)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de33c5786f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ae354698c3)) (.fork (leaf 0x13e2444788b) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x149862)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021c437831) (leaf 0x12222408809))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13ae6e280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x117197) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x185703604)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13d8ca)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1b616c2581b) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235c69857)) (.fork (leaf 0x1a625c49883) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x14e86c)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1d439835) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1662ac51883) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x148e8a288)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19e32c4784f)) (.fork (leaf 0x13224444809) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 60 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 43 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11b62f26e)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xbe15c29817) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2744888d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x153ea028e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1be36c6785f)) (.fork (leaf 0x14227c4d897) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4b893) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x154878)) (leaf 0x19e334658c3)) (.fork (leaf 0x10c177) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d22a453889) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13c848)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1a228448889) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1656c3584)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1822844e891) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x145683504)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1ac3182b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x17627c4d893) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1be344678c7)) (.fork (leaf 0x20220438861) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 30 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 51 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 42 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x12363f272)) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b855) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e635469893)) (.fork (leaf 0x13e23c4580f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x15deb4294)) (leaf 0x118a2f)) (.fork (leaf 0x1e61d439863) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4e899) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13de74282)) (leaf 0x1722d454839)) (.fork (leaf 0xee1bc33847) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1722844c889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x18c7112ae)) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x132e5e27c)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1be35c63857)) (.fork (leaf 0x16a2744a893) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x150870)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21dc39837) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ca29451825) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x14c69128a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x5))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17a2844e895) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x15623445883) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e2c4578ab) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 32 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 49 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 40 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 37 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 44 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x115623444)) (leaf 0x1622bc5582f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4728cd))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19623c45883) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x14ce92522)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21bc35867) (leaf 0x87))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17a2844e88d) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x133e6027c)) (leaf 0x16a2944a835)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1aa25449815) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x173ee02a0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x124e42274)) (leaf 0x1e22c457831)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4780f) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15eeb6294)) (leaf 0x18e31461883)) (.fork (leaf 0xf61dc39853) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1c22844f89d) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13f677282)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be36c6585b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2b5)) (leaf 0x1a23346288d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762bc558a3) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 28 7 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 44 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 49 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 40 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(start h 2 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x138840)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae15c29817) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c234466851)) (.fork (leaf 0x15a2744680d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1488e0)) (leaf 0x1822fc5789f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be2844f81f) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1386694d0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x181efc2a8)) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d22a452889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x12c651278)) (leaf 0x1762dc59833)) (.fork (leaf 0xf616c2984b) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12e25449883) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14d86a)) (leaf 0x1ca354628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x146685286)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1b627c4d88b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de37c688cf)) (.fork (leaf 0x14622c41803) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1622b44682d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(prev h 38 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 42 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x118e2a26c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xb215c23817) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344678c9)) (.fork (leaf 0x15a2744688b) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x150e9a28c)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x6a054))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x13666527e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17aeee2a4)) (leaf 0x1d232462889)) (.fork (leaf 0xee19c2b837) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x128649276)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b235462895)) (.fork (leaf 0x1a224447889) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1626bd578)) (leaf 0x1c634c61883)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1d639c71863)) (.fork (leaf 0x1822844f821) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x142e7e284)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d61b435863) (leaf 0x1f63cc5d87b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1762744d88b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 29 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 45 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 38 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 57 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 50 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 41 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1398c2)) (leaf 0x1622bc56831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b6354698c3)) (.fork (leaf 0x15e27c4888f) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x15a6ad292)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x19222424809))) (.fork (.fork (leaf 0x10ca17) (leaf 0x202384688a1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13b66f4dc)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f63746d89b)) (.fork (leaf 0x1722644b889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1887092ac)) (leaf 0x1d636c678cb)) (.fork (leaf 0xf61cc3583b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13065927a)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3646b857)) (.fork (leaf 0x1a62cc49883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x16ced229c)) (leaf 0x19e324638c3)) (.fork (leaf 0xf21d42a835) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14968b514)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023f460881))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17a2844e89b) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de33c6384f)) (.fork (leaf 0x15226444809) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 48 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 39 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 36 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 53 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 43 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11762726c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3b4668ad))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c2344678cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1468dc)) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe1bc35867) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744681d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x134e6227c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10e1f5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1776e72a2)) (leaf 0x1b232463889)) (.fork (leaf 0xee1cc2b837) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x126645274)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc718d3))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c698c3)) (.fork (leaf 0x11318f) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1616bb574)) (leaf 0x19631c61883)) (.fork (leaf 0x1e61ec39863) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4c821) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x141e7c284)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf61bc3686b) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2bd)) (leaf 0x1da3346288d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762bc5582b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 29 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 33 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 50 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 41 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(start h 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x11ee36270)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee15c23817) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10f18d) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x157ea8290)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021c43786d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x2023846f8dd)) (.fork (leaf 0x1be27c4b81f) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13a66d4d8)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31843) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be3746d85b)) (.fork (leaf 0x114197) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1857032aa)) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d239c728c9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x13d84a)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16625c49883) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1696cb594)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1d439855) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea394628a5)) (.fork (leaf 0x15629c51883) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x148689288)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd618c2582b) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233c4784f)) (.fork (leaf 0x18628c41803) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1da2f45682d) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 47 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 39 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(prev h 52 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 43 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11ae2e26e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c2344668c9)) (.fork (leaf 0x15a2744888d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x15369f28e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde19c2782f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1376674cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e6f52a6)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x106a0b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1622a453889) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x12a64d276)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe16c2981b) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1aa3144a855)) (.fork (leaf 0x16228448889) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1656c3298)) (leaf 0x1ca324628c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x103145) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1422744c821) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x145683286)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d61b43584b) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1b62744d81b) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2022043e861) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 30 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 38 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 58 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x122e3e272)) (leaf 0x1822c457891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e6354698c3)) (.fork (leaf 0x19e27c4788b) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x15d6b3294)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ce394718c3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1418d2)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ce19c31847) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1b22644a889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x18bf102ae)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762b45588b) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13e8cc)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c63897)) (.fork (leaf 0x1aa2644a893) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1706d929e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21dc39857) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14be9028a)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x2023c460881))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2744d81d) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1622bc558a7) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 49 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 44 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1368bc)) (leaf 0x1622bc5388f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394668ad))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19626c45883) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x14d693524)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x4f01e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2544681d) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13466127c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2744c895) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1518f2)) (leaf 0x19231c62889)) (.fork (leaf 0xee1cc33857) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ca2b452825) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x125643484)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642b849) (leaf 0x1f63dc798b3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e635c698c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14b866)) (leaf 0x1a631461883)) (.fork (leaf 0x1e61dc39863) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d639471863)) (.fork (leaf 0x1822844f899) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1428d4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13e2744d88b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2b9)) (leaf 0x1ba3446688d)) (.fork (leaf 0x104a07) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 44 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 33 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(start h 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x11de34270)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xee17c2b817) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e234466851)) (.fork (leaf 0x19a2b44680d) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x156ea6290)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x108a0f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1408d0)) (leaf 0x1722dc5a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023e47b8f5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be3746d8d3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1558fa)) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1d22c454889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x12d653278)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b616c2984b) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16625449883) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x168eca592)) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21d439855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d2394628a5)) (.fork (leaf 0x16629451883) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x144858)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x17627c4d81b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be3446784f)) (.fork (leaf 0x14624c41803) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2b45282d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 31 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 52 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1378be)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xee1642b817) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1478de)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1ac2782f) (leaf 0x79072))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x136e664ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1538f6)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x12964b276)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba35462855)) (.fork (leaf 0x16224446889) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x14c8e8)) (leaf 0x19a324628c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844e899) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1438d6)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf61b43582b) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12681c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 38 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x121e3c272)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635469893)) (.fork (leaf 0x19e2bc4888f) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x15b6af292)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d639c728e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13be704de)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1c61cc35863) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x108139) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x15787e)) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1d239c54869)) (.fork (leaf 0x1762b4558a3) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13165b27a)) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ae34c63857)) (.fork (leaf 0x13a2644a893) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14f8ee)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ea1d42a835) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x149e8c516)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ba2744d895) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1922a444809) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 32 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 48 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 36 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x117e2826c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xbe1642b817) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2444688b) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x14fe9828c)) (leaf 0x17a2d45689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x6604c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13f84e)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1528f4)) (leaf 0x1a232462889)) (.fork (leaf 0xfe1dc33857) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x13b846)) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc698b3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea35469895)) (.fork (leaf 0x14224447889) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x161ebc576)) (leaf 0x1a632c61883)) (.fork (leaf 0x1e61ec39853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d639c718c3)) (.fork (leaf 0x1c22844f891) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14267d284)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf61b435863) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1762744d893) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x63e)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1d62bc5582b) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 29 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 45 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 50 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(finish h)⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11fe38270)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x114a27))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15e2444788b) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1498e2)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021c436851) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10813f) (leaf 0x2023846f8d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13ae6e4da)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba36c6589b)) (.fork (leaf 0x13225c4a889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x15687c)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d239c72869)) (.fork (leaf 0x1762bc568ab) (leaf 0x1328b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12f65727a)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16626c49883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x14e8ec)) (leaf 0x1ca33462845)) (.fork (leaf 0xea1cc2a835) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c62cc51883) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x148e8a512)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be33c6388f)) (.fork (leaf 0x15224444809) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13583a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 39 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 43 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11be3026e)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xae14c23817) (leaf 0x1de3ac5786f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1a233464851)) (.fork (leaf 0x19a2b44888d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1546a128e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1bc2782f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14227c4b88f) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x137e684ce)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23646a859)) (.fork (leaf 0x1ae27c4b893) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1548f8)) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021e43b839) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1622a452889) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x13c8c8)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a22c448889) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x165ec4298)) (leaf 0x1ca334628c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1c22844e891) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x145e84286)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1d61bc35863) (leaf 0x110a1f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b627c4d893) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1a233c6388f)) (.fork (leaf 0x20220438841) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(prev h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 51 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 42 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13a844)) (leaf 0x1e22c457891)) (.fork (leaf 0xb215c2a849) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b635c698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x15e6b5294)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e61d439853) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce39471863)) (.fork (leaf 0x14227c4e891) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13e675282)) (leaf 0x1722d44c839)) (.fork (leaf 0xee1bc33827) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1b22844c889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x18ff1862e)) (leaf 0x1a23346588d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1d239464869)) (.fork (leaf 0x1762b45582b) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x13365f27c)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1aa2744a893) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1508f0)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21dc33857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2b4548a5) (leaf 0xff5f73ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x14c691520)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10216d) (leaf 0x85))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1ba2844e895) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x13623c45883) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1622bc5588f) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 49 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 40 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 44 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcae2ac832787aa0f4c0da43259a2629840cf8a6486470f241e381b4864346fc8e74289851240f218ec28920750c3e1449038861b0a2481b430b851240d2126c24d1ea10c1e1268f4e860b09347a64303849a3d2a17fc24d1e91095612a8f4285f709547a042f584aa3cfa179c2551e790bbe12a8f3a84bf097c79242ed84be3c8a170c25f1e410b7612f8f1e859b097c78e42cb80163c52164c27f1d790b1e13f8eba858b09fc75c42c384fe3ada160c2611d3509ce1398e8a857f09cc744427984f239f2141c2791cf5096e736828304b6397a15ec2831cb50aee6818646857333fc314418399fa060a04fccfd013d018e6808062808b33f402242b7904e36cc41242b1879e06d2156c78b10490aa6688850d06e20e6a153c82b0efe1fd2151c74d0e9e348a14ecd1512d22eac5b9429b92d22eac4cd405d80ba06d214cc1e30d0228dc33a4293a09e4144145c98506e63442144d031000240ca143c8a3114a229c45481d3050328845128d22828f342c18f8795112d00c668381410062051a13dcd090fea36a43f9426f982a2e8a131ce931d2a0276346809d1a2502de35280b71a15097e78c81e51e35095679b87971e71094e7938d631e51093e7a98f55038f071c3da8d08849b3d140f48f4681df03bc68641239e0a3c0c76b8d5d1db1033677681231ddd002e0058eff1dda3bbc098800b04fa09fc77f80cd1d5a3af4767800b04fe098477f80cd1e023b947738ed71db23b2c75d82871d5504c67608d591d8503367778eed1d46352c752400b8512033413f8ebf04fa3ac413d8ea104e63a44098824f04a6095412f824d001647348e58e208017002c717424d849a38f212fc2631c8d095612f8e5484a70954732424f849e39d2098c26f1d05033613f827d04c209cc13c8ed31daa3b047618ebd1d5a3abc7518ea51d3a3a2c73e813104b6094c72e8e5f1cb239340668e4a826339b47338e6902620a02144c27f04fa09847748eeb1dae3b641428ecf1d7a3abc143ce9b1d26350c74a42859db23b5c7608d531d850a0e1418e4903b2392a141c2531c990a063928d0684ff3acc0f38eb484fb098413d8e9e84c309f413f826104b6094c7378e711cd2397472f8e591c9a032c725427f84f239fa13ec2731d1909ee13d827904de3a0213dc2731d1d09e673b80031cf109ce74281e31d0d09be12782611ce5093e12a824f1cc5095612f82551ca5097e131825f1c89098e131826f2396472470f426f801638b2131c24d1c750986127825b1cc1093e12a824f1ca1095612f82551c85097e12f82612392471c70e4261801638aa12fc24d1c71096e12782531c9d093e12a824f1c81095612a825b238e471470d425b801638a212ac24d1c6d094e1278e3f04a609548e191c11c2d09560058e2484a70934719424f849e094c8e291c31c31094e0058e26849f38d4126cd011c61002e67e8e22801300246d3800a845f00246d2800a841700246d1800a83f700246d0800a83f300246cd800a800f00246c3800a800b0014699800683d30014698800683cf0014697800680070014696800680030004695800283cb0004694800283c70004693800283b30004692800283a7340c67f8d1e83a3340467e8d1c837733fc6818d1a836b33f46808d188367002c67980088363339400541af986e002a0d6cc33001506ae597800a8353266400341a7932e001a0d2c995000d06864c98006833f26440034195931e001a0c9c98d000d06464c58006831f2624003418d930e001a0c5c94d000506264a48002830f1e9c003417d8f4a001a0bbc7a3000d05ce3d0800682e31e7c003416f8f3a001a0b6c79b000d059e3cc800682cb1dbc00141618eda000a0aec76b0005056e3b3800282971d9400141498ec6000a0a2c6c1000d04fe35f8006827b1aec003413b8d72001a09cc6b7000d04de35a8006826b1acc00341338d62001a097c6af000d04b63398002825719bc00141298cd6000a093c6690005049633380028237199400141118cc6000a087c65f000d043632e80068217196c00341098cb2001a083c657000d041632980068203194400340ff8c9e001a07ec64d000d03ae302800281cf180400140df8bfa000a066c5fb0005032e2fc80028193001c2fb8004818f001c2fa8004818b001c2f980048187001c2f880048183001c2f78004817f001c2f68004817b000c2f580008177000c2f480008173000c2f380008153000c2f28000814f000c2f180008147000c2f08000812f175400440958ba60022043c5d1001102162e680088107172400440818a5a002203fc52b001101f61bd800480f70ddc0024079869a000203bc347000101d619d800880e70ce40044071866e0022037c335001101b60d9800480d706bc0024069835a0012030c1ab000901760b9800080b705bc000405581960012029c0c70009013e0628004809b030c002404b817a0012023c085000100f6041800080770204000403980e6001201ac071000900ce0378004806301b4002402f80d60012016c035000100ae0198000805300b4000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3f6a2c6d0e7152243a22c2cfd911623f6a2c0c8410446074c00281d08aff405c18b90148aef3f9c7f48fd91fb63f346c28fc48aeb429450890a68ae72a646914571912a342a28cc519184e3442299c3490a66074a2afca8d1512348a1a2c3451a2d0fde68681c505c60b5a0dec517037a13da1b3c61713a10c7e3dc87c103750c5e6868317063e342c49b8d0685a33434175844e8597343417582d1058f092412381b485830fdc68b42858f2a207213fc1c5089d09f6684818105f207b2130c1d90c15097e3e687c5037506060c083671a11095668789a117ee2762129ca37146606ea126cbf7168e13aa090d0a5076e429a066cadf1c062b6a005c2530abe093412a82731e6a097c16382c10016098413e827f1e2a3c0c78b8ec1050a03347618ec11e0a3c0c7498e9501ea1bc468240cd9d363abc0668ec31d823c147818ea31d4a048438e8d06819b3af47558ebb1da23b940668efa85830b0476582cb02463b82163c2cb02460b1c7728efd00163c5a2afc24f1ebd094e7b98f710abe3d841298f628abf09cc79882fb060e0bb61278f5c84e70bb42af82c51dfa09cc1638ee68abf3c4c1628ef71dda3bbc7888f051abe3c0a162c2731dc63b84142827984b63b1a139c25b05823b3212dc2c50abe15c413982790aae096a2b8c2631d31157e2a48ea88aaf155c6838e690c86399a2abce6700be39a22aad023000e40922a9d05d000a417a2a8d06b137a41b22a7c54f1a0e445c24d91148a9f445420091168a9b343c68a916f181245b22a5d18f09aa4632117d1af045e46c2164d1b7001246e2163c2c11da20b242a4827d1d590b06163854b04c60b022a5c5491d55098e74982631a0a026c74a424f849e3432148c2911a15152675180b51d49151e7818f050ec21d6c0e94545a13e42c485990a5214e42646c8908e8a8727a44f08ba28a830244044453f8c261c4229ecd0f13562be430a89d08a77343c3108af9079114e61b48385069d14de30d87f68a6b1e2c411453392ce2762298ca191a4514be68889fb140a18d429681d3142a348a296ca13142e074a295cbf917d114865fc8b748a3b1b1c309860a8a2b1e5c05a88930521144e68384d10a231b1436381ba8a1b26845fb8be88a172844687435b9a2230741ad850b12fe1412285c4c513f514161ad81ba8a07208427984fb821e074a27ccd1516e637bc5ba44f594be344a279c81d02da2082278c92f0f1e20721e5d0e721d210ec54f8d1285630f2c15844eb97ca377c5f644e98abe345a270c42f00f610d226ccb43168a06ea26bc7f11a11071e0e38d0c89ab15c468b44d19a0e1ccc09984cf8e7e074a265c7171a09132614f817f04d9131e1158088898b26c44db81ba8987036406e81b4896f12d425981b4895b13e427d8d208957287c51481d2894f344c5328def14cd04ce683873302661cba252ca611a25128e5b78d148943309440e449f8eba1d7c691449d975a2ea45d38bab03a61d5c3ac8d22893345545d79156892f2a6c55081d28923099c69f826a891b343418c81b906a512265868b191a45017e02f86451a210f462c583d0890b26940dd447797662ec46914473a32a165c8cb446b904a36bc411446796a22d3c0dd446587ae0f34365843c88c7269c4e844618692274a1cfc39f1a21117e7c68fa288bb3f641528fda88b71eb41ad44579b621ce222aca691a25114e092815b0375113e1688d0c88932e746f98ba0888b1de43b844279436109a097c12f02721cd2221d17d03f645fa1c0c91707023434220cd7f05a10df609b837c887f343418883aa887b267c571443ba1ce111487444278e862cd2212c3bd0ab9108e1de855e816f1b2c68340b5816a02dc683441fa186434a0c4c1890375107689081f92245106e60e8bee881b4664206441592da3452209c4a90ab110466ca8560881f227c685420b8416468a206c20b234110265d48ba71a45100659284971a210ff64d489d087f324bc49d83ab1a150fde2b18d7d0ab10fc61f8873487e7343c0d081a7139d0b4e68682d31af60b3a1f8cdaf0e6d0fbe4b78d1487db34243f881710fdd067e09e819f03a5059e0b38d0887d71e040e943e98ade0f9e116855e833f343c0cf81a5139d0f8e2b7855e878b328c1e2419f827a067a1f0c82d10490f7641688311a450f4611685648793343c4e88df7139d082e8ce820b233d0ece1d98d0682cf059c0b687ec87772be43658b2107750f163ca8894877726a456f43b38e5e3704398438f871e34121d7c6d10e210eae6868241059d0ea63d98bee874f1b2c58d8ade8747343448b83a1846a0b421ccc81d1bb2207a1c9ca0b141a348a1c7c7111b821c3a1c0cd0d122e0d5a1bfcd090fde37643f6419f833e074a1bec1a903a50dee1698d0c86f3373c1bc43418682344a1bccd0f0ef206ec4ce895f13a10b3e1678d0c86ef34441b98d8b073d0dd666b89a917cd0dce1d18d1086cf1e1c68a42d985b234321b2c55d1a2d0d864ae89d086bf34243108bfb0fdd0d7668682e5046a0b521adc79110390d5e11382d886a70b646c082d286a3110c21f81d0869b27fc6f98a028697341404c82e502310d265078a0903a50d1e38a8d04868b16242ac433f95160cfa1a1c3d907b606d21a0c32514ca0cfe54781d2867b1c64682433b904e37544104339829e05440e843379b06221219ac58b0ab1) (ReplayFast.packedGroup 6 0x2c040fc84268113078c06c808f047e0222280c83904361602199ccdf0c910cc6199833089ff149c28041a38b36068a15ac5c70569019e2e3806686b3171427f43218b8a0d620c2c5c5030905ae2e2816a80931714024425b84b6189a141c25b1de60a0c2968f0a859b096c16683211de9110e221854a8c3318642a5466ba2a24582334d15322bd199e8a8915e8ccb44dc8a24663a26e450a330d105061d197e87290f68cbb438c87b465ba1ca43d232cd0e321e9195e86190d48cab428485a4653a14642d2328d0a3216d193e182908a85134004144464da0060a22325cfd71fd5191e7ea8fea8c8b3f5c7f646319f563efa316cfad1f81002e0058f9a8c53002c7cc46279de60b3212dc62704b63b22313cec51dbd08be8d3822e860f469411742fba34e46aa176d1a52355035e06b8f82857b035c7c0400b81ae002c7c24273857a3daa06bc62705da0c1c17d80d704e63cca313c2bd1edd188e15e8f6c845f46a4117420ba336082a2a5d18b0a9516768c4859c888745ac2214619a2d2110a18ed1670639153e8b2831c861f444c187430da2220c3220ed10f083a153c88d441d883a449a2bfd0930aa70a4c83e4305a09a0c12181d04b06050bd682482f48aa341141794293861615442a990430526414a2a9c55320c115462a8906e8513404c14442dda0220b72161d00f0585155680582be8617155c1858555201215fc80c45558aaa409a2abcff30a9b3f742a4cfc70a7f3ec4298cfa10a5f3e2c17fcf7705df093c7b242cd9e120a0a127c52d049e0bfc1778f2b1e0e0b32127c24f1ead14b677883219d8a3b6a131ce5904c50b2672b8262845f0c84164822f23690b2616491bc86430c84296822f236514b616491ba8887110c8bd854d22e5110e2219182863b0c748bc854d22e10c762219180861f0c3c2a7911e861f1074895430d861a153c88e430d883a44a2182c305061a0a4c82d430d8aa641a2182c55120ed0c0e181830505264162182c55320cd0c0e2a8907485eb0bd4181829320ad0c0e2a9906485eb154483942f385e60bd4149905485eb154c83142f38aa241c2144c28905e615fc81042f38aaa40ba16ec31d05ba15fc80f42dd8aaa40b2161c30f058615fc80e42c38aaa40aa15fc30d057e15fc80d42bf8aaa40a215ec2bd060a035c79782f4857b093c7ad428385060c0c17982dd1e590a0e1278f5884c70b0c2a48263057e0a0c15e85568937188c0218d048803100424d8d068657228c68888a711522294297897903a618d44ff852d0a610ba617282e305d214fc68441cd9a2e161c19541979a2e162c195417583ca07340cb81748ae7439c87483cb0ae5184600089af12fe255229ccd0d038a0b4229bcd130d0e2a5c5324535905614d228ec1e3011a0222263c0010a711286684882f0a6d02b60f180cf015a022202bc05700b2017c2508d1083b3076428e444583ca111224fc1e30162022224ec1e3098d0dbe5d38ba9093e12721b6c1e5039606640ba426f86da0da41b7826f1a210a9e1538d08828f0c4c0a34329862e0ca21ebcd1707ae0cd21abcd0d05ca0d5a14dc0050535183641c821b1e0a3c0c3a587450b02057c682454181ca078c05783bf046615022b0cadd1b922b9216acd0d089e35c416a455d9a2e15846cc855c8ac7345c2b18d810ab904be0978d068c17158468b45598ab2345a304c5631a2d181e44e8d0a8c0b226468546039136342a300c8971a1517fe00389408bfb1fdc68444038806344a2fdc00112a907ee0fd8c3a8bf32dc468a45f793f6344208cc1191a0917d63888d048be71c4c68245f194ce344a2f7ca631a2506763cb8d0103390d3e000834e8bdb299468945eb83f22cd22f4c9d91a1d179e4eb8d0e869b0d3468845e593fe34422f1c1e502e910162028d12880f101c689440b8816344a2f0c1e90f55177e0f180888227044c682411d823a341208ac1151a09045e08b8d04806f076401b41f583ea34220f7c1ef1a1107ae0f58d0883e307c468441f383e634222eec1e50ee10a5614a8d0a852f0a5c685439d873a34422edcb731a2917665ba8d148baf1fcc68445d58fea34222e9c9cf1a1d17463f78d088b9f2ddc68a45cd93a2343a1d2c3a51a21172e1cd8d108013002467745c996da34520a1c1431a0d05060a08d068ab7156c68b45c385aa343216bc2d71a190d4e1a98d0c8b831cd468345bf83c619d22dcc7391a0d16d63978d068b5f1cdc68345998e66341a170c0090bb10b1668487b317f61fca13ccd15180e135425140438086343c3138d0881af0b8406b8f0d1e1e3c147818123058a035c78681231e063c1478787451a0e3bbc7798edd04f23b040778ec2858b34140ab8d071dda3bcc76e827902633b043748ec281af16641628eef1dda04c41628eed0b5e166406b82791dbe3b14161854904c60afc1418557057a395c69b8e588b5f0b1477685991a0a3b6476e80d704f104c676b8edd026209e206bcec101ae3b0a2d6c22706260b6a0f6c1ed1a1116ae1c2838b036916a656d8df915c1027e682809d013d169e7c388331f11168e41582ac89e70cec279882f03a5168654b8a9d1a45167e5f58dfb17c5155e2ab8e6a858b0b1477b454b8a96464a2cec54b232116661628ef884c7098c74b45498a923a9a2cacd1312da2c1c530459393a6343a2c8d175183245da2c7cfd91156))) (q (ReplayFast.packedGroup 6 0xb521f3cd170b160f9a406cf050e8a3c0a3becd13218e10ec3be480b83021e1413648099a1a073c402c31105ad200e48785d08fbf45543ef91569003343418980d30b851fee13182c905de169c22f47f795e61b5456e47f58132026c25247f381260a8413647f1a12242cc3f7d09920f2420a3f6d0af20f215fa3f5c6011bc615c20d7c8a70d2e18120d6c1ad035e2e823f4c0e105ca16dc16a47e588022c6c2e5462997ee2fb2005c2c90c521fa47ba87e70fca002a3f4c2bd00151f9e10c8f608ee744b45a9912e85933c9c0c08f2884c7343c13187731a0a1894164474f8e9e343a23fd10b22121e9c23f8d0e8f4f1e9c68247e584e6035a3f0c6df0d3a16fa3accd0d01a60c643ac43cf8dc618e41e743e58b4e3d8a1efc3e507be04523efcbc1177e074a3edc47b08fa3482240c48108dd1c8668680d30e411f662008b170871055e78281571e05064e0c98ba08faf11d423740e381c6038456e47d58dbe1b8c0dd4723998a1c8a162cd09105e1ecc162403f80b200fc01b47d38b8203fc2da46919a2a343c0e9869112d2069c2f447d19a0a1cfc30e86f30f9736d42f947c98e821d0c69146f38de634123e3cd070e7a1a5c2dc47c39b6e11523dfcd0703a618d426847bd9a223074320825f0d591eee683873d0d2e170227bc50f09ed1ede68785e70bd218943d681ec8f6b34144878621071d1ebe5fd83a885a734340e7831905a51eb66048d148f573424603878506fd1ea66888c1d0c8217da0cac593032a17321b5c36b069d1e9e5848d0e8f4b341c35183b2814b20ac3c5881e81170294045419383262e623a4c7490e8e348a3d1cd0d05d607141bd47a1a17e1cb686890df0e591e7e687834903a625a42f4479d875a0742399cd0d06221cca3cdc82b03a51e6634e825e8f0f45248ac477f9fb222d47ed477da1960a0e86d90ec84b71a742b8412384b6048c14147758086188408a47738592010c1314771a10642623b7cf87108e3e2201cc1190072045210ccf8704323e223b6d0e708a243a23b5c78b1742061c4124769a27a45223b3c8b903a51cc639885d68e770a143ca873a8ecb3e1c4208f888ec73ebc7db417d9a161e24412817d081d1d8614584388ebf342c3c4860702fa20923aecfd911723f6a24bd0e7092e43a21c4c40f028a04ec2f643839a161e24207817d103d0bc622a813d09490a9e17882eb1a122fec153423387120e0c0da4231846208cc0da47599a1a0bac0dc837a8eaf3e1c41c8f888e9f40fc1f7904088ff442423f910a8e9b1e5460b82850e770404412472d8cbe189c33091010cc60c34396473791461cda39cc6411a0d1afe3c18bad0b91095668588a50d7d058e687896d04a9057e7828f0302be058c0e847379152348a39ad0df21e1043e0878105104d022e04585de8a07030c05f81050a051cce0e782ce87570c4c1d541078ba2041c2ea42c5858a1cc66e684d68e5f305c142472d8cce44d4392872ba27e1ca68a6915a8e4b18642a7820b0b3a0bb420683068e431c84686472398360022390c2eb09191c7e4be895f168617ea38ec8a703a51c661898d068e2f1eb43d881ba8e2b3edc7e647139a2218dc60e85e48e23343c1a481d312d20952387cd071646341c35186410b691c2e6828d0f0c3a164c36b810d1b6a132a381c4a302ee173a37fcd0d059e35b42e146fd8c3e164c08784d68df3343c5fb86f792da1bd62e681090bd11bce30e873f09951bc668a8bf7166e1b3a377cd070e7a1a642e046ed9a2e08d4375c56f0ab51b9e689896d190e1292372cd0f0c42301c2e646e19a0a2c143108d050d16243c2fa46dd8f661f3c1688d088db3344c34486928daf043408485f28da7341439e8685068d1b3e68a86750d2119de33b8d0a8d93162c68546c395da2bf420446c1852a359414b46bf8f1a181a11ec24104791af668b858b05811aee68b858b07d11ae668b84d5045a13a235bc6970e7a1cea35acc2505091ace30a82608d6302d405985b48d5f04cc2cc810d0ce91ab62fb85e5031e140a355c697115e18022ffc13f028a17fa1e7c61704c106660bd81990bc5036e1e780db09391aa60bd81b70bc51a9e0f483508d4b344c3408c870d27344c4b685c68d2334542e785d912d21e0c0e9468f95d62bdc204468d96762cf40dd468392be17ea299c5331a1d19de34b88a70cdf103c6eb86028c232cec308423d81c219ba0bac23d02e919d65d58bad03a5027604e8d048c23258c30846739a2e15bc11d84e887d30fa468b4245848a090c0da4671896212bc0da41eb83d635ac0f64215842208540e8466f86220bac0dc82da893b02c4046849c8cdb342417c817b03d911fe23f8b071a2519264be85fa8c4f43c4879843b21b6431486545c79a262bbc25241179a0a04746a081168b8b432486e459ba19243622c0d0a921790a4e14990948aff41fc84a4551a0fe426a15fc2bf0aa115562aa85508aaf3f7c7fa45539fbe3fea2a6c4271f91152e7d98fc88a933ecc7e742ff85fe3e8a127c24f1efd14fe7b38f7e8a63093c7bc452f9ece3de2185c2f30afe42aa179c2930aa6425a149c293057e0bcc185904685270a4c84042bf8a5e0afc2ab900c8a5f14b42a68ff68a5b149c2a48fe08a4f109c29f8fca884f109c2988fb4884f0bfc2978fa485ff0bbc17f8f8e85df093c1778f7a849f0b341278f68847f) (q (ReplayFast.packedGroup 6 0x249614585ca923b1e5460b8b989233341c351891d06de1024588885c910f341c3c688871231247668389210e8216e248dc09904c918f64b58590820304042fe41d9815207621cfc63d0c760e7a48cc4cf0b71245e68682e501c2113a142c92f0509239609c88e491f703840768d050d8e341a477cd0d01da0b4a0ecc31f03b123a67ec82ab1fb5215e26a82648c9734342278d5505ad191632586451fb23f6c7e88fc51b0a3f0a2f9c5b3096e156209cc5f3027217d2355c24110011a9e6838eed0262048a332d0a5214e289c687440b8d9e345433a84d51ba2321c2ed829d12de074c353840a8cc72e0c68584090cea2e24355430f861e199217ac30f0cc50b0e16182f484e709cc7ca474f81ae3e5a332c8570cc90c1642b914086070c0c3a78305211921ee1819088907f0c0c843430da2060c32374c0f111d115ce21d8d13092e20fc41d85728d9b03bc3668d06860303bc3748d0685fb0bf46848301122e34121bbc37710f50e6e2248d1117422e74614828b073517e606085f891db136447748c9802a23b240cc0bb11911ec62438401092a241c683471f960a23ea1e7c7b1079d06be0d78d0a81a3030440c403f81a200fa11ec9a70e3d06de2db823c833306dc0cc434b9a0a11d41a546c7935a1b1a44dc89b1a1919e642786790d2a16fa308ca330c2124462dd84d509d10d561f78cfd06a914fe164853e92130c5c1a9490795e61b2c570490588120dbc485834692070c5c18987eb8fd6342a480cbfb032923fe4b68bf70b9923f668b84b70ab523ee34588f88bcf18742f348f992da321c53548f792da343a47ad101061923ce320881c91e32d4c2ad45f98bf23452477c1bb04be1e3c42688e291db19c41b548eb9a1e2fec31085cc91d303cc0da48e78c42343a472c19503a5047e070811e8bf319d43c185f891c71dec2ee46c78c721b1a470c19303a5237668888dd0f51237e68b85b709d123764be87bc91b720bc41148d9862e1bfa458c8b11a29123e247846e91af039407481b491ab25b437248d389b213aa311c6230cc5234683d908285ff0bbc17f845f04323dd242cd0ed083b216487e841c919f102427c46c18d82342a027c04f00aa09a2466cd05068e36a4265479b905e1e6a0acc021003e3c14781815f02b234144068d069183230c56e8af31181232e4d98b1b15b5142e852850b214d232626c89630bf5231e68885751a1d23168528d91214d0ed61d883b51a41142e28583b51a21230e51c83bd1a2523061de8d12890b26ac24248bf9a2e156c6cb860a8bcb344458d86410bc916ee2dd8d0c917b341c58d85b4916f2c6c5798ae68c07180c6e986048d931a5c364489f8da219f4427889e916706fc0e181b491631e145fc84a2809b0994026826a915f342c7e1858f11573f347f148039a12188440147a19a0a3b643d0472b8a9e215c39545458a8a1fc2433cb1b1a0d1b6e36d886691530f0c2b2c56f0ac9228e415878910490f161e28d0a914328fc52181ba913f290c35085be913b3f647ed85851176348a2bbcfe90aee3f0c7e6489b85ae354416748998cea2e821f8c3f11a0d2256682890f112900de07480368c2718fc3d8861304c1225e3bf875d03a522566828af90c4217ca449caf315b907de0bd81f6909703942ef42219fb2212c7ed421d843a088469045df815e177a448cb1f161e1022446c857227d22260598432910b1a1c0e941438282353c0a1487f83021722219c4351b1210ca1f7c3ef1a1d1d864c0876090f321e468a487d974637545ce409d816610d204dc09b013921ee1cf83730a320a2c5cc48798bf2373c2e74875954219d414fc003089a07420bcc179053e1242435c9810bf521a60bd82f904c9219e57c8adc90cb26943414863982e1ebe4d487ae90c317a437a81a503a5217e68b82410669088e1dc80e1090e1f5a10dcf871f12086c11181d0899f1cf4267406983da01a40f7485d9a0e16646dd85ae90b72be456f406b84ca01ac13441558c8216620a9c15302aa34823e1cd090f0a2fe42e846739a2e1f0c25a8673096d1f0e68b856f0c16182411c83228ce70c8c33947a182460b340ab8eec8ee734544af82788e5b15bc201472583d2074a2c8cd130f8617ba23fc59108fe1dcc85990c1215a1e82330c59108fe1dcc396464f8b221c92311c47f0cc1107623f841c85930b2431145558e9e155217ac74f05e90c0e3a78302857b1d3c327427385920af2131c2c904e5093e13182c9049d035e16480d685e70b243a7826305e50afe131874f05920afa149c26305921d3c149454d8592098c2a645278592098c293430b84c60b243a7830b217914c613182c90a6114b613182c90a5a3fd217fc2c904c60bfa177c2c904c60bba166c2c904c60b32091c2c904c6048a213c2c904c6109c7e74631801618c2316c00b0c5918662c8861888871644221431d8b220c722a7c5910a9d19963b986648cc71dcc331430d88fe0c32187c47f220e0c3a42cc7732265215e3b991348337066c2f143579a1a0c4c1ab48559a1a0b5c6ad82d88d8f1b1c3e686b290a707540eb81b490a311747f348199a0e030c31984d089433424250861b105e2062425c8bf117a074a423c1d30cea25e45cf48299a120bac0e281ec903701f40e845fd9a1217f440ccdcf09ad20566888641184a17da409cfd9055e3f6a408cd0d05ca) (ReplayFast.packedGroup 6 0x13942738c1709ee145c6888b37079a156468683f711de0c441038d071a161aa465286e914a20d3c06186350516190c4964a518cea2e8c22489790f1a074a46ec4c511b9293e68b85870ab129360bd85e294970f341604a49846e345426f84e31a1e2c144b686eb0949291e3c684488dd7345c1e186ea9483079c0e944458f26111246ecd110c822c8c09988dc93d32334265862503d90b7e16f8d0c8f2307943c889e90dd10a4e149858088cb2c6c2324a3d94721b345718b1b07a6235c68346b393521f343594a21944206ea278c64109e128ee36a86150be928d60d48191173d28be53a89ec85bf0b7c18482d693d32e64145834e928b28ac5898ae28b3b10ec862426f85162e7c6eb826e88e70c9c263440d8b3a103217fc2ff1bfe11ca483ca17037511ce5798a2b0d962c5c57142ff94562c5c48340ef93d203bc17f4289928a11cc144447f928a11cc23f47fb93d203bc3fd466188e61982327c4730c9d16064a285808caf251432b441f928a107a127c0ef049d0afe4f480ef057d0a4e07789e90525153607789e90a99149e07789e90a4d14c607785308a5b03bc4f4852c85df03bc177412381de048a22fc9e908bd109e4f480ef084d18c64f48630801727a40058fab1f81082e239820a881b11cc2064a2d928a42fa514c9e91f51289e4f48fa6944b25148604a23960a1b9a510c4670f262e6250ccca3166e260c5d14a178c7224a250ac78b175a26ea38ec8a50e390c2e59187a885e727a44a280ef05e61604316830a82cb11747e1415b82b605942514a139a2e0b0411c832694233f947d7854a8f5b1eb40f74a0d97ee343a503c64102661ab2502cb1b13662b7a2a9c5530585280e3cb881c94032fe44e249fd935227f24ffcd0716360552170c49305c127f65778561118615624fdc61f03a527e64b689aa8c5b423c462909088e711cc8ca8ca5232d11ce2398d0a8aef27a47d4862c867b3f4c2bb42af868e36ac19e42ab855e0aac0e849f78b0e329448e49ed9a2628ac57985ec93d33e7411b8f9e90a3342c7e28fd110a108de11b8d0c93cb0ee468b85b70d7526d6446914c935f26bc4da81ba93c70d4420249dd9a2a2eac2e749d98f6627121dfc5570aa9022605883bf0111184e36a89b50c2521e668a8bab10f1275e21b8d4d087127560c781a710f9274e686831301da1bfa16dc313038a0bac06985b305b527460c881a910f9273e7828f030eaa1d4c6914723963e1c8a3d0c1bb114217ea166c0ef1a0e3bb440682ee826303bc16687a081df3b04761813101de341a0d0c18d034221f2211c58b0845273657782530ac125460598950939720fc84e49ad9a262c1434584f4934f269c4d681ba87d3162c1de856f06ca367c1f449c99a2a2fdc2e749c7879a0f9a2f7cd1309ea380c2f742cd859a048c4068eee9357344c5778454879f26ac1e749c597d637fc5f449c1982e2cdc5f449bf8b6e245a1b6c67106d926ee5cf8df5174126e60c084a293631e0427c427f9a1a0b8c686823504fd268e3cb89288e4b113454d87248d6718fc36a86b293370b0c7f18ff8933322b42f049399a1a08d42db864a91971f54465474f885e364c21842b58efa1072159c22710a9028605082b505650b7641c881e85871d3c16142898e9e19147e982891fce0af47fe865505ba107c41f8659213a188c8588667218224e432745558e9e15524cbc74f05b919363a7864c932b1d3c14442f38e9e0bca149c74f05250c2e3a7830a916f1b2c45b49938d962be457347258e4a07423d6c7ad1a1d26460708d04931f343418882ce931b344458d86ac9317343411a82e50c95262668685b30e65261e685892f0f2a1a5c3f543c1878228e468949859a0a2c1431085f48a8b427c2a24977817a02e4320892891c72d14471497584760f54057851c92e7163486b47639fce15dc2c7876291b7162c3c98d0a8ebf04f45298a5110c118de31b88da8e6734344048d510e6505f6685817d1b7e1d7a424cf8710923e22387c70f125e341a4b8ca5514a6128a4b7c7ad1a1d259e5cc8e0b1735209e85290a702421e7228cc827104a017c28c85ca92cb18dc417882092c32bbc68743418682344a4adc00503a50a466858313052e0184148495981a6341a4abc69f0b69221617e831705ad0d06442834092ab18e4142463d9a262a2c31e495392f62e8a4a8c3130521253e589843c929b1f3c3d98d0d0c960b8c68444aba14a12ac853494b862e0d724a4c0b3091610ba3a7d00705fa401206bc74f01ae251c7be40d781ae3e524a3cf871f1235dc7ba4945a17642e41e08a391a250a663688298928734543c2896d1277172470584a28ea324bc49d8d0c82c31d2c3a881d2825704ac0b081ba8067342402182f903e900be019802f03e925066ff8ae0927f26a459b8c1717ee2fba49ecd1706461baa0e4c1c9007d085e10b82131a4124ee0768d069273433c8ad90df229a24de87888f5111908667b1853f1a123e447c982191eea14ba499cd0d01c20bac220cd0d08820dea449c253112524c61de88c31126344a004cc9f00110eae1d58d0c925b32942c38b989257257412985fa9253097c40e49278c820a12445c41d110f43b4877858d21ae166a169cd0d05ca130c22741019a12186c08040b78602204416980b71a091756684882b0f021752321c88b110d017e321805f1a0d)))) (q (q (ReplayFast.packedGroup 6 0x1cec137882503a61f7429b87bb024a13e212ec7950e762cdc13788250752074c3ee8cc50a6e233a092cb1f0811041e27184e70c96341c16b8097062e343468b84df182e141c28b83091a2222fc4d98381163613542b685691a2a1eec6908bf9166e07e45f7826f198a1efc20489b0820334541478175087e345c0308d0909be139c2718c1717f204043d986430baa22fc26a8125147228dc5198559166e32942c381bd0752262c65f8cc50f2a09bc0838ba0824b345c27184df117e15bc26a80611a121ecc5fc8643051e305c5fc8af3166e0ea465f8cc50bc5041e0e9836f0d0e0492080c0611a122fe41478d0d087e2bcc68b84df099a139427384e3182e13dc28b8d11166e184445f84d50ade09bc1c08bef197e331408085e314721564652832d14a21a1c12e836f099e13e468387790c960ba412941019a12040430d810704c217f43bc810b037619fc38d45e384de17b434386750bc517b6137825d0bda0dbc09f85e387d613e21c0cbdf0f821ee41298893116e23bc683428f9352343a12ec8e70e3505d668b822d1a2a05d40308d090702138c26f83d70f6610fc5798d1709ce305c5fc825d05fa243448a82d70c960c5c1478d0705820f344988ae3198a2f5c58787950812178c412425d89c6137c45f84d500c234245fc83810f66345c35e83e9079a24c45eb825c8bc71f7427c417582ea0e0627184df07ae10fc57980611a12139c60b8bd917c22f745e589b31a22145c3ca872305fa0e04486891505ae192c18b8d071a2a20942f187dd15c2224427c472380c2343427184df17962f845ec8d17117e217c26a8d9504ba345221fc43f1a29190e684882f0c36135a21fc0611a12342c68b8d0d0482138c26f83d70c862fe457984e7087e0bf448689150c96341c35e88bf079a135456e8ae3198a2f5c58784090b9e25b4687443f80c234246858d171a1a090427184df07ae190c3d98bf915e61af445f83e9079a135456e8bd704bb17542508d171a1a09041eb826f1a1e074c343869282eb345c686824115e6137c27384e30a2e10fc4048d110d7a22fc1e6825d02ea28f2321c9a91a1d178e23486bc80c3018468b84e304fd0eae36583ab1a0d0e266eb85e280c3138c68b80611a1a3554321406180c220ec3668d151a0e28cc51b8d171472137c2718c17166e1af41608ca50b0e06f428b8d1116360cb42f18341062e190a0dec587194a341c3ca825f125e27dc5d081930ed61c8c39d81d30f762ae455d8b0f17de2fd433140618d9a345c0308af309c606f46888a531a1a341c6aa8642837b345c2718d0d037a355432141bd80c2341c27284df099a138c0de883b125e2bcc3668a491a1a34542738b370f2a345c60b8235117e13542b788dd14b237fc5ef8bc915c61cec142882504de1c9c1c4817091bb345c6868235117e15bc26a82e305ae09dc6878bf712da241c34989b911b9292668684e3046e29246aa83f69493138c11b84df1a0e22fc26a84e5099a06f441d892f1a2a2cdc3ca8d17182e15bc52c8bdf17921cec412826f02e21a1c52441719a2a074c33a817109f12966366806115e62b744d48d0e9077137c2718d0b107628e435e483b9076342c68b84e31a1a09046aa83f68fdb3dd43f6483b9a161b3468b806115e6345426f84cd09ca138c683858b14a6344459b8d0d10be09041de860b107626a4687483b91822b8c5ef8cbf198a2f2458784d51a1a09040de8d1507ee0c5c524868714b219d4204863310760cea52ccd150b9e25b46874a539366293e58d8ae294931a4c6874a238bc60d02030c06109c609fc68b47138a96155a281c5030e25238e3e2878f11c5258e1638558925b1be437847ed8a621fb2324c96316861922483c68b1445237604d826c80c301841e68d169083237468841a98352173a226d0e7089a43a241ccbf713422fba354c2391499018668a8b3700c2137c26684e509ce138c60b8d17058213043548d0d01da03c407982e3046a341c1fb83170d7a342c652891d0f2a0a2c0c98ba10c0e15c41a78bad026a06d40e9817b0e9a18cc3d9881f108207ca3f6c45f07ca03ba3c8d091210a42643f646a989c6345c10786439a1a08d41fb45fb960a0d240b145e38186031c52843418f761efa14fd0e721d21db414f8496865b03040628a5084df34544b589dc840f258c4bf85fa834718f41a0418b85e219d2096c8391082074a030c23709be138c03084d5117d04961578d0e80c308dc68a84df09c6018451c812d024a2cdc0d18d0d01da341c27184df147215642728c1707ee0c5c35e8d0b194a24743ca87910316241a0d1c4e309be345c0308a39024a08dc2ac812d1a1a03b468385171a22345459b82370d9a137c27284e3182e0fdc18882071a161aa465286e900020d3c145826f125a28845d5863b0c85067606380c5099e16e46d887ba824b08dc2ac85871a2d018668b83cd00c1021e7ec82ab1fb5018668a8a49024a294c5278b3709c6137c11b8c170ab2018468680ed1a0e1af46858927194a067448e406189c608dc26f8559010e29243458a53149e026c2738d111a1a0fdc07682e30d7a131c374817b00c2178a0cec97f04bd0186136807100c20ca40ce81a30659295e683863d142a0d0452ac4cf01a218cc6de85b8949f345c11b84df09c60f345274a5389c6137c11b8a490d0e345c3668d15099a) (q (ReplayFast.packedGroup 6 0x7b40f7866d13720204193858b12210a2676c8f0305111ee668a896d15de1b9c643888312e226aa3c8cc170b76343c4d486431a291dae36888928ec3432c86d4759909e1f82392cd0d01a60d5a057c0af085d095e3c68bad0f0622942f0424b8496095c274426784ce3584134471388be3ee2330c45f0a95197e243848b1a22249c683464fa1ce43a43b68544833b1a5c0ce4577a10a42622a2caa10e49141612f85048993280c14a448da1b611fe8568a2d21950eb685283ad214d0b0e4b689c8857f1a1c5508a6a85431cec30d4081812e305c040426d810e001444b418b9a1209b468b818b1a0a2bcc68682e3037208d468789a9054216ec10782d685432b742b08d070d9a1232136cd1703161dac6878d151ec6098c06b857714523b5c0988219144e3ef43228ff1132a343411a8d0905c616ec2f19187198a32fc6ff8f7521f23414579914721ae305c8b1849917ee2fa43e7844f0c961b346838eed15c620345298b0f0fda10048488fb9067a3ff44cb830304da0ef486289071f5e152489c854508ba3f8c7fc82c310f6427432887f1083e2894867866121be28b432f87910c46155433385570c9e149c8ad8f890eae45342b9893684db34142dd8d091a1a0b8c11a8c171bfe178c5fb8be90f9e113c36682d70c961f143e6896d1fe2331465f8af3057e162c35d86b9120e1a4c4fc89c91372026c33f826d0992097c150892b10ea1d8215fcf6304c6035c2bb8a291dae04c410c8a271f7a19144ca8d051a0e20346848eed0fda3ee419e8ffd132e0c0c8488317046a178c7ba8c170eb23fe4161887b213a19443f88a250cae3f0c685896d0932461c2dd8d05228e435c8b191390cc228b43c8855508fe342c3ca8fc31a0a203476b89f7194a2e845d38663113a1f443b28faf057d11fe48884e9139215bc5d38907113a11fa2a2cf6304c6035c2bb8a29026208645138fbd0c8a26547dc833d1ffa265c181909121ae342c7e187590a963fe438982c30aaa21ec8428791213a15145168651144a107c33047139ec6155c296889d1f0e210c7c4447f9f5e1c4a213cf871f12086c0f3812c85133d8c13180d7145204c410c8a271f7a0cf47fe8997107e42742bb8645132a0af432a841f21ae3424144847f0eda113484c821b2106109c4cd4081810201cc2918329066214a23b5cc171a1e26a43218d148eb33f0c4578fcd14211ca67fc82c28e4f117c7dc8fcc8e470da4217471b81660a420c5c18b1a1a16dc68b418b8316345a031c05f00c5190e59b86288b0315ec2b484e8831734343218d0905c608d442a83171a0a16b468386cb0bc60f345798c170316343468482e3046a215418b85ad1a0e1b2c2f183cd182e1e542c089a91a1d16066878d150c5225b456280d10f7619d44e485811741062e685858b1a2a1ae468789a917ee18a44b68ac50b9e2794068818a8c871f3c60b85e3138a34545fb8d0e8c371dac47045ed8cce2234394864e8bc72cdc68a45dd966e14322eac61d0b2516b668682e3127116765a9850d1a29160665289108a6f433486d88870b3a43b219ac96d17ee0cd228bcd15190e1bc2239c4730369050e05981428a0f034c17285ac89ef2bbc4d48ae689e734544b68bf7190e128a272d07905e503e66838d11108219045918956816f345c0308d0509c6343405b8d0901f2145c3ac8d111a0e258413f843f81c20c0452940f99a1a345c26f84e301f2135411a88be81f3343468b823501f10e064968d1481f303e427184e71a1a018468280b71a120bac4b0844f11360c5c26f88bf1a2e305c2b78d15166e0e04178896d1a1d0e0668789a912da038c4e48bdf0e7619d207cc0611a0a02dc6848d0d05d6345c26f84cd09ce138c60b8d0b048224cc22082db11360374683831710be162c0cb83bd01f2343c4fe8bdf17922f5c684817b149a345413781f30f2e1b640968824866b1e0c5bc42718afe160207ccd0902f62934336827101f209b20c6c95d10d505d60c8818d08a902de05b8b371a2902de60b80b70f5e343a05bcd0d1a2e018468284e709c602dc11a889a816f02dc26a8d0d1a2e137c2718235117d02de6868d17046a05d45ee80611a0a139c2718d0d0632341c28b8d111636245c05b8ae315de343a0bacd0d1a2e08d4271817509be22fc6858d1700c23414273898b0ade0e04683417597ae2f245ef8d0d1a2e09041898d07062e305c68a826f066a05d21f6cd0d046a245a1d4c84d109e06ea1c0cbd7179209bc68a8cc5197e0c5c5ef8c1702ea1e544128831105a16844fc8d0e866b345c1f48d0f15de25b417841a993522fba037c2cf00de113a080cdd31041018608086cd09c6018468484e71a2e0e8c26f8c171a1a08d445f8d1509aa15bc5fc8af30da21b543d981bd094213640d48acf15962fba0d4cd1503521a1c3498d0e8353074c4b581a908a90c2618980ed059d0ba64a88d0a851f0cb451142618f1e177212ecd090c422fec1f641bd9a121ecc5fc85d482eb168c0e9863309e504961e68334820f25b427a41019a2e040411a8d0c820305d421f8d1700c2342426f84e709c6305c08082fd121a24543258107024a28e451b8a330ab2345459b81bc824b139c27182fd05ae0c5c60b890d122a041c3d988a30c96345c57984df117e13542b78d1517f2097468a8bf9182e1ecc4518d07122a24345798bd90f2a) (ReplayFast.packedGroup 6 0xb8c57789a915ca2c4c2b08d0706520c0437c896d168613642e680eb0ed61a8408d8d050f7e0ae4315833305760e0c19f84a70ade045c1ef81530af2158a477c9a91a1a18a41ac8b430f9e097c1a9876b05d63412473c1bf04511aa64598352825b3e1c0968f888317343417185b70d52062a1b5c3d906d506760ce8d0686db091c009836c91c7269405e892a8ed7028c3b5464d9a1a08d44df43038c9a0c0a470c99506050af632682bc85f7265415e420b84160bea176c20b05d9195e512865691bb289486848cf944a433a139c2731451035e06b8a2891933ffc4cb48b79f26289a2cbcca50b2e342a2f9c9e91a0910962128d068a330adc28c45239ab6148a232caf908c90a8e2f98d16845308a415145818b02345a144c2891a2d081e59d8206909b28ec68243ab86020eaa16dc24105b50c2e1858d1087d30fa468b44238846345a20acd0f12de10541e446ab8d5634320ecc0a303b117e606285f8903302a440c4391937a0e420bcca3702f11df642688e28a6f241c68942af855e3412067c0cf12e9060e0c081828577017c15d412b8a6e1df2075c0eb02551556686823505c6113c35485550dd11f86686823505c6156429183db07b21ee22aac4691191119e2338554815b0234056415f9e0a3c0c3f0815e914b13542ca8d148bd70dbc2f584088a5b14b42aa45539fc6154a420cd07018629523fbcd1517ee25b425147d395de1d6658b889c8567343417182b28e83341c3518ca30f7617043e9867513762e8c3c6897b099d19ee07381ba8b7f3434171823505ad13de58b84f68aaf089c4e9454d84be0d4c350890288bf117c2a445158a96109c22f44779a1a0c4c12086fe88cf153422e855686af2414682418d9a1e001c60b818d1a12178c23b418d8bc634246868c17000e343c23389a915de345c0c683570b7614544d48b17113a1b7c12f87f11a29145668380d3046a1b743f88d1488ef345c68685b708ee03844d4818d0eb2342c6518795123a26ec5418d1515de202432186f90cea1b7412f8ad90cf608dc2df44779a2e34343a08d071a0a345c1e689a9162e1b2c4c98cc5197e11dc685858b0482244468a89e50a291d6668b85b71352038412086dd10811d0e68685b711491d0668a88090f9e16b223bcd0719461e5449786a3032611dc2e0463d962e1f5444e435795ca15845f18a7f14fa341c3e7891d06ae342a233cd171a0a0bfc68384671352343417184570f9e1fc468a446793520ca43fb87590da2097c233818c88ef1d0426787430f1611dc4dd45159a0e18f450a84cf15e61b2c58b83f114ae2a1454183170a2a259a452c24113a522764a08ae28d3f1a7c1f847eb9a16328c351892f0f2a1faa141c283061907c60f98d3503e1224e8578a2c91231f3c4e247a99a222c6c3d4488786921792441c4d5094905de497817690eb097c5f440af892a02ba42ac8b30c951dae05c876a87033454643838090831fc468a42558cee09540e940ff821603fc40f483b83d2209a410c7c9055d20265fb87f3966e27123c7c78f0aa91fc65fb89c08fc300140b047dd83ea060425147c19a1a226c1a980dd058d050e0a18d068f7322cc22747b78192030c06388468f2326cc1ac4305860a45323c7c6610aad1d7e12084228eb32bcc5f18add0fee1b4423346819a22097c336c97f10290d5e68680d306ad157668684c305a114a668680e105a113fe84c80fa89fb2d4c29443b18cfe13621b9c3591a290cbe26a855c86532bbc4d48adc800f343c60b80070f9e009468a41778f1e25da012cbf7166e2712003cd0d0cda34241718007089e08d468b40079a2a001c33686811a1e009404bcd170b0e292a012c96d17ee342468682e315de26a468b83010b0e08d456e8ae30c960b5c160860b05121004683809709aa15b42b4869313f2294c688851b0a1200944dc8bd51381009668883711a2e342468682e3046a0b5c32589a915de25b45fb8025064e0a8c194864b1a0e26a44b68bf70cfe1b1c26c84a3139205dc3af43299a0a1efc0f681f500e60ca419784ff09f900966888025005600a406e81f506e6341403987b707623482353cd0d046a12c4257818a8d0312e4003466d9a2e305c68789a90b76190c68a454596a616ec294c6291a2914967fe89968a47345c23480f101e619c416044579a1a16ec11a864a88a319c40e6443f88a21512212c341099e115a1f6cf91144d0d665f38e0d17c50cc61188a4c815f0f5405742a382f6066a144c56f084908662808f8883171ba422741798d021d6207dd0ad1459001e0038d1681c70a8c33a40818a5e117a03fc04b00aa10ca003c18b1a12305c3c885e3000e343c03f87cf0a1a345203fcd0d046a262c1688d0715de10fa003c7910316343c2f18c17000e1f3c4e28bf71a29001e68682351136083c68489a915de343411a82d101ba262c68a8bf712da1efc071889b0bc619b47ba8d0d1a1208d416880dd07da262c6838d1512da2fdc24c8aef1352038c65f830115c62c3c58f86a70432289c44d809721f23bb48488d110bc63fc48a38c1722c601fc29185250a520d6419880811a2a06040bd89b909f20c9c26a840907ce001c1944081a0f2173427e856d010244e48c38d0905f211741f38423064e43143dc88691f5e1fcc0bc80fb01ea3edc41382888103020401947bf80861732336cd0905f2))) (q (ReplayFast.packedGroup 6 0x3ec08d83ad0242021c1df466f9e0a1d4c78145d7905e175a2f1c6f71a1d14766878b0511aa343a24dcc8709350fae68a86750bb209bc1f5449b9a2a301c4a143c9960a18841e4448d883a1234876407f80fe07420ccc2390331011624d8044847708ec28e4579812604722adc5831a410d9e6878e03146e094c242836681c72e9c5d480e284f31de413c451b990e15e2287cfb711561ca2252c48708dd0dce7f188c8855722d44ad82aa86872e8c6eb8b9e83e720fc25241739a2a2eb40b984f8816f2cdc1c440618cde342a003cc1700c223bc05b851b0a1e34440038d170b760dca003c0611a2e343405b850f1a2a001c51c8235068502de68b88ef1a1a343c05b85b31012345205bcd0f1a1a345c11a8d0905c623bc03081b90b7e07fc05b8a390bc607cc4048d1483e7137c266855b1a2a07cc26a8bf712da26e24abc483042d254670089ac928b42c432b49418d9a06720c6c3bf0b1e045a05bc0b7031924ce2ba907a91df23bc5198a3704bd23be4778d14920b16cc68b48f792de167e47b85cc850b25b44ed40619a2e24cc6868c291a1e01842dd85b30b3e2cdc68a40619a1e24cc6148941120a343468b8235147224cc6148d0b1a1207142918d07124e0a1431c8d1104a60794030494190123452030c06109be341426382d2926f034c3d14933920a1f343e282529263343412480e50dfd0dce4d98372925b1d7440980ea9257343c4b68b051a1e2fdc5f485cd0c2a136248bc82703ce12aa486cd0f160a18541e4459d8b3a1562353cd0d0b6e0b8c3534907862e1d4437f49059a2a23be3248d1691a708c416947398e7222f225ec0d3097908be34b840e8417082c11748af95e60eac4a2448195e61422238c471090102761e6809c90cf12d42598866915b1a742da48919a22260c59188149117190409948838516260c4a448679a1a1ba413f4865851629c421c409d89160272420c2f110c2115241dc0c110810c36876830c900b0ef437647e197fa2e9c2e742b39a1a0c44159412b82560c32247c0d5091d1ede43d909c8e8320ec25545df864e177a239c4b708e51c3e68681c50c99192605b80068c571a3443281ba8b8f051409b8601081e165c2e2c23709d116463438a8f14d50f462b783bd07a1046e8429079023502762c5809c897b0c0425e457983761a342aac77b0945148e68681c504fe35542df45098d96293a260c4d5117d12fe18088d7097b219c571446d846a0d121f1c2c10d7a165c685879512cd0c1e26a855a83271e540c942ed85da0c1a1ecc79504310e261c487b6868b0ef41f142298b0e284c0e6418b9a0e2c5c3a040e7915e1ca2042cf0502c23c0a012c835106e348a003cd09004a342c0428007031a039c687818b1a1a09042c48bf7182e0b8c4d483450d4e08a41ec8558868b343412087cf037e2fa41ec8b530689062e6868241182e37fc0c58aef1a1a09042c4896d17ee305c23b830101a603a4072889d1a0a19c42ac860b09aa36542c885c714de19fc40c825f138a14f426c418b9a0e0bfc2bc8d04804b009411a8d0c804b062c0128d0f031a021468485290f9e2fdc60b89a917d22d4c1ef418b804a343c073818d000e02140c58d08869f1bac6ce836a8687130425c8558857336742ad418b9a0a34344b68bf7182e2b5411a82b905c614f425f8d110686359c16a81b908d211b429186a7097a0d3c0c544bf9a1a0b8c60b8d8b097e1f3c0df8509138a08cc0f184d8897f343417186a7089e1f84079846d097e1552284cd0d0f9e06fc4e283d916a613641a781e311650ae64b68bf7182e14f4686896d17ee0b8c2d687cf037e27141ec8b5309b21bb42ad867f0571009668780e7000e02142848d091a1a305c11a85791a0e262c3e780248af32fdc3e983010dc61b7c16884d91121142660b85088a8b1e2445686008a13341417f8d071a1a342417184570f9e0092271c1230a5d129684e83dba162233a1eccd0d07b20f6c37487b887bf0f341ef436b87860f8a1accd0d037220121a1cd070c921c3c0bb87d481cf3424042818d182e039c68783431a1a19343e7859f06b22d4c5a289bd1342269c68881e306d622ca1a1caef13520d642b087cf1316341a197c56f013209a207cc3bf0aa1039e0c68007010a34246878d051a1a305c2848b0512da08d417180e71a1a0b8c11a8c170a122c144b68bf701f21f3c3e687c50d4e1bac19788d30cfe129426a855b0c160f642a240f99a1a08d460b8509160a25b42cf835916a62d144de836b0dd6269c0f1867f116612940c584d5097e182a073cd1113420d6427e86290f9e1bac5a285ad0b7e113c68384e3062e03cc3668b231a1603e43d2819901ce0d0c26c855b0cfe220a2a2c4bf03150cbe6868235160a26f44d3836b0cfe062c25284bf065d142619489a90da21b5426c862889c7343417182350f9e16fc227831706221b343e280f887bf161c2ac4333837216fa042c4e301090aee83c811a857313542e3421f8b8a222a10ccca31306259a0b2d0e121e1054e7c3821f1f11046e2a880fb112615d4848857e822f3ebc29383bf02ca14b2042cd0d0b6e001c0428d11162616ec4d98ae515de343a075c2191f0d02160c6851b1a1a16dc68785bb1352001c60b85450a1216940428d1515de26a42b08d0706520c046868d090c520d6447783170626342c5e287cd1a12) (q (ReplayFast.packedGroup 6 0xd266878af9133e343c3bf875d0691158e2b18d1286930d242ea879e8bcf34544b48bab0e9d15c62f38a0f0c3a15c251ec95f0e9d1ea611a8d0c831f34443d48c1d031e1792336c66d1a21276e7be83ec8e9f276c68a471b8e36342a350c0b50d3a1a8468384950e9d28ee3658ed890fb2d4c254887c824b16c4092492392460f82360c24106b1132636084c8945b07540eb84ef032d220e1e6888294532d4c42f493b92763452112c22510663422122cd170b62091409244559a2628ac22a49019a1e188448040559a1e26a46848d0f17f60152513c3591eea149a3c8cc1d0f2123967e88fe68ac7345c2c383bd0ac5216e5dd8bbd1a451b6e36686db1c0e216a27fc9a9132910d668b82351ab60d3a12ecbf71a1d0486688908f0aea13fa02acd051a1e2be4310825d02422392025c04b00aa10d2014c0290b95289668b8a01079a342c2ac87950b2e26fe59b8c17174123ce60e88f2877321244df439387720e4a1e0cd1707be284c2c38d130ab22bcc1e0889c94472bc457483dc85d3342c2c582e8943b2d4c60b84b917451d1e33a8342836726a432140e383661d1c0714493892634820d4cbf7035115962c385648827104c68b4a159a2e217c2ac8d0b0f2a1fea509cd170b0e1042402c8051a2d284668b885f1b2e1042501cd15166e19d40e98969139128060928d16932318d44c849fb945627ec68949fd92f627444ea829a93f7291437645d18ba234224fccbad166e2e724f4cd170b1210421e2c1bb090a0f124f1cc0f17e227124edc5cf1ba2176a439cadf1c0e2b72148c9a917ee0a423e4cd150e7a1cfc3e48c830de1200e60b8a1486c32c141b04717980e1e1440146db93521b6a2e8c6210ba10d1e1a38d0e8c0f185447f45719bda164a086c1330b3204340e942618e2e0982291cd0d0b66148a209c587082504d630381350ae113ee20788730c010fce0c385d307e613ea3bac4750ee90f261e48d0e93b3342431087aa93af20bc31788228e6318cc417833a8c7b34244fd873088072bbc31e40f7862e0c643a640f581ee03d420149bf8ede290410d47e9846a1fa239dc7b3182e2712398cd090f661e6c39841438626050a1bdc31706f50f16450886a82fb342c1e2869b19461e540be873b03a619d44bd8ba480d701ac4f149938132264a4d8cd17058e0ae24c8ca0f0699167e6878aef0b3d0d2e4c8834a883726cc20d49ad982e168a35ac31706321ad24d5c3b90fad123e2d88387091d1c9668688011ae61c9215ccd17057213a2081ced902063b5a4b3c7b312c1236e2cb858711b611223fdc5970b0e259a247c3c3091d156e68b84a90b62025a217c57b0ab50276217809c810304c404040ef8ff603bc6844997828a04dc3004157818e03140ab80851a0d1c6622e875d1a15050602f86410e3205024b5c2fd089d09ce1398f8701ae098c7b18f611aea3e220edc1c703b501160228d0886cf0d9c68944898912343a090c1211a11046e08d8d10845308a468b44f7945613da19acc8706690ffe05e83fe8d072cec3414949983a2762435cb3b10d5179e2f38d0e914b07144b5436b86d6345a1a7c34f1a2d11b62368d16868b0d1468b47e18fc2345235fc6bf1a290f7e1ef8d1690cf367c43344bd81c212f2301c56f1149090e4fc8d12833712c4121819a8823345c2088558898f180c685438b87a6131a155c8b9055502b611580ac83930e2c0e4436d801e0db2471c0a911c520e600e80190435007e011801f043517ce3d9852a891334545fb8b371a262bbc129896d05862eb44204347868e0bf42f943a5982a20e21c9c35113ad0176688839309120d32023c6d30de100b603c802d00b900d61d280350b9500ee01d804704cd07ae0f58d0885770aec6874873846e165c2ac427b8f0209ea3f6cc81190a348a3afc75f1a1502063f68080909721cc43682ae87ff342418f8bfb07fd19ee0ae867a8e230fbc20145af9a0e133c0e986990b5d10be1c38d1087ff1ddc40142a99a1e0d244d085d50e210a461ff8be6811f023c425409d9a22121c154407b802e0044193858b085d00c668380ed09160f34685831312920274059803100f60a440e8499597ee13aa443cd11133e221a040cf751a123d842d3808092370b942b782351235264e11a856f00d5258659b896090d7257c43549859a0a2be43e84975984a259a20ed0ef083925c609c879a840b16842f74203840a080c2e547379a1e25b41fecd0f17ee0ff21bac5bb06ea0ffe7088be482270fec1ff8112850f1cdc50d8286898f12cc263496f85fa0bac2fa496b8f9e258660b89c48ec73edc4288fd30ec5216e4d4885a8d53343417586a887b330941ec495d9a222c4c4d989830bed250e0e38a008eb31b2c3ac48bd9a0e24bc365864111790b0e1618d148ff3188460387f8891f11d42474591960a16423d3cd070cea038c31a85988bcf283c2f3452d9f8a14b20f8c1f11a1113f625484fc8d4b344c51b86a488f311e43d3468392fe1a0a10dc21b0b4e3422492cd170b661bb2400cd0d05ca089c40048ef90a6141a46ac9a7103206ea455c8e902bd126e24d8d148e6f1cdc50e8286823b023408e48798cfe26123cec40112490ede1db879c8ea734544b588788dfb34545fc8b3707591bde20f8658894734543bc8b3d09450eb668a8781175a13e21b3c3671081048637e8d0e8237) (ReplayFast.packedGroup 6 0x437c21d90c513a10f2e43d85f111b900961e584c900492a665fb8a3e804b00942b9443fa1ce43a400c8a93087d2a468478d110f6e2a423d6c7ad0fb90a4e4998292952b3f6c2b28fd8904f008c0108826952702fc06084aa8037031c06484aa8033006400d882695230f6c49989d0947f28fc687495b92b6086a2f6c1790c2206ea2a8d0790576154446e4105816a17b207ec10501fa174a2f6c3bd06a210ca117c8a7045d07ee47a91870bd9057e6068bf103f5007e00f815e8e932ea45d3874888ab2bbc22a4a19982a2862546c8a1151910465a9841089f71a5c27d45c18e921702532cd091ec21dbc5324a8f8b2e04d2546c67903752a2634a81ba88bf117c2bc4a878afe432a410cf7d10412a1606080c50d9d2a0e2c48a5c9503165c52e4a7f81f6237228dcd1512da146a388c74f09aa1c4253dc7b70fdd151e3b7854693a3420c4e84a798e26117a4e8c9b713a1218609f8860916f34243c288b68aab34546438a3704a613642aa47f98f0a1fe253acd170b0e12a43044a71845a0fa252fc39506420d52467cb530f9e13bc5f1460d92a214c67ba8eed1a0a3b5c40685310c191e3e6858fc508ba1e3a3f7c7ef119d143e22e850e94733044412457988ba266a162c61f0589053e682814f0af116362c690d721b51cb604c872c92bb30544ae499d8a5a3ebc3b14563a1062672218c4311b2e10da025c4d5190e158a018cd0b0482341c01883130916012a230cd0f02721182463d0850aa1127e51c8558845708ac24f4009998a304c00445c38a9619840ac80ea85b3343416c8d730b8518363898f891f0e341c776860d14bd12ae2558d0e904f209c4634a6f928a17c432b4a698262208c7b14a678b4e2996271866092a33dd44a843b9877219824e8c3db119e17c63169098834327440d085f094c70bf42274a61862e0b3a1b0cd0f090a0d840dd4a5f8e260f9429f49479186104a08ecd0505ca047245bcd09180e1742312c6251a1d04c609883ed116e251c297452b8ab234545a9852a94bb135427445898b2e16245d1477581321dd252cc3bf0436198252bc45f13361ca422e89989037101c01c881a94ab341c776880d0a6120861f687e702450e4e243801d06c60e4a225c8211a090dc633087e70a95085e10a84470896085a057c58706e202ba144cd170b0e0a22529c52502a1293e2d0879a949b243c4ec47ab8c2e1eaa0a2c13b028a17ba51fc96d15de17a22f0c5650bc126667e18660908b2eb442289988b27343c3108af90b25048e09183ed116e251c27149518fca3df445b88231ec6138a318cd1312da321c4a8853688c718c423148e18a921ee4322852d11c128962a487b90c8a214447048db8172236a1efc3df1449093e3f2824e919f42cc46748dda166237232bd0b30cad21ee85888dc8ca321ec32849b790f6427a41fc83f0ca1267641f909e91933f9446447299fca1ca2139c2731f7526061398fbc801709cc00540d781ae3eea3dcc0d71f79152606b800a81df03bc2a4454b81de152a29fc0ef1f7104c6098853e859304c41644123824614fa035c06b1a251ab636586ac84c30ea4130461d8c3a345a3cfc7b91a1902f605e879e9107162c44144bf8dd212fa083c1071a251ade36586b684470e1c11141c1838226023f9cc150fe504960928d168d831b04686436186c2343a1d2cb370749050e0a18d06926f24dc686411b8236343a0c3c1871a1d1f2e3e58d0486cb0d9468b43ff81720ffa341c99d0d0521ae4d28a3f10d517966888c1d0bc9118e322846291c31494470446388c62382472cc1d0a1921a66858fc508ba191a0ecc9b703b11f9609182c883b318ec0ec452d9a163f0c2c788e486d30da43f243a19a1a0b8c1d04527982a190a0c6c5270319105678287551e0507c604c856f047221a20c6c18d0a5900ce019841503e1292e68b83230dd9038e0718408820f321c083496392c6345a09ccd050c4204e215fc25315e60afa524c7031081230e4618d1692eb0c0416747779a2e0f3446f426183761ddc13048ef8f2a25d2122c017001e004c68b84b70489224e2d988ee8aff03ec449862d0afd09b61df8839109209b2522c4950e45290668386df0d3a1ce2017cd0905c606fc0bd802e941f2cdc29541fb974e07ea21ecb1b087925c625485b312e1260625a8a4c8d3f1a7c6834971846a0962111c5bd04451f2e3e584ca875b345460383ac92cb25946e98636916b0bf42e14565916a0a9468544c9a1ce2a648744259877a15920a8c65120f220fa0a6c259099101460a880510299236e33a868d11b523fe47f8d0e8fd31fa468646b7925e1ada1c2cd1106d20e142e546b78c822c6c35b418f9a2226cc0c748239eea169c4ed44638ec614920c3cbf712be118a0b7c18702de208a26bc97109ad1ee617187b88c3b28ac5228d130ade0d962748d9f06c90fce68780bf0c3a0fcc2e98105103d249e26a88be8f4325b457786bf10810206040854a8157060414e404b9a1602ac02582968057345c25784b1005512be00b80111a2e12bc0e6402b880206d458d8029805600a2329c9810f4106662588198811f0ef40da82c7011d194632886530c5a42720aac1551a0d1e7e6888b1b12fe26bc2fb4723836a0c9c391477f984a249a03dc49501660da403d452f826214ba356cd110c8224bc58d89b30d6e1ab22eac5970581))))) (q (q (q (ReplayFast.packedGroup 6 0x24bc14742179a2e148c6848c251a1a16cc11a856f0f2a2014211846d077a1fec2a08b53096612d42cb885311ae1124167831717f21ecc20d872f0542171c15b8cbf198a277c4f7882d0d8617aa109cd131a1a25c468b41218242343a108c4cf0d3d06a608981a908be0f9407741ffa11e344414982f283fb34445038d0683d7341468486131a1e1884603899f15f20dfc3c083790da211820dbc0a509a106be0a88d06835315e408941518f2a3094320892f0731044e7e18fcd1a16266c4968a5681c70b2453440df93022142041c0831a2d022e0708231036a0ac40454083810626a4687408382a2343439d8d0905d62a7c6878083048226240db86c10b762bbc2b08d1517ee25b447f80e30521020e687808316a60544686873b1a120bac54f8aef1a2a13cc6438bf712da178c47f81810ef61a443df81eb09a606a408985bb06ea037c4e6411382a21cec68480831a1e34545fb8aef16a625b468682eb037213cc0c087bf022607d20d4c73b1a12343417581b9153e03842948909046e19da089c73b1a1234340dc87a90402226a066c4b3096a0332041c0831352343a041cd0d010616dc2d985bb02a22a7c68a8d0f15de2fdc4b682910ac223fc071c0df0aa9020e04189a91a1d03361658d0c8107343c0a880831a2a321c5fb82f681071cec6848d0d05d61b04685815103721c8454f80e31a2a321c4b68bf705a2038406e817915de0c042cf87bf0fa600241c08b371276079c16187dd030208540f58363019a038c0a88d0d05a22bbc1c081e70e76342468a8c8705d606e44b68bf70f7e2cdc3ee821506c628fc10883b7127606040f582130d7e167c06e86c11a161c8454f85970b0615ec0418d15190e2cdc1618ba912da1f84685817917ee08dc1638677035e00045bf851b01be20240d484ad197e14ca041c89b117e07fc0fe81130106255c1ce40cd8c120b844b180830002085c28d84390fb2032c066885d197e1d22299c1f91241044e68a8aef0df22fdc51f859f060225b458d84bd13d614cc2aa885d0d1204fc3a586150226041a168c1510e76342468682eb0d8206e454f82d1121208dc57787da81c71cec6848d0d05d61b0468581510e422a7c68888e101c22bbc58d8301097a281465f8cc51a2a321c4b68bf702c61554505863b10ba2cdc07182c291c31cec6848d0d03720e823edc677070105460a88d0e8a1712cc25a855c88172ea4546431b936a0b7e8b1899082a334340a885b3155216ec5a984ff1a290546689856f15522d4c6868aad01b2037468a8bf7093244e43389147096e458c07090f91fe22a9c39d8f631a121c8477681230f720bac360852d0a4a238468983bd0876431c0dc8a9f02a22aa45a98d0d155a036406e8d1517ee179c24c91390ce2451c25b916301c243e41808ff1154e1cec7b18d090e423bb409187b905d61b04296852511c2342c68983bd0876431c0dc8a9f163630543f590d70f52226c27483170b2e0a3c83c832d1db220fc042853f155d05468488151083e1fac86b87a903f6226c16f84e90636165c2bd907913960f6c28580191526261c3ed840a955f107c07389d103f52ab639d8d091a1a06e41d04aa99a1a2aa42d985bb1a2a2cdc27f4aa99a1a20146894a8d92421692165c4c305950d0658d86cb0681259e3ea8a8c8e771cec24d8d0e8e771cec687451f97f2259a170c51f05c11cee68a89a90e762aa4259893495532aa4686873b155a073c2d984b505a52ab668a89a912692aa611a8d0c926b1ecc3f8473b9a1a24d42d98d15166e2fe439d49359a2620146864009926a2c7c00447a7839e250a2d2cba9174e17043d3456b8b4a15ac27442e186360b823e9ca2b0fa52a9e13187e51ec21c8477645c18d2e1702552d1630a9d2a8e8ad831c8a5334342db85289243248449a8d2294e30c742218a70953726d424c8a9a953f341c68680d306321c846848a9f0b662a8c17283529547345460b8b3712852a7e6868d0701a60c641ae4a9d97f626a41ba432386460ae2395c7b72106132484c862301f6199c2f8872a91a32514537857511a12a6e333899094e3103417647e7a1b62a4c23f424f82461f9c12741fb8cb21cd431181fa932318648ad899105d91cae30c88f50e560bb24c8c54f08191cae395840c91b744f446d488da11e344432a8933107d19a6446866891b722348a74845a1c243ca32ed0df0cb9191e86f90f28a931524323400b8016191a322c5490c8918668c386188887461c221440da30e1032388c4f90e21194e32981ba814f029c46d4331801e0cc22efc00d0bbd1fe64c88d108ae315c4687445588aa344a117c22f1a151cb648787f887271cb4689402380460e4a184c3091a1902f605d80bc8eeb29c468b460d8c1a341a298c5311a0d08e63c0884481df14fc07741c18472070229fc1310a7d0fb61728774849f093c1f646918e061a424aec41f0cb5256e687907912b522864ae8d108f432f5c524423d914208f40dd47118e22176217bcd0f077a230c3d08d128427342410982f70fb921a6005886883e741e46878d11211e15d40f943b987720efa4add083024121ee6878d150d4a344c4b68c8715de2fdc26c855514910e061c08d0e908b1e344224849918614da3b7c76f1092256a313cb0f15d62b7a2f8d0d70be103362008487019917c631383cb21bd132686b865d0cb2) (q (ReplayFast.packedGroup 6 0x15468a836b0b2e2cdc68487b303fd01566848d0f0272341431085f51a2a061c59b8c0707fa0b744d4805512d21b5c18f81d3024e059c56e8bd11132165c1a241ff9a1e34246038d050c42135c4b481fe8457165c43e41eb85ea04aa037d0790aa20f2c1df8349023501666828d0f15f215bc6868d151a12301c31088bf068a108c4b884950a822d4c25984b5096e165c2c1857b1a1616ac42988d700b21e54156864b00de0e6c1bf81eb05ce2d9c115837685df451c24c878684db3ebc7b08fc30a96342c684826d022d0b4637483a2855b0bf432540f99a1611747e28faf05de152c07c82ac82b33b5c16881591f5e3b5c7b081311f6e342452b82f3018e1dba179cfaf1dae3d840988fb71a123414168854714ad0ba668681b905260e8418b894085c3056407742dd9a1e26a45fd859285a33ebc7b081311f6e342407782ef1336204c7d78a5713361c643b742cb8d9613da156cfaf01f60aec413821b0f1d046e84887290ee2046a14fd0db003211fa140cfd91fb6161444b88bb05010a4e1998d0c851310b421084e8842f035c322414d9f5e0b2406b80e30ec63f0c7db8fcd1a1634247ba8f630a5e085c84889cb0226420c84c814d079509463d98a9c84570ed42e9421387de026c52d8404840f3414368887883ff27542e941d987b61fbc4138019010e266a0dec25f12a906de76b8a551a09068e7828f0302b21d6c3a0417787a61e7a012c497004a0ab205bcfaf0eda113405b8a5882273ebc0718fb71eea34247b1852f0225053608d82d101f504864cd89d0816f2a54474829e8163341468882131a2e343405885bb0b6e16cc4d9876b1a2a1e443e287cd04be094c10340b1816202dc6838d110c82228205bc0b71a2e344468a80b102420f642918d091a1a084c68282cb162628ac5798d170952342411a841312e212bc26083c107aa068c1808853074606f2090c0b7042634540588d111a0a345c2918d0913662bcc3d98c1d1a16343411a82e907d21e5c31b81210ab60532090cd0b1a2e22bc2778120816f02c468a8213036e34441ec8c1d1a2e343411a8d05016e161c25782e302ee11b432587cf037e070c45988d7064e26c449885df166e135418b809b15e62c4c51589b3138a1e444f18a2f13da140c5fa8cc50abe29cc2a281a2836f02c468a8d17042634446828d0b016e05de1498b1305e502c668882131a2a02c468482891a0902de28f8d08816302dc1098d1702ee09fc68280b115e6148c68386cd1a2230745028bdf0d5905de1098d05016e2bcc0588d11183a26cc0bb8d11183a34341718d151a2e08d432587cf166e143468741779a0e05dc35685090f9a094a05bcd050426345468881b71a2e0f340588d151a1a08d46888d05183a0764291886704fe156c68383df07c61b343a880b7175a25fc3bf8799084907660588d0505c2345468b8b371a2230742d687cf0a1a343a0dbc2891a1105366828af3184a2cdc5fc87b30dfa106c4238ad115b21a1c253813f119902c60588d091a0a344410982891a29048668b8d0b0b16343411a88bf07ae1af428483d307aa341c42980b30626192c12882968163084c68280b115e6342c68b8d0d046a34444d98121036e148c0e2827f096612d41fb8d07075612fc58d83170c8228cc51b814c836f34146888d0b0162084c57989b302422d4c87c8d0d1a2e423c76b82c91f5e035c07187631fe214947db8fc51f9a11744cd87b708c622344688d15227208d48b18d0f05ba239435991470f9e1f1425784b10742094c25f414d82661ef2095d1471535048668682e31a2e08d41eb86bd0a120f4c1ea88551a0d02c66868d171a16162c76b8d151a0a084c89c83cd006220340588d091a22190435c8235183a28045a98bf90f6607644e284ef048a12cc18486e9163629843a981b70d8a0d6a058cd111a2e342c2c58d0d079a00c43208235183a1ddc50090d7211e0b247d780d701c61d8c7f885251f6e3f147e6845d13361edc231888d11a211b48628a910cba0a4c4338eed01020efc84281210be2432c17a90db025612bc25886a70dd21f3c45986ff016208ac18b814c82573dd40718fb71f9a266c04083bf210a04848b191470932199c30c82ed081a153c8ad89b5061a04ac226851f031e109c7b181fe85e728ac57982ff113a341c180847685c31e546888c251a0e22f4320892f017a1a7449442dda0f2423c6888d0f0aea1cac8aa8baf22ad0b46413801b0a290b3e4ad90ca859730743d98964858f17ec68742b79a0e074c2d786990d9a23641d942b1984a1e541cc40a5984a0292149c5571a190a463c582dc8513343c4b68c070791085e1b9881306e623243ae80eb0cc1084e68a8d131a2234146868d170426307410b82131a2e345428f8b371a120a242dd84ff1a1d0a266868d1705c62cdc11a8d110c961f3c4728d0e842f341c32082891a22343468982171a1d0a2659b80bd01a216ec27f8d0e81a3345c11a856f0846034468542179366307468b82350ade0a241de84fd19ae0ae2109cd0d1a2e34546898d111a0a16cc1098c25052234541098d111a26341410b87751a150a466838641017a03443ba8d0a81a3341c58d86cb0c82309468b87950d6e24bc068880508da1fec0538b530b2e25e41968512846334446838b1b0d96309468b85b3046a15bc1de892506ca108c5a985971a16) (ReplayFast.packedGroup 6 0xac0f48bad02e61c0c27c84d503020994026826b013e01c4050402b9a1a001400483a10056435c7d782e3127200ec7e18fcd1a16345476b82c920f23fc406b833d0a4a000c8628d131a0a16fc18b86cd00b242444e581d900d73b5c1648faf042e41e47f882fb01ae002468682e3000a24e401d833d0a4a20fc00190c5083e197489c8fcd1a0a343c6898b051a2a25b4683880d0b7e0c5c7768bf7135214f428e86f902923d8c24b88670a961cd48b1811b05ea432c141812a80b30674163402b9a16002468682e3000a24e468a8b371a0a16fc18b802b0741000e0028d0d13ca00241d08d0d000a10d41e180f301e215bc47e836b0b2e0b8c49c8d050b7e0c5c3668d0b11e234146838d0f1a2a2fdc57c89a9000613fc60b8795158a1eec44c402b8d9a305c0c54029982a0ba452840059a0a34540048d0f000a00f4686858700d62d4c5fb88a51a0a3454687800915f2001401e8d1300b2341c365858700d62fdc4b6853d00520e845a984bb097201bc26a82b911860f54015889c80df344c68789a90fee0b0c2448b8102962712035cd0f17ee344c4b6853d13522be4260849f14920ec43494059800a12bc2c38d0d1a1e34545fb8d0500122be401e8d1312da14f401489a905c6192c0dc88b3038606fc05881e3015e0f54114824d09b228ac4888a48807b15bc1de82b8800b00a48b18d0f1352341487c8d1517ee3b5c1648faf042e41e47f882fb0012343417180d7166e229432583a11a0e3bb4366880d00760cf4292883f000a344c862851d0fa6107c7b182cd00b2420c26489b7007a2a5404883bf057617c447a830f227204aa01ecff11dae0b247d780d7001234341718d0f1a2a2fdc59b88a50c9600ec19e852520f200148628eed1a0a341c40689a91a2614747b182cd00b227441d086cd0fa6435c10b82fb107e107c57c86f90932451c014916321f2125c89c81fa800b34540028bad068a0ef435d85971a161e344df4005801234341718d0f1a2a2fdc59b88a50c96341c68283a10d9a15bc57c880522723b5c1648faf042e41e47f882fb01ae00ec19e8525107e20342df83171dda12648a3802922c626a487c834508760ef435d80031a163f0c00285971a0e343c57c8bf70eb22c5c02a812708520a243d28a6d055219d40e98a1d00be0a6c50f839c800b3f3486b8005218e14747b182cd0a96016484189b714de01bc0fd4005a2723b5c1648faf042e41e417d883f1a2a1264002841f0e3200f2002d1391a2a2cdc24c8d0f17ee3b5c1648faf042e41e417d8d05055212ac0e990910caa00144808195053a107c312818103f607d40268215029900f609081fa80773414683880d1dda3b5c7db824f0c1900a668789a91a0a2be468a8bf71a1a002413f86cd005212a44028d1312da104c4a384c10f422302014c00907ee0c5c2918d071a1a071413f8d0f1352341457c8d1517ee0b8c59b806b175a1e2c07c880509be13b45d681e9018a030459b8345077a00ec2cb844913f222641458bd3077600a401a84b706a200f421b40f99a26147447f82c309f218940ad84c080d7345459b8499228e341400485231a0e203413f86cd07ee0c5c7768d0d038a343c4d48af921f22fdc76b82c91f5e085c83c8ff105f60b8c06b806b21ae03e46828d151a1e002468682e30a4609fc1fb8317166e1b3468381c513522be45fb856f100a13b426f84d3068a0ef41f480030b2e342c0ac81d306821eec3e3805f0f3a342c68a8b37123903e668990c5227214744b688ff0df23d8c29e8625092e04c4166876300b2149484189d1107e26dc537865d0e6a188c47a8667136a456c53882ef227a216486d90cb12b60524269815900d2074c48b81e701f603e484c819d2121056e0c084d303d9052668789a91a261be44b68b3717ee130424487f7140621040a4815b07ae2a3c24f41599a1e26a457c8901053a06540c0862503d901ae59b86cd1a0e2be436d875900aa20ec5e9861d0cea074c2cb89528007343c68a80030de6178c37a809b07de01aa048c0c50b861d5c5138fc280772d4c2b7834508460a242cb84291a16112401486a3096e18042b2803a80b33d8c29f8faf035101566838b170ddd00260048d0f1a1a34242d98250801334546878d091a0a18840048d13160a1cda004c0090ade0ef415c40099a2a34146878009160a34243108736801334546828d1300121b346868d0f1a12301c3108af90daa1b440c3831f037607943bc85d10746147c27781d7149500266878d0515f201546898d0d1a12341400486eb00b2345428f8d0880b312cc25a84ef05a1002602a82fd1a2615bc6868d15166e342468281ff1a1e34546828d090c420ff44b490f900aa24540048d0f1a2a3414684862107fa26a416e80551a1a21cc66283ef1a0a2454689856f1a2a2cdc1448345077a106440285970852084c20284cb01220dbc2a1851f096a13bc26f847300520e8a004d0d70a3e41e476b82c91f5e085c06b8f6102621d8c15e8ff10a4a20fc863841f1a2610ec32c856f08463f0c6858d051a120b7468a8499228e343c02c91391a0e3bb41668623101a00240ac854b0cce0a0484189d102cd07fe68880b1182a0ef43d384e9055a0b5c2cb8d07062e0c4458d828f1a15059e1df8735057623d415a89b5227a456c1778a70824f29f453b889c80ab343c6828af91a26))) (q (ReplayFast.packedGroup 6 0x28fc4b68c870df213cc1618615050e17e43bd85550e3e052c1be86cb0da225d468388d51706051a01ec02b00e216ec01e40598efa04aa015c0711bfe341409380028047341400180711bfe049a004cd0f0012341400180fb1a29002668a81590e863bb468380031a0a343c0388ad10a6e0f0c5fb8af915b22b543858cc5197e2b140638b37212234448b18ff10b7641e476b82c90bce052c11090c702b63dd407185310a3e25840a480df1ec61f147e28a250a4a3f3441f899b083e420c4e890990056002440182110255002686b80230876109c00480590ec1056e59b8bf70bce1d0c6838d0515a214dc1e18d0d114a331465f8ad915f216ec4c7835908b20bf436986f10cea074c6e8891119061d3c3888597013617d422589c302be05b40d6415980063414687807115a214dc1e18bf715f22b6456a870b1a1a031c59b88a5198a32fc2dd8d0b02b603b44b5815912c1056e68280031a16343c0388ad10a6e0f0c5fb8af915b22b543858ac5018e16ec0a441598f2a305c59b8bf71a0a03cc3428679055e097c1b78a3c829b3d8c3e4889482972cdc682868b190e0b0c38f8517152e0d5a0a4cc17120e1e543dd80f2818f345403885bb1a0a000c1a780c682572fdc1e287cd12c1031e6878ad10a6d02fe05f80c7056d0286685869b114e131a004d1390012345204fc6bb0a5901c60018d0f1a0a345457c80711a12243c31080af016101c60388d0f1a22027c4cf8d0515f20e9c6838d150a460282093cd0f15f23454689887b0c2a1cda04fcd051a1e000c68a809f01f503e63be889f0d6608f2050c9a10a4d027e68685b70142344c1e1809f0826148c6828d1500e2344c1188d0c813f01c46878d111a2a268404f40a181421d0c6838d0f00e234446828b051a2a058c5048bf7134225b40018c870d1634342db83cd10be2d4c279870303021dec2678c1d132a233c2698b1b068e19b428840a19a2a343c0388d1113422fdc4b68003190e2cdc60a83a5127618a40a580030142343c6888d051a2a2fdc4b68d0b121a17b2050c5231a0d01c66828d0f01422c14001868b00e234244878207109a049a038cd050006028409580f91456343c4d4876b1a1e2c1468a8c8712da2fdc37c80710b221a4207cc12b01f2341468780a10e860b2c683412b9a1a34140508d0f025616cc2db89a90ed6343c4d48d1517ee01c4275412b81f2162c6828d0f01422c14001868b13523454643896d17ee1be429e887b0aaa10441de842307ea1ec447c84f305861c0c444886510c20df43bd8d0711aa1b2c4258298824f049c68740f981f23452093cd0907fe18845fd836081f3028400180f9024e3414687896d17ee0ca429e855481f303e40018d051a1e1b3468685b304fe03ea093cd0f0142000c6828d0b01f2049c3708d090b6225b46438b050d162fdc4d48b370df214f451f877d120e1e5412988f9034a1bc43fb871d026e04fc425840e824f16c41e68387090e343c4b68d0b160a1a2c36686cb15ae2b4c2378d0d1a0e1b9437388f907f634241b286ff0702165c3ca8137120503e668789a9013d03c65d683348143028407887751a2503c668a8d051a1e000c05080f11a0e148c07d40f19a2a343c4d48d051a1e02840788d0d000603ec0e28af90d96261468585b30c4e230456f8b1f0f2a104c6828d0b125e2fdc3638c17166e03cc07c86850da61cf433b84d31216244c1a3886f075210244af887e8237221436940f18142000c6878d050b6203c408d8d0713a603ec68a41218ace15f41b2411b81e2344c1e180a10b62000c6878d051a2a2cdc07d8bf71a1a071457c8125048a162c2598a5d0dd20eac4c28a85140625ac36940fb949a342207ccd150ab2249c5fb8597130e1b3a078c0a11a26343c00180f101f2148c68340f9878616c42098c171a161e5468a8bf71a0a2be4363892f0d96261407986d3045e21b443783a912be24ea079cd15166e1bc4540889881e3343c6828d150006342448789d88163343c6848621121e22dc0c3831e815f341433e83ae814334546878b3709fd027e59b8994812f074c342838e81231c5c684406f8ce227a2035cd0f1a0a18843da81870cfa0c7a02cced71a0a03ec15d81a308cd000e6878d1500062cdc2dd84ff0b66343201dc43b02c900ae21d865a805315943b340098e6a0c340f54005975a291a001c0091a1a000c6878d1517ee2cdc4524003800a002400186a7012d000e6828d0f0006344c5828d1512da00242df831707421b3468682e3000a24e45fb8b370052345459b8d0f0006344c4b6800517ee00ac01d870309aa271a01dced71f5e002468682e3000a24e401d802b05663414683880d1fe23bb47ba81b703520b2406b833d0a4a41e400190c513a2343c1d088fb1a2a2cdc689896d0b7e0c5c07980f10d9a2fdc02c80091a1a0b8c00289390006341460b8d0f1a2a16fc18b83a10d9a20ec689833f166e25b43668d0708d2015427b845503a619d40374059a1ae0f3424383e709aa277426780591a1e2fdc4b68b3707ce13542e7858b182e2c1418b828d0f2a1c8c21983f303ca0afc50140599f8a27fc03540299a2202c44d0857106b2342c02c80290e06165c26a877680e3343c5828b43168a06ec4d3860680df24444bd85888057345459b8d0f0006344c4b68d0d000a00241d080f10b7e2fdc17183cd0b02) (q (ReplayFast.packedGroup 6 0x4047898a820305b468780830f662f4c6858d171a2a06a468380d30312185c08081d3007e22043e1416d84c20ea40de81b702d906f668581d30e3a1a54302859708d906de07b87a2835b22c41f7838b011e262a0d4cd151a161df468789a9180e0f3c0d481a31a2a062c28f41a99a26321c577896d034b094c420418b9a16020c4978d0f079e1ecc0c48bd30f2a11ac417818b12d2257c0e983a9045d062e68b83bd180e1e142ed818b0ce9068e59b8d14820320bc4eb862f0201067630f85d6832b342c497825a8143342c34d87eb0f2a21ac6518d07120602840698937046e0ea445a87aa82b7266c3d4853902b5062e685892f0f0a19dc0bc83a916761dca079c7b3182e03ca0c4c5bb1a2d061e3e7854c82f3261c33b85970b8904d649784fa807f342c4538795038a0bac29c837b046e0924123840f026a19dc2d580b50b2e341c01f8a4482e725641bd416d858a34220b3c91f07c105760ae8d1682cb342c3ca8d11183a24bc3bf8b1b06561a0434e884f081d057e688899f061624bc1e7864109e225f44b3898c82bb262c11a81d703aa24f2047c1d703aa023a0adc9511eea34247b085a709c61c9a098c1650b1a2112023c7010b31007e7768f6109c629947768d070cc2007c02340c7818e04c477784811db1053668682e3038a192a05bcf751ec60534684401b816e123400cc827003600641dc415996a61bb20a6c859083a439c874876d0b362a8407584e4824f05e409388ec8297031c4c041498ade066419141478ce2096209cc4571a2d04ae53c857913321ca2043cd110f8a13143404019904e00640434127982e06f2071c8f5060a038a090c5970689041689c895d020901ae8478d110aee01aa072d14701c9046e33388f5023504163118104823726d404f8049081a0bb466b820a8123231c5434007800e0e72037c06f12e60242082c73511ea039207dc671228d03e64bf89f50a0903ce29a8daf0b45039668a913909320392035ca7f126601aa071c30f01c503a621d806e81cf34243cd827b03a502fe8ac80be81cb199c18d40e38cd60b7a068c3bd14e9033600b81bf0661031e4a887e5104102fe8ae831c8163456c2214049a2b62a92022c049008902be84289b6813f458c30c4097928a1972048c6570cb901c620f865c80df195c32d406b8afe2372034c5a51a0d01662e08d0680ab367c066404786e2020201ec52508c62232015c82d1062293a011d0d708761cd2001c0031a2e08d468640038006345a004c6f50d21000e01180031a1e341400480711a2a2f7c04840238012148c6878d151a0a000c01186311a0e2c5c36589850012343403885bb00560ef401e858b1452244468a8d0710061bc405f8daf0ddd00f600180230fd6341a015c4a90826284c42440239a2a000c6878d071a0a1b2c4c28af91a1a00240e280710b762f245ef8bdd17ae2f4c65f8cc500460ef4209802b007a048442f858b09a624442b586f10d0a1cf436983470f960bf448581810c4a0b5c49d85d900d207bc18a89c3081217940fc8b0f043a04141f8403d9a0a343c57c8d070d96000c4c2800900e2008c2dd8bc917ae179c686846d07ee165c18b825510e221dc023402b9a2a01c42dd80031a1e3414487803d02721cb40b680f28013000c6878d05001200ac68483ff121e18845fd8af90a7602bc3598189129100f66878d050c42243c4808096805700f40158d0f0012268468680710b76000c6828d1517ee18c457c8cbf198a15c402a8d0f0012341468a802b01f2000a02acd0b0e8611dc36680e901ca0ef44a7806f148630544c18b371012015445286850c9625bc17e8615055e08f41b7815d137500f60018d0f1a0e3414365898500e2331465f8af9005600244d08d0d0b7634540938bf7077a00f468280031a1e00244d0812700e216ec1de856f057100f660a898310d62cdc3f988a5007a305468386cb113e286410c867b123100f6685803d00ab345459b86f10cea2a0a01ec11b00a900ae0388d0f005634342dd8d1517ee2cdc45282e30c9500ae687800300e216ec004803d228e30546828d070d962be4232880d1dda435c4d091631fe241e476b82c91a2a44e40938b370932143421d806b1ec604c429f87b9013e191415e8525107e00ac0018d051a1e345400489a1024e01c42dd803d1a1a2b4434180d0805743e421e802b218e107c0fd89d10d76039a01ecc151a0a341c3658af90fa2119415c858709aa167437887cf0e7a1b4c17e82d7062e27fa015cd0f1a2a2fdc57c88ff12da18542aa4009800600246828d0f15f234244878621015e02c468a4009801200ac03885bb0ade108a004cd0b0006343c6828d150012227c02c40099a1a0024685803d1a1e34545fb8b37114a031c86380030bce12648a391391fe241e47e18ed70592163c2a482fb005643e4848916300e216ec86b843b01c600ac21d90d71a1a0024685803d1a1e34545fb8b37114a031c86391471fe2000c0388cc5197e43e484885bb01f60c6414940e39eea038c28f87b91ec614b42978525107e272c20f81fb13a20f6c0738827084e1c4a07dcd15093244e483c8fc31dae0b24685858f0a920bec8b18d0f1a0a341c776880d0d96093c3dc852d0a4a20fc4e5841f03f627441ed80e70cca053429f40c79a2a2cdc6878bf700e2331465f8dff1a0a2be42dd800311fe) (ReplayFast.packedGroup 6 0x28e0518a16816741e4048408381c20fb2018cd17046a00246878d15135200c407086dd0a721fc2018c0310012342468780830936344a041c2230a3e3452018cd090166342468889b30062343c05e80091a22020c6848c1d0f66197c07089ab09da201205ec49b1a2502ce6888c1d13661ecc5078d148063342c11380091a1634246888c1d0f66345c1e6858b0a56344405980091a2e0f34685858b0062342458d8d0b0b16344460e800901c203bc4418a010eee345427784d50f0a298c1fc80bc81df20542fb8d0700be122c0a140b38012342c68880e11122341c24580b30282228205ecd110106341c32083990f2e116c68580bd0faa02943588739135e0a5409480ee80c3018406080f6814b344458d86410cda20544bc87d501490446577843c814b34441a680a50219042e3078284820f16cc4c580cf10a503e66848f6114cd03be0888336810f1dfc3e6808680ff266c170807e810f020459b8795182e24bc3208a4113fe017407c881f02161d1a040c92f1a222904043407f8102266a03dc69b0c010146685831301a60bac23b805106a6062468887cf0f210146685858b04820c4c059871b092a01ec14b805107aa01fa040c12b010203ba082c3d5093901ee069831300f61aa2080c1c30ab9021e688877f1636021a038d0d7218a43e453d877100e203dc311811a81ef435c8628d130e6a191c14f864e80ff138403f4061a18a27443b890c51a261cd432387e7092d002603080091a1e26a468a887b0f9a24fa078c4e3025503460ce8d088197305c0d94089966e218a040c15701d5018668789a90012305c68a8d17166e24fc32183bd0f5e1f3c684803f8b66249411a850a80173dd4271808102ae170a004cd150112002c00481890016345c1de86ba801300fc6878d1315de34245fb89a912da321c5eb8061001100fe6878d1312da2bbc6438bf713521fc401f87c50f9a0692050c0d901ba12f446182a280c3344c5778c870db21a2455d8acf020e345c09b813f05b60fc202ecd071636222a005c0891a12002c68a87cf1a1e2fdc0e289608097345c2b782350571002e0058d171a2a022468482eb0312343c6858083182e2cdc3ca87eb10d6328c68380d30c96061c1bd823702f9002e6878d1517ee020c005878300c2345c1de800b198a32fc6878d1517ee26a468581890106305c59b8257175a20dc41a80a10b0e2a143a784d51906012c488895f01a212ec11b896104be1ff43ff83830d420172050cd15166e002c6858c170f12031406081891132165c23640619a26321c577896d0e6e344c68789a910f613cc2e487cd01962f3c0b7403f966e03c2005cd151a1e2fdc4d480891a12002c68986a5190e2bbc4b688411466097c01f81c512c100fe0058d131a1e2bbc4d48d1517ee342c4b6877d190e210412980890e6e032c3528a3304be342417581890106049c0b9872e8017343c68a8bf70112342400587cf038a2582005cd170312002c2c3846c801700fc08090c70876345c1de90d720f2020c7ba8d0b0b1e3f0c0058ff105f6343c68a8bf701123d8c0c490f9228e2cdc2f3806101a6341c776892f12a2052c271899d0a4a20fc08289d113361c9c096856f02f1018668b83a11a1100fe5eb8bdf1a2e0ef40418cc5197e343c4d480891a1234540c48061007e05942918d06807f345c1de8d0f17ee342c041874f0bce03dc0e980a1007e037402a40f79a1e2fdc4d4874d0dea247c34740a19a161e540e9871d007e03cc4ac406197be345c68580830efa331465f89a905d606241f7896912be018468580830f2a0bac1c587c1062e1d340e9871d007e034c06c80dd1a0e12dc07940619a22059468380d3126e03dc35a837b0142074c38e863f15120182080cd151a1e2fdc04481011a1e26a468a8bf701122bbc4b687bf03122f5c27981811052134c402410182021f3c4b04101998a32fc6878d0b13522fdc51f82871a122bbc4b687bf0bc60bac4b68aef190e342c3be8bf713521fc459b87950fc224ec36787cd0f5a1a241298a6b026e168448f883d081e21b42ff40f3826a342a050c189046e14e2047c92f12b102260478d170106022468787b3054e062435580f31a0d023e044882b1a2a095c68540899a1e34543c28089011e2cdc0b681891a22301c0508948811f020c0448d11183a343c68b87b31352345460381891a161df4080808f1292056c1ec815f09520574683415b8106343c68a89a9197e33140448d111a161df4080808f227243e4847857520f23fc47ba858f1f86002c17d86550876435c3c284f3218e1bdc3118d17180e25240c4849902ca341c77780d312a2052c4ce852503e6008c47a866902b61dc423f90db10b2236c05882ed081a2a8c8ac876912e2451a0adcff102b5023e68a818916a6343c68589a90efa201408040899a1e34543c28b3702da345404780890a3d05b62798d128113062468b82410b16022450883bd054613bc06e82e50881028668b82410b16022450883bd054613bc06e82e50881023e68a851f1a1e068c68a816d1a16341c0c489a90efa040404780d31a161ecc603878501420a740e981b70c7905b668a8d0f1352342c3be81010346062a080cd0f180e344c6438aef12da0d9a047cd150a3e06a468380d30346342c68b87b31a1e3454603878503121e540d6829d0202062468b81a91a0e)))) (q (q (ReplayFast.packedGroup 6 0xb5406980dd005900f601e894d1012343a01ecd0701021d7a016cd111a0e2c6c16a8301166e26cc28f85e5031e1904684829306b205241a283171a16165c002810c801700e40c48003046a0b9468889b30086002c7ba82d5097a2bbc687400b800600247d7851f1ec6098c06b8d090932010c01a803903123fc468889b3211e43e40638763007a1494023805b08ba20046838eed16362054240818f1122020476c90d71f8a002c016858b077e1edc236857700d6431403782cf0262436c02e878b172e02148a380b701c501760018d11008e00e40c4805b1002341c320818f1636184460a8b37046a0b9403287cf0f8a2f1c16b87d5062e055402e881f01fe05c2032cd11182a2024687405b808e344460a8039031208d468580531a0e25344048d0e80a73444040894d0efd011e0018d11008626cc01c8189046a0b9416a84bd15de343a021c04317ee343a021cb37146628dc68889b3008501160cc84508087307443a40418086167a01cc03917ee343a01ccd1113662cdc27540359a2a00d45fb8d0e806b343c01a8003046a03842db86dd1352270201bc18110ad006623f8019016500b67ba8f6309c625447d7811308ba01fa013c003001203843f4864d006a0b9448d84750132264c02d8027005a343a013c115004e07840ed81dd030a060a016c0030c9a0f0c01a80e1046a16dc36e8039135200b44d480371a0e000c3f486cb01c208d42db86dd06ba0c5c2008487008100b63eb802d03c6305c4958d14805b00b437540419a2230740fe40398006002411a82e501c2344c1e1856f123611d404c899301ee060420383ef009e01f40e880390082000c00482e51a26264c11a856f078611d404c8407009e03dc03e81d101c200e401b8d070e8a246c2db86cb0c9a0d7402d831713fe344424384a5015226f411d80b5082e0fc44548ac5182e233a020c11f0082343c684864d038e0d7c38689a911d500d60018009046a0b940708047006a344c1e1856f08ea0cbc04c8993069603dc029881a806b000c01a8d090e1d00d61e680350b6e28a46878003006a03546888387018603842db84870fae011426a83e6808b34546038aef12da0fac0a58acd05e100d668a80d51a220e1c0608047000608d407080371a0e16dc68580e716a612cc25a83cd090e11c468780ed0f2a1934387835d03ae071c26e88531a12022c0f1823b180e0eb41e780f30a32172c01a8831105a017c031839900ca308c0b58045023a01d40b481610eaa1fb413740f39a2a25b4145842b11c613a413c81ba81db000c3f440e79a2a03546888387000608d407080371a0e16dc1e684a5044613046878bf71a2a343c4b6893b08f20f34685870f1a120f3c0a584a30f2a2b344d284850b2a114c2ea819481b7051407940d580060354684870e81ab035411a80db006e341c0a88d0b0249036e01b8d0701aa000c25980db00061c3a06dcd0902a2342c06d88530c99035600187e88187000c3f480c3000603842db82350db9030e01b8d070182030c3988d088187000c38740c1800603842db809c808f000c07080371a0e16dc0738d111636027468a8047006e341c0738d110c6a030c060800301aa1342073cd15006e341c023873f000603842db809d0c6603542cc822315562b0c37c8d1281ab1bec326870f038e1282023cd15008e3424001870e808f16dc00180e1008e027618b835c808f000c38780ed01aa000c09f80e701aa344c0a083cd01da19d40018235006e16dc3cd81571a262bcc68386cb013a344c5798d070d96135426082b911be0f9c5a985971a16064c0d0880f008d027619281750cfe1c042cc89ff00be18e44078807013a1a345cf40e7829e049c0738c071a1d049e6898af3079a19d411a85b702ae129c192819109aa049c2604157959a14720a7c7070e1217f2076c0d501d9050e15280291a1503b66898687006e341c39e800301c216dc1e6814101da050c6888387090e11bc687851d159a180a0a1c3cd006e341c39e82350d960fc436488de82832b0c28e40ed9a0e1b2c0aa40d58006002411a82e5006e341c48d832f0302088c6888b1b0c82035400182231a2230941e189710b6e05641c48d0b13c9035605686cb026502b633a879b03a61e2c2f04037806e000a041c31706b9015e50689c0806f343c01b8d150b6e03b411a86dd13521fc201bcd15079a08d407685b71a1e050409f8c07028603544b6808315de00dc4d48d0e806f167c021814b09aa0c1c25980ad1a16252c3ca80cf11fa214c02b803681fb20bc07e833a8297343c68a8c071276128c3c08366810703546878d150282301c24780831a22267c2cf40d59a1e34540a08c07079a00241728d1301ee15bc23a848f0132264c1f784071a2214ec03e833901a9050e1c68106815b02b444941419a121c3a09fc7cf0c9904de68789a9023104d64a5872e8253010c383814e824f08ac46f406d80da1242078c1231eea169c07840a9846626aa051c0a9014504666898aef0231046e54a88aa82333454687896d149103e63378415139e216c5dc808481ab035423a811880ff3d8c03f8d0881ef344c23a839280c326d403040ef8012343205fca7b0c5a0f6a058cf7501f101860588769017e03ba011c02300c103be20680bd85da062410540618ee2435c0304009801200c468785bd0312305c4d486431a29) (q (ReplayFast.packedGroup 6 0x26a466280331a262bbc3f68a3f143606ac09680059a1e26a468b8035046a169c684800305ca00840c48f89114a305c09c83a10b7e00b40028be9062e1ffc09940339a1e2fdc68b82350b4e34243b2800305ca002401081891f0e07c448d832f0302077c09c85bf0aba341c1e3829d049604b40a180528043000c687802101963452005c0351a1e2bbc60e89b30c521e440b18b450f9a094c02389e7001500862d380211a2e345401c85b31a120714009800c8043008411a8d168043345c01a85b30b4e342417181c50066008402783291a1d0086027890500ae169c6848a2b1c06230c68b84131a2a01742c58d0b0f2a019468b858b1a161e542d38d151a12015c0e2804f02a63e247c382250eca20e40108501007e15b445f84b3096a157201fc3f7062e345c2c5899706c6342c2c0800905c600fc2178447086202d430082ab02760cbc02d830709ea25b46874065884e2eac4df405d8b4e345c68481c5058212cc25a855c80b7345c0e284b3096a157202bc5a71a12071402785971a2e08d42d98057093e12cc25a855c80af013c6878d17006a2bbc02d8d0f009e345c5778f891f0e210c41e85a71a12345402b896d0b66165c17187570eca034c0e4867304861a4c17880eb02522fdc0cf405b9a0e26a42b040579a2e00d42d982350b2e071417184d509d2182c46184b500b600cc2d481b100ad016e68381c9064d015e58787ec809f000c0278d1680a3342c3ca892f00a1014e2cb831704ea342c3ca80518d2e1802027c0511a2600242d38d0905c6054c7c48f87044a08d42b7804f1a2a11f423d8d0f019616cc21784e880a3344c1de8d16809f344c2b780990726101c03e804f0435011e577899f15c9010e06c8038807f120c2494019838e113a00bc189011e020a00acfaf003100466868011002a345c25b81c5006a062400b8a4b1a26000c1718235005a2f745eb8bc904fe343c57783271a2a0c1c02181371576001201ec7291336046c2a5400d801a005446940058312342406c80dd15c6230c68b803f046a12dc2df8d1311fa0a8c18383d7146e28cc2b685690b2e02544a38d0f1a2e34546858d09031216fc18b8d1301b200140698d0705ca2fdc4b687bf127609f40c081f50bd2178c03983b5095a07e42418b3717a6331465f89c909b6133433186af073e2882019c301089d00b6180844e801f0b9401c800f13c227c411a8035006600b456d82d501ba00f45e484b7100a28fc689403d846a00e400789f1006627cc59b803d005a0b944bf89f5008e341c59b8a0f12860c7c44d8317062201a2023cd090d820a4c68583170b6a011c683869d04bd011e12e8be8807b08d406988108067003c4c18b37007227cc4fa8235006617cc684803d01a6253409a8050807b2cdc01c800f13e600cc2f98d0912fe27d44f882351a0e019401e84af00d500f601a823500b900ce11a80330f2a342c3ba8d13145a014a019c00f12fe00e44f989f5046a00d401981d503ae071c2778327103a217c041808f1a1500ce172803d006625dc4798bdf119500f6683864a801f00f400182350a3e3424023800f00220402023c035046a000c01e80471a0e016c60e86410a3e34240328b1b00ba051c33884af039a344c459805711ce2064019806904bd01ae68382350f3e22cc2ae8301006612c447385b5019a342c34e89a280d322b4685406586021b7c371809d0f3e0004282405d9a0e021c685858b068a344c0888d0e80b700d40238d07163600f400182e5046a00b456d8ae3198a32fc16a80dd166e01743388c1500b6226c14989431a110176172823505aa037459b8d07005a2c6c45f880509aa344c5748c1500ba005c0e587c1062e0c446858069068601141b68d090302148202ecd07032e08a46858343174e102a02dc3170622016c6854047807a08d460e894d008e2d4c2868d0e808f000c01e8c1d046a200468580d3166e17cc4fb8d0902ee156201ec047007a000c1728235006a192c2278d0706020444687405b80d20d0a029c0350006141c6838053060204446874053846a000c172844e808f08d40ea81d7064e12dc6128a14807b08d4689856f077a00f40eb88fc807b344c4b88003046a00f4685812111dd00f611a83d1096612d416940398006001601e803900160014172823501a616cc688844f03ae12dc687899f0087344c6878aef12da13040a5403d846a0b94005800501a616cc22781d7096e057201cc00b1a12148c0024033862e226a016c301102100160058033000a12cc25a803900050016005802d006600146874039846a073c2d982d2800b344c4b68aef1a0e16cc4d48d1116361fe40e782350c22000c26088110e66226c0508301097a0c5c2cb8587146e00e46858d071a2206ec31d834d1412043459b80048073165c6858d0716361e4c0538997025e17ba019c039046a002c2d9803303aa075c25b81968067000c0168d131a2200e417282351a0e190458d800b0b66226c227831701ba0c0425b8133007a079401989b3014900f611a8196807308d4683800b0b66014c68540339a1234446128641000605ec687888715de0a44019402d801600b43ba8d0b1a0e24bc0018d110c821dfc15883bd0f9e00fc684402d8006002c11a85b31022037425b88048017002c689856f0072062411a8d11182a00f40058d1300720624001823505ca) (ReplayFast.packedGroup 6 0x16cc11a8003038a09fc06e8055100a22fc26a80271a1a001c2d981c50006013c13f80dd00aa007c4028d1311860ca468740278826217c68587951a1a16cc0e2800d04fe037403485971a2601542918d071a2a343c4b680db0047343c5778d15182e2cdc4d486f91131007e00380031a1a0b9418082350b66113c0e38d15127e343a00ec4d5101624ea00dc9cb1f5e29e409581d900450056193806880173f0c7d7801f0015004e06487810159003e0298d0880173bb468383bf023609b2004d0d700121dc486d821f0036216421f827080133ebc0958014800f00fc000cd150002342c68b8003000e020468640079a2a343c0658189000e231400540079a2e00046858065218a117400380091dda25447e28faf0e2a3dd468a851f1ec6138c00980df06e6424453d87b710d20c0c3288d09227208b460b8027000634347f88005006a1e3c87c8577016601bc098862311ea343c0728809095e1f3c2ae817b0335002e0038f7500020024776895101be21a4685845d1f8a3ebc38a83730606345428f8f6309c6004c3288d091a2e01948629139045a341c60b8027000619044d98b1b0c2234347f88005006a011c3c790f9001e02bc5158a3707b6435c12f80970bba188c83d8091026223d407284af00d5002668a80011a1a345c685800305ca1aac0c48c170366343a003cd15000e062468b80011a16000c28f8d0d1a120b943604007982e34540d98d0e8003345c00082351a190006003802900163454004851f1a123d8c7d7826301ae000c17c80271a1e34544b68bf709322cdc89c90792122305c6868ff1000a00d44d48aef1012032c45286f90f8a1f3412f8189001a115c1d0802d04a6194c00088e31dda037457184c30516048c200817b03e21d8c02b801d0912149410184c11eea19c42719147025601c200ecbf7182e00da004c0091a19001e6878c17000626f400e8007005e342417c817f1a2a2fdc3f886430f8a1f340c48d0d006201fc244807709aa01b201bc077101100be4de8c170f66283c68a401d937a343c013800303ce024c686800905ca2bbc68780271a2a2cdc5fb896d0df219d416180370bb5001e01e8d09004e343c686803515de000c1728009005e00744de80290016344460b8d151012032c5fb80790f9e1f143e6825f03120edc01681391136094c31580010dba1574571828b01ba05ec0f88401072201dc2448395072e080426a832100ce12441aa806304ee001a017c9bd1a1e00a40058d11182e009c00181d11a1a0024172803515de00f46848d151012032c03c87cf0f8a1f3412f8189076e00b4129862b00021b742ae8ae3051603740f8802f08020e741c88a5f0c9100f628f8d14805334546868035046a000c1728005004e00fc7d78a370106078c00590910f2a305c59b84990a3e34247b1826301ae021c6879079101206cc4d48aef17ee25b47f887cf129a1b7400b802d0b9a1be489c8d071dda037434e81230ec6015c29280291fe2098c06b894d1dda048c3b185251a0e000c024804506b2205c8a38fc30b7201c438a803d0e0a3b62014cf7509c604ac045856f0132048403280290c01022e026807101f61302043c1890196343a041cd15010e000c68682e5004e345460b8083146202ec05c87cf1a1e06cc20181391a0d021e60b88091a1d002e68a800b0006343400b82350312009c3088087129a290412f400b804e34340058d14810f345460b88091a1d021611a8d0c80ef009c00187b30f9e07d403b8d0e810700d468640799a1e26a454c802680ef26a4020404b92da052a01dcd0b1f8a143a013cd15004e147c68440279a26343c68b89a91a1a08d468a803b1a1601247ba804b03121fc449a894d1ec63bb40918026809734546878b3709fd012668a804b1a1a06e40018d1503120124006803880972cdc27f403b9a1a00146878d17000634545fb82f913522cdc0658935114a06247b181390d82098c7768f7513b6009e7f88d17004e00fc7d782730ec614942318d0f0006344c68682351a2a2fdc89c80050ade07c44d490f9218e126459b87f1126a229436e8f630aba037427183c7149604ac83c804b00ee19444e88563228e0e4c07a803b02063c0c08b40499a1a000c00b8189007e08d468a82f903e226a439081b905260b54683802d0aba083410780dd00021fc4525825f102e01e434e83690b6900a61338265015600a2013cd171a26009a01dd0c71a260244463803b01d223d40244081808e00e2024c2f50091004e4cd85531fde0014330400d80260034686407f85ca00244c94031800600c4686407d8232343a019c0331a1901d60838d0c805b06240164073967a1112034c235054501961de86ba80bb002448d4027804e343202dc9f313ea207202bc76308c6294a029cf6101e101264da8667013e012420680bc80130024001404f9a2e00d4686404d9a2a343c5fb8136808f0364082403f81de000a019c2d91136075426140158ee20052015ca8b005628e42af401b9f5e006a010c4d50ade1a4c09e8242800b34540108b37000900865fb8d0e800b343c68b80330ade344c4b6803f0b9e2bbc01089a9026e28fc55d81a7000a04b2019c03f1a2e08d42d38d091f123e1c41e88431a1e000c172800900422fdc6628cbf0066344c4b689b904ca013404d82050a0100fe7c48f87107a210c687802117ee))) (q (q (ReplayFast.packedGroup 5 0x451c00190d721f237fc65f8cc50f662fe460b8b371fe200c401a87630a4a00243ba858b1002344c8628d071dda1cc401286f70c46199c0078d15000212648a3801f0312001c027803f005e44e487c80090eea431486b8003005a00c401a8c17197e331468987b31002341c39880250dee188c3338eed1a1a011c2c5845d1fe23ebc7ba82730ec614943cb87951f8a00ec00580b1077e02bc05f873511ea018442c80b321b5003e491882511e6005400380090eea344c0078aef1a1d003e016804f007e000c00f81890012200468387b311e642440008c17104a20cc41880a31a2a12648a38007005e44e487c8775218a435c0188035197e33146898731004a1bdc31186671dda162c7f88faf1eea09cc3b18525166e2fe46ff85a700823d8400784e314f61cd447a806110b2436c059878f111e324c03983dd139e094c587818d1476227200ac831106642444df861b1752102407c8a23161e01047b0800f09c629ec39a88f500c2216486d80b30f1e063451d80588017343413f81c101ba0052004c01f03120004003802d005e00c43d989ad1a2a2cdc60b8bf9198a32fc6ff91390b4e00a40018d0b0f2a1d34397882500be20cc2b9803d0b2e04846498d1307ba288c0208009006e06ba004cf611a2a12648a3804f21f2435c0018035218a1bdc31186671a263f0c6858ff1166e3dd401f8faf2122010c6838eed161e02c400784e3003623d403088590012436c83d80b3077e002c44b8ed9146a08fa01ec02d0002305c3d98029000e342c3ca882510621cbc02f81670006007c68682e51a2a2cdc6628cbf005e00fc4df82a1007a2ea420489970086341c587805100b222e409d8ab3159e0cbc25340419a1a0b9468a827f008222943f180d901ba23dc0fb801480873434172849500ea115c2738384807b016c4774039808e07540eb8014803743147d78f7504e61d8c2928d0b02a2424483c801a806f000461280031a1a0b940148007003e062468a872500ea115c68584b307a6071c3ca805b07c500d67f8803f1f5e3dd413980568063208c4a882631dda05347b0402f846a3432016c007003e06240018d0f1a2a34341728235039e0b5400680dd096e22fc40289a909aa344c577804a8053000c68a802901023432014cd15000600a468380cf00723432014cd0b005a00a4688801f0312000c68a81511a1a010c408402d803e062400380031a123454686804304fd00a611a8d0c8003161c00f81891a2a00fc0428dff068a000459b84a91792251c260807c804f344c89c804f1bfe34546879079147e167c026802102122f5c3ef8070803f007c6848d0f0112345200fcd0d000e) (ReplayFast.packedGroup 4 0x2e0628012800b34540068d09180e343400182e5046a00fc02e832f000a24f40c0800b16a60a72004cd0d0b66000c06e800900063434069801b1a0d00260048d12801b343400182350002013c01f80070b6605340e2827f1a0e003418080dd162e12dc4fd85a9002206d40f88d130037000402783010fa5005e0ea83270d71005668a803f003a09a2007c0011a16328c3ca8d1510d62bbc5158d09180e343411a803f16a612a425b89fd03c6002c0c0877904ca06ec24284d500420fac087810a801700046858ca30f2a34546848c0701a202b40a1807a8013001c06c84b71009001601f8d0d05ca08d419780070ce609d444d803303aa12cc49e40019a1e00042c580048003343c686801f0312000c00080070012342413f80d901ba12dc4028d13046a22fc26a85231a0e342c3ca8d1512da00142cb8d9701b6008a002cff1009e00fc7d780091ec6098c06b8001000e34242918eed02461d8c29284631a1a000c00f81891a2a09fc06c80dd096e2fdc11a88bf09aa20146899079107e0c0468383f7000a451c005849f041204447ba909109c604ac0134009803e000c004801500120c5c0178007003e0624001800e802b342c00b8d0c801f162c68680391135002600f81890002001c027803f005e44e47d7802d1eea09cc2d38d150932)) (q (ReplayFast.packedGroup 3 0x6416c8317089e07540eb80051a2625b457780011456301c008800d1a12000c68685b3046a0024408800f05ca0b6418b80191a2a301c22781d503ae00146898aef12da03f40008a2b001609d419f80170485004600a808d0fea12dc260400f9a1a000c172823505b20c5c2d98811001a342400c8d15180e113c0ea81d7000a344c577896d01fa00045158d0b0022345468685b300060b940068d09046a006416c8317089e07540eb80051a2625b44088c07096e02340078014802300443ca800d1a1234546038d1315de25b407e80011456000c04d87f5094e321419f88a30472308c0154011802a002c19f84c10485) (ReplayFast.packedGroup 0 0x345c68780071a2a34342d9800305ca003468482350012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4088008000000040080000000000000000010008010000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4088008000000040080000000000000000010008010000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4088008000000040080000000000000000010008010000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 76, 87, 100, 175, 186, 219, 231, 235, 242] 0x4088008000000040080000000000000000010008010000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
