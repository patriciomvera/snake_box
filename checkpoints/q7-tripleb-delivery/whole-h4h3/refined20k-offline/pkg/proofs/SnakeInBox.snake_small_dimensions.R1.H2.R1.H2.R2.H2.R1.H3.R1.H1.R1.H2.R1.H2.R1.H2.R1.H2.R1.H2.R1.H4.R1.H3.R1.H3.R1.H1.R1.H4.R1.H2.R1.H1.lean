import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3b472865)) (.fork (leaf 0x1da1b42682d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc4581300)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfbdf025c)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xe619431843) (leaf 0x111e1c268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x123816)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x107607262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12a8a4)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11a804)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11ee36270)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1d439833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcbd9031e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x114197) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x101dfc260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe65c5250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c668cb)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ea1d432855) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12589a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x14227c4c821) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x85)) (.fork (leaf 0x10d18f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf3de0258)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x126645274)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x10c16f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x15222414809)) (.fork (leaf 0x16e27c4b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe35bf37c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac578ab)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114621440)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21d439865) (leaf 0x141852))) (.fork (.fork (leaf 0xd212423809) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x109e0c416)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x149862))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12b8a6)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb7d68236)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x122e3e272)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c54869)) (.fork (leaf 0xf61dc39863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x122814)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3ac738e3)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1348b8)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf7de825a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12a64d276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc658523e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x14620c11803)) (.fork (leaf 0x10e195) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf23e2)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1622bc568ab)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11361f26a)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd55a3246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e26c4b81f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x108e0a264)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x112a23)) (.fork (leaf 0x19623c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee5d5254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb5d64234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1398c2)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcdd94242)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe75c7250)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b8d3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10e1ed)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdc5b124a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10de14426)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf5de4258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d88a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x128649276)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021c437831) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc9d8c240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b817) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xffdf83ee)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61ac2d83b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe45c1380)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x115623444)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd8daa248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023fc60881)) (.fork (leaf 0x15e27c4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf1ddc256)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x124e42274)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1e61ec39863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x105e04262)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea5cd252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x138840)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e434859) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x110e1a268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2102202402803004)) (.fork (leaf 0x13625c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12e8ac)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12c651278)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11f80e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfc5f13e0)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12781e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x63e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13583a)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd45a1246)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4781f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x132834)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x148860))) (.fork (.fork (leaf 0xae15429843) (leaf 0xed5d3254)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb4d62234)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11fe38270)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61d439863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121892)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722644b889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1025fd3f8)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043c841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe6dc6250)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6a8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844f821) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10d613424)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x87)) (.fork (leaf 0x11318f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf4de2258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbdd742e6)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x13b846)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c437869) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x120810)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x17a2ec5a8b3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x114e22442)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10a60d418)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2444788b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf0dda256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13a844)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1e61dc39863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd0d9a244)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda19416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1318b2)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11be3026e)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e43b839) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12689c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3545a895)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x110619268)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf8dea25a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e80c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13c8c8)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc758723e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfe5f525e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac568ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda19431845) (leaf 0x113e2043e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd5da4346)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10960b414)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10ea1b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeedd63aa)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb6d66234)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x121e3c272)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 17 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc29833) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca12422843) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x150870))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728e3)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdcdb224a)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x10e615428)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x1a224447889) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12d8aa)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbfd782ee)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12964b276)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xcad8e240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xde13c1780f)) (.fork (leaf 0x10d197) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x130830)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14585a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1288a0)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba354668c5)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1368bc)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21d432855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd9dac248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4780f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12c828)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x125643484)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd259d338)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x106605262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeb5cf252)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11de34270)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11161b268)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2402803004003004)) (.fork (leaf 0x1a62cc49883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfb5ef25c)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc357f2fc)) (leaf 0x3603c0600b11582a048030)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12d653278)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da39462865)) (.fork (leaf 0xe21bc3584f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc4d82302)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44c895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf03de)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4768b1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe0dba24c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xe619431823) (leaf 0x111e1c436)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xae12423843) (leaf 0x123896)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4d897) (leaf 0x152874))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10760740c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xecdd2254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4561234)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11f637270)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x121812)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbe15c0f817)) (.fork (leaf 0x13225c4a889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac668cb)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc39857) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdb5af24a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c48821) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x7)) (.fork (leaf 0x11218f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf45e1258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126e46274)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c43786d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc8589310)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19222424809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xff5f725e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe3dc024e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1722dc5a8b3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x114e2226a)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124898)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x154878))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10a60d264)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2b44888d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12363f272)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e61ec3b873) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x122894)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x131832)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e43b869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10fe18268)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6a054)) (.fork (leaf 0x16228448889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc157b2f4)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13c848)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc6d8623e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x18620c21803)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f82e)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144858))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x17a2ec568ab)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x113e2026a)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e26c4781f) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10960b264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19626c45883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee5d53a8)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb6565234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12163b272)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xea1cc31833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xce595242)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1035ff260)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c738c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1121ed)) (.fork (leaf 0xfe1dc39837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b1360)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023e440879)) (.fork (leaf 0x16a2a4528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10e615266)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x5a034)) (.fork (leaf 0x16224447889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12d82a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbf57723a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x128e4a276)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c434831) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xca58d240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x128820)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13683c)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd95ab248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x133836)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023f470881)) (.fork (leaf 0x15e27c4788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf25dd256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x125643274)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1e61ec39853) (leaf 0x140850))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x105e04406)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeadce252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb255d2b8)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1388c0)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e434839) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110e1a432)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x610a212422843084)) (.fork (leaf 0x1a626c49883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xfadee25c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc357f23c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12ce52278)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11f88e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12620c09803)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12789e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1358ba)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd4da2246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1328b4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xeddd4254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x139842)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a473869)) (.fork (leaf 0xf61d439853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcd593242)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22644b889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x102dfe260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xea19422825) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xf21dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844f821) (leaf 0x1568fc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10de14266)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf55e3258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11d80a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13b8c6)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c437851) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x120890)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xffdf825e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11562326a)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd85a9248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023fc7e881)) (.fork (leaf 0x15e2444788b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf15db256)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13a8c4)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1e61dc39833) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd159b244)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x151872))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x105603262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe9dcc252)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xb155b2b4)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11c63126e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdedb624c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1111a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x79072)) (.fork (leaf 0x12e25449883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11e88c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12be50278)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc758730c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfedf625e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x17e2ec578ab)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11462126a)) (leaf 0x1ba36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xba15426845)) (.fork (leaf 0x13e25c4781f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x109e0c264)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12b826)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11b806)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x12263d272)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61d439833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x103e00260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3545a875)) (.fork (leaf 0x18624c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3ac728e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdcdb2362)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x134838)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6604c)) (.fork (leaf 0x16224446889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf75e725a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc05792f0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c276)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10210418821) (leaf 0xcb58f240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xba1540e815)) (.fork (leaf 0x111197) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1308b0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd219422825) (leaf 0x116e2626c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12581a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12c8a8)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x125e44274)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd2d9e33a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x106e06262)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12a824)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb355f2bc)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11e635270)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x114a27)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11161b434)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfb5ef3dc)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc3d802fe)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12de54278)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23c225fc8b71162240a25ec6f30e2512ee40988f4835f06bc47584b98cb2194a25bc8b70d3e235225ac8f5101e26cc40944b388b2111a258c2f112a60bca257c5e50bd2240a256cd4308c23512255cd53043e3552254c417111d129e45d85870c91129637987a0893b1d2424e44a18c3e1874101449f8b3e213a24ec747040512262ea89890bad11fe1da8953076d11f60dd820883b7076c4764413882623ca0ebc1d711d911ee3a5820288f31bcc42342a9855223c223bc21f08f907860f088ec88eb111c47b447384ce09840ff406780ce141447943e784e20f9a220c8bd0c9110f645088908877160c2ea4435841e15b42d18568885f083c0d785850ad110b60f0894903b5109e18a8311040d106e47b889b1162106644a88f6882f1fbc3f8820287df1dec1f744158f5e1ea448142e185c20b8c0ff4413834a1d7c1f7c77f04110f9e13581fe87c3160c3f8856887bb177c4c285d8878722bc450844a877b11b422143bb88860e9616e82db03fd0696479875b034a1d7a1cdc8ef11ce0e541a881ff045e0a121cac8e706a20dde03180c885ab239c1a8806701910b4e16a82d303fd0dd615682b3040d0dce6ba8d8484a7094c5e9437184a62f421b7c253179d0dae1298bcc844b08945744367844a2b9a1b1c22515c90d7e1128ae286670894570424384862b6a198c24315b10cae1218ad68653090c56a430184862b4a125c24b15790bfe1258aba85fb092c55c42fb84962ada17cc24b15690ba61368a5a85cf09b452c42e584da295a168c26d14a90b361288a3884af095c51442c184ae289a12cc259143509fe12c8a18849b282c13f824d13f90a7e13f89f8853b239426f42958a721a0213ec57d0bb9096e10685010e7213fa12acbe517ce092612488f084a72f1c0008bc8849f195c32c865b0cba082439187271205092e558820f1565090e567858915a108a655f893715810506575814115d9089656e821915bd002e0058a971509002e14a824304da297412e8a4f04b628fc12b8a2f04aa08a4125824f04a608940058d831b0226fa005c00b1399089611289da84a7094c4f2424f849e27ca125c24b140508a61148a1284ab0954510424384da0974128825704b229c45398a6114b6292c5268a43147628a450d827d049a090c4fd89fd13ee27ac07489e884fb282c503827c852b29d4541427f84fe279c10589e884ff090c4f5427d8a8e23a2136ca51042e294a12ec25104b628f2128c25d04da09441268243141a283c50389fb13fa27dc4f580e713d109b612c8a1c84bb095c515425b84b6096412a8a1e84b7095c5164259942a000c50b4257944608345124255845209445084229849608a4500424b849e092c4f8424f84a6093c4f1425384a609546c08d7f1379095600589ca84a708944ec4251845209344ff4229849608a44f7424b849e092c4f0424f849e09446bf8d7d1375094600589c8849f08944eb424d8452090c4f64229849608a44ef424b849609346be8d7b1371093600589c6849708944ea424384522774121824b1af235dc4da424b8016270a121c22513a108a611482431af635e44db424380162712114c9d3044b238c4e7400b91be2702004c00912de002a111c00912da002a10fc00912d6002a10ec00912d2002a10dc00912c2002a003c009129a002a002c0051226001a10cc0051222001a10bc005121e001a001c005121a001a000c0011216000a107c0011212000a106c001120e000a105c001120a000a104c8e511c223fa103c8e311be23f2101c8e111ca23ea0ffc8df11c623e20fdc00b11b600220fcc00b11ae00220e4c883001507163e8800a83871f3400541bb8dda001a0dac6eb000d06ce374800683631b9c00341a58dca001a0cec6e1000d05ee36f800682e71b7400341718db6001a0a9c6b70005054635a800282971abc001412d8b2a001a095c593000d04a62c88006824f163400341258b16001a091c52d000d044e2938006821f1494003410d8a46001a085c4fd0005042627b800281f713d400340f989e2001a07bc4ef000d03d6276800681e713ac00340f189ce001a077c4c9000503b6263800281d7130c00140e98982000a073c4bf0005039600384bd0009038e00384bb0009038600384b90009037e00384b70009037600384b50009036e00384b30009036600184b10001035e00184af0001035600184ad0001034e00184ab0001030600184a9000102fe00184a7000102ee00484a5001502be2508008815b11dc00440ab88ea0022054c4730011026e20d8008813310640044097882e002204ac4150011024e1ba8008811f0974002408d84b60012045c2590009022612a8004810f094c0024085844a0002041c21f0011020610e800880ff086c004407d8432002203dc217001101de096800480eb04ac002407182520012037c125000901a6091800480bb043c0004059811e001202bc08d00090156045800480a7021c0024051810a0012027c083000901360408004809701fc002404980b20012022c0570009010e02a8004807f0144002403d809e0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd8c12c8ac706550b060a08af2853f0a7c1af832905f62b1214fc14115e109fe168855f0af20b0413f829f0b291b5e01c88e68d9f32bc65686cf195a0d4c65746cf8f6223ca1ddc8f708da0eea2facc8b191a151c2fa46cd91da04fc2cc45d191da1a642ec45cb913e229445085d10771154e000855289cf227c2e544b391ee1164273444d91ee0b1c22c84b312921132360c4b311ed13b610680630592017a25bc00909d9128e00484b6835f068c0d742118b66084216fc8f705be0ef21f0c20f07c112362f88193153a2a6c2b0861301fe239a12dc53d0c1a096a1b2c40700120d9424684a2809701540258306809b013402b83068c7b1e7c4be87a483bb23b4278893d03b918ee475863d12ea18ea223c8f7089a25242234091842e0242225c44b11ed110e22188f68d77113447b46398c7223aa31bc63711d51ae631e88ea85db0bb447946b780021ae235ac80f11e91ace40b88f4843f087c46546b1901a23d224dc81511e9088e111849a819b0334473467b8cf623b233bc67711d91abe3b088f28d5b1d7447942278002089a355c75f11e51aa638d88ee8d4b1c644774111841e0442175c2eb11e50bbe17788f285e30bc447942f585ea23ca1bcc21b06f10bce17988f28b2f08642cb441d841a017a063c0c711cd034606888e68193032447340cb8196239a067c0cf11cd0a1614288ee804f082c0134283850623ba12fc00504bd087610e841c80b7000c02d4569841e15a2110c00704410a8e15188f085170a2c4774287850e23ba34ec71111dd1a4e38988ee8d171c5c47742ab855623c2150c2a111e11a2644a88f68cff002446a467d911e23da33cc67d11d918d631a88ea8ceb225c47b4673912623da338c89111ed111622288f68cdf077447641df83be23b2216c42d11d913fe10684fe8abb1574474455b8ab623a2336c67f11d90bf633c88ec85cb19d4476425985fa0b945538a7511d22a145458a7904b2297c29d8a6085cb0b94542466784ea09ec0ff466591ee22ec30d85448c8f1e744d087a28c8b2c742f58b1e8bcf0dfc0ff45e38bc609f2092c3dd024a179c1044643808a081a320c8750c7f212c4d188428b2b165450442e585ca2a3a22dc45b1a9118ce22d8d468af315e451a455f8abe2912266c843108e13e438084cc8c6323d469188771a4918be61d82b5187918965b7865f16e1188e64587811919021e4778285010e0a1a30fc6fd04ee1e7a309c5f90336082400282068bff2eb42d98baa8bfb2df45b7894b16e117d63c2890285130a2447745db8d3219d22ecc5390ce9102e20588f0851b23bc14689170511174611d88f28b9f227444d89028b97228445288f304760ec22e4c4150f45171e47380d1122e0332220c517088116f6204813507c516a626887128b47168c2d482028b671aa4474459991da07a427841d991da07a40ec8543835a06ac0ff42e78a2e156a166c5870ba90a9e15388f0857f16e42dd820284db0dec1f583b084bb082c26640858b6a16b4101405d80ba02140ff42518afe1964326424b8e721cd4101424386260c3c480422998760afc61e42258f4226943ce400b84521664112824304ae2b3412582e7059a002c128825d04da2ab45578a750a86297c54d8a310162239a2a1ca39149a16cc5308a9d1486150c47445b394b6292452c8a6f14fe2a1454942cd859a29a453a8a7c85cf29d41738a7f152a002c557459982822bda114cb09160e16641148af88b33095c564833106ce0bfe0a08af484af0bfc2cc82e5152a095c1738a808b332aac1728a8f15090b9612b8a7514f909661268a6484af09341668a6a849b0b942cc85b304ae09642ca824c8b6715e451b45998abe291a2cac8e9140e137450245939772001c5dd459197e600145fa458f98021bf4601458d99720db465d44ad9a320ff468d445b895a351422d8d42895b12b447b458b9aca088c6b342e99ada00246b742e7859a29bc174855f04ba292a166c2e70b1615e4166458b8abe29222bcca3111d628cc03388e682832bac0a088ed0b7a2bb22bbc5870d2a19422bac8f7094215ce23d888e8abf29042658a428ab3085c103455791ee227c30388948aa7091c13a82268aa3116c442844c877f33f41df8cfe887710ec101454f8eb223ca2a5c63311d504962ea81250bb1152603982068a8f322c64683170f1623ca2a2c8f7111e269c44a4541908a26444264449889223da297c8f711721f9c447452d827e0fc40ad452b8fbe1f8410145298d12239c01b80ca8a4f027405081fe8a4b1c8439582088a470dd414345218eb623ca28fc45906f6113a28eccfd104633fa28dc7890f1a082228cc8430fda23d21fec3fd10c223ba285c131085912ce16384b28a131d3429e879c88f71d3423d40298052239a283c6ef040512b66a18d45095a228c47945058b0e23d227ec5dd12e6176a27dc8251052240a27cc7eb0fd2080a152c2a511e113b63e184ec89ef2c8c59c44f58ec623ca279c6a10a22187c25344f183b223b2277c3c5120113b635588d489d734b410e8d2e89d325140ec447d822611f2273c37b08990c5e64583171919138e67e8cff105e20c410444df84121b143b144d38b3e2122265c51911d1132662f8c74898f331410d8cc68987353c26144c586f61112255c4ab1ab1130e2558d56896312c447944c1903a206c481436d86da)) (q (ReplayFast.packedGroup 6 0x33c235ec6bd0d6d230e6788d00916705a40b048af88ba11da454c8eb0cb6140c44a48a588be088a451cc6d112f31fc648489591d618dc4bf863891271444324424d94ea09321b9c0650ed509fe1b9803904fd2246622888f983230ba446c1311101221e4798065062a12c2442cb1d030a2c7a441cc8b064e3232440c2070ed621fe0188160825715f424d812b0bb921e66708cf081e70b342c380f290ef2c742fc8b1e90d72d1c5a741298af61774094865290d3092418648658af6194409485dc90c700ac0b04861821e0822086c10d0ca5146e645851b19190436089810d0d55212613c827303fd20fe0cf81a103fd20ce47681e90262076a415cb1d0be22c7a414cbd5047e2f5a412ccad06ae32ba40fcbd5047a2f5a40ec58710ea0b34079c0f30bb9202e38a87630e2e329438c836b1015205e32b881690371b1435481b309e91f3e32c87ce8207019c06440ff953a2a6c07f8103040d20662b48202902f1974481441d99063252030c0610839205664a8ca49027011c3bf4095812a2402408c5a31089203e28a8648901b21d4166480b8e4633643ff880399ca200667a8d048fff164c2c684ab0b2a0bfc26183668ffb21e433f47fb834604b44bc81ae8ff3196c10447f784f209cc2a147f590be167c43a88468fe723b40eb893b0cdd133e267825c825b15ec32c8650824f04b4093865089bf23bc42b86c901f31a4c07c86a8882723cc20983ef0a06137a3f8c3ef04121b1435747ed87da16f23f2c40307c51f8e2db859883cf23b40f381f7085906be2bd81ae8fbf161c28b88c50c911186457846111e5028e04f80a303fd1f6634285a50d011f4e47783f1006e0a123e8c2030f7209723e7c57f0ca111c60d184708f9b214c42647cb8d0a1f1e2cd86808f1711643c5416182b624d40b047bb91e608e418882f4820f021c3b5815a820b041c08289008f7316bc2d58202827704ec0ff45a58b4a168410144d189a209723dbc7ed11e91ed61438951051512e62bf84b88f5f1a142d386808f53143432d879b8ca6261c327479388c211643394471814a1d9a0c5c46d08e219f20c3c1870316109a3c7c81f104208223c5c4610ce1179e1be85e68f0723cc3b8876b00ca12c23c0c22f044d1dfe01580a30266009a3bec11902bd1dee47b846d08861de60d481a703fd1dd6477802f0ed11dce11982268ee305f40c08426826f04c409b82e48edf07a40f9867a82430484088476d82ae24e40ac476b82fa0604103476991de08ec1fd82848ecf07f40f4813103c51d9629884fe86af0d5c3dc88f28d971bec3ce43538d961ec41a988f28d971ed447741518f621eb447788e707e200dc143414b82960544358423d847a1b2c4774763992a325c18b8c7f18c631b23b0c8f30f5a1482390c8ed0b361a1433c42b58e420ad4477475f91ce034448f80ca8ebb0194066475b98d231ea3accc4118ad1d5660a8c2a8657305461842d185a20caa3a4cb7517151d1e5ba8b9086670ccc5af461396962d7a2c8cb4b16c90c061808b388283050458a458f95fa2c522c5c141161d15e657e8b0e89d70ccc2c88b6086670ccc2c78b4c86670c042c58b3a86030be41998b2485f305041808b1082830be40a08afe89cb0db43e3405f841a027403181a100bd12b62f881930c250a7e43f84e4842b23344344213842a084a126c24d15160a7c2bc8aa285f3093417c84eb1519116e256845a8c6712b431945938b2618ca394ccfb1a151c9e67c8d0a8e4b33ec684472399f2342238dccdb19d51c6666d8ce88e2f32a41b747159912326a389cc8719351c466448c988e13321c64c470598be31da380cc6118e91bfe61b8c4c8ddb30e462646eb9872313a374c2551841094e5cb82528dcf2e6412946e596da2e02371cb6b17011b865b68b828dbf2d045ab46dd96862d62005c00b16611b6e0058b2e849b1b6c1268a668db7298c53d42e99aba0ba21b3cd5b05d10cc66ae8d6085ff356c6b0425784ae2c62160c257162d002e12b800b163509661608b0084af1b6c17f83670662096412b8aca8db70b0458246d985822c0a174cd5f05d112ae6a884aa88b7350422d46339a7e116a2ffcd3d0c65165669d8632895b345c25645939a2a12b22afcd130abd1636688855e86e3343c1b8436f996e0dba1b5ccb506d5131e65984c70b1a32fa263c4c7199509565f1825486c72f841b1435f97be0d7a195cbdb0655094e5d4825286532e9c19442fb974a0bea168cba105a116465a4858f966e162e5908333961a0c060a08afa85f32a8414f41418af20504199830115862a7c17c414182822bba2bcca8909d7298c53b427f93ee09fa1b9c9f504fd0ba61b982e90b1635aa174c2e91ae50dce1b984eb0b1635a2275c2e91ae112b62758d2b095a3482275c4eb1a69157e2af8d29095a347a2afc4eb1a650dc61b88d27095a34721b8c4eb1a610dbe1b7858d19850dbe2638cce86d70dac2c68cc086d7131c666425586d60dbc12a8bf086df16445ff436b8b1e30321b1c36306d609545f7436b8b222ff21b1c58f18150d7e1af836304aa2fb21b1c59117f50d7e2c78c0886570cac1af825517d50d7e2c88bf88657163c603425384a60cac2ff8bb68657164c5e2432986e20ca42ff8bb48653164c5e142fb86de0bec2ff8bb285f7164c5e042d186d60b442ff8bb085a3164c5df42c18582) (q (ReplayFast.packedGroup 6 0x163e36c858e941f16cc34b842c8ebb1d7447349eb8c0a27aa506c6fb0df2080a505c8b90ce9282636488570d25281e4508672940b025c4804a038c1e19c2500c1eb120127fe47b84950889205640a8ce493fb32941b549fb8f6e1f9c2224147828e27e6023802693ef080c04285810c0627d246fc8f70e62228430388de93eb15bc2b449f3833a08224f8c6d3103a08224f7c5b3103922f64508607117927b621a82028c6b0e041c181fe8a9723ac2a5863493d7140428a443581aa0304301843493d314ac2a047198e2e1c624e1c8ed0d2a1bec2d889c293cf1bcc47749df8a3a23d24edc9db13be24024b0c2f912c213dc4428b0a92bf3244263c95f1942131a4e1c61905c9187e13289c30c3d279634b86808c33186430b820293c7008400f80ff11cd278634b88e8902b08fc641881506d5277e61d89d91879277636186b693b730f461d82bb11e10af615d82bd1201276615e88f093ab1cec4ea49d7844a275616388f293a71be415f45078dea141a4e8c8f7088a257422549cf8a7e14f427c49cd8b721fac421446188c223aa4e5c1b314c218c24e4c139027a07fa067c0cf11cd264e43a80851085152e4c9854a8117022c10349c796b618945b18b78938b1634401c23f1005270e3d688ee93831d043a282028a2b1d1428a84fe937f053c0068271005a26ea4dec02d0509255629c82a6919b0fa446645fd96fe17f45ad8b628a3f0b1c236851e9257077c49581d6854f1d0c3e08646854b23c4153895505491dce12382c50ee524b639b892c937707fc293802689df33f467f83bf09dd26e60f4815a8a4723bc1f58522832b06540cc890093030f1c47a8207105e26024dbc23f19c926d62658306934f14fc29e8202934323cc11c82ee923f0d4c3d682f0917b22f444c43078612255418342ef91e60bd448f82ee90d31b54434499d91e608ec479835105e9266634b864893230d4c3cf406780ce239a4c7c3f11305262e30788a11131262630d88bb113126160018321040d260e01b81588a4723bc13285229303000c104497f8daa1ada4bec89f113125ce47783510fa525c643a896f8de623724b6c203082e1b5437786b68e431c84476496b8fae22e444c49698a7223a2390c6950e41259e08d815c8a7714fc23d41b38a7623a207cc6a901f206cc10440c9917619f2029c0c900a6032a489c3e50fc90ef647b81a3077923e616180a506c223e2483cb1d163e064c0cd820691970564038815a9053023c10347cb8d321f2a276c07909d9131647b845909892096017880b827a0562254c8f7117612a2318c24d15090bae47982eb12b60bb22c5c21904110c0631888ca84ff20a458588e704fe29d42c584f7120e0c02367c6310d9e244c6258c5d188a202a3ffc6310ffd1c5e367871686e318c41b844c78d9e131a36cc8290db10b4640f82d086bf207c1af4363903e0d8a374c81f0dd10b0641482c084b320a412c4141904a20a40a042579052095a199c829104a0cca275c829104a13aa4b0c829104a0c0217cc829104a0be2126c829104a093236fc00b0dbd1b7600586dc8b2718c42c9445b8c62116a319c6310c65157e318855e8b1b18c42c6471b92261c6a38cc9130e310dae367836a86df1b3c655836e92bf244c66b423f9226336211ec23d047e23ca01fc159007e057a4a9c145028e07fa2edc5db11d924c647681df12620782331c14d029e07fa330c85110aa240a0a5c6630cc20822077c6170c321a5447a85870296080c3dc80ef0599254615883791201253e0f4813f02b1253634c85b10d01033e06789150199251e356899d0d55022618d8089040d251621384b0864723bc01687b486370c6c1918900851723bc1598033051524f643a88f480cf019c475426f84d209bc0ff493b91da04e42cc49399176161c328493791e6319418b88a2926707f40ef42b1855e0ac4480492f8dea24b63d6879e9253309c4788c49189624963178c2f181e3062491c9130d9e337461388f1183630bc6258c5d18e2320c64a8ca506d63364672891b19c2335c2638ca1192231fc6368c5b12433114623862f181e1d5248dc63119ee232439486330b1a244625585950986244248cc64b13261922304c60911d5204642f88108c9b196c286864c8a8b125c2a24823904623d248bc36d05411b6e42b884c801720a436d800b110a2c2a005c2c10015244e66887b719a520a655f811b1581209613f88e6903f207c41488f28d9f239c367882511dd24466b182e88fe31fc4479490f8a66144427f490d91ee22ec3f38418921714dc26d84d09213239c05081e900560322483c64515f1153e09e855a807723cc281878d0a9d00a601d8029004d1eee1a5835512011df60be877c81a30d4c1a1863c809b221c3dd82068097012c02680d0920b22ec3f3889891ff080c04288fa91fb0db43e0830c91f714dc26d825c833b067424d48f986860cf2053c0a7014a1e7a472c8e911c714cc29b8202903723cc40d88ee901f20742c3880f010910d610184f90b0a10d2470c7dd1131156e015802681d303a4073855a91bf23dc45e867291bb217c24f48db805e009a030c06d00c106760ce86b091b3118c46bc451089d235647681e9027e076a469c077040d202e62d8c731906202a468c8bb0f9d233e15c820680d701ac03048cd87ca2402465ccf70e521ffc464cd0719da) (ReplayFast.packedGroup 6 0x2b3608b894e905b322c18e8c8c904f209c41689029597046c0af47f18cb619643f84ac988aa088a563c1bb02f612ea54cca970aa6150a54bc8ef005e009c14c828894bf0c5c631403d9536278c01e820694570e942a945958b2a130a502ca2b11e1024e142828901262812515c407056118c652f86308e0328ac54c870086032a641804961952e297c4b0425394562a64129491b9532246a367ca2b15321b3a491ca991456248a13fca5f152e09fa3ffca990ffd1d6651587588e0b28ac38244c9945613220a0ca5f02810cce52f8a97066513ae52f8a9709d50be652f82f8849b297c12644f7952e13da36fca970dbd002e54b800b16822d62255ca990955130e54c84c2958b28ac62d4ac3952e2cfa560ca971679259e5158c5c810315b408d89670102056255fc8f708a2118c35d47df93ee23d42c387d50fbd1fe634c84db1429047e32c87f88223045c08840ad823e044204ac3b5012a0ec405683b4957b23bc1a287d2815323dc22886bb01520ee2488ca990c66244255dc2c7145d2ae621388f29307215c47783fd10b2260a47ec7c11562232c1d288fc956f1f9c3204ab589aa133a559c6130e8f1d1c17d4ab1806e2aaa332c7e70cc92abe47b889f14052ab64ab82829557045c554c3fb02b10bce165873705e52a963798aa4954f1a5c30087ae954b1eb4496863d13aa110a551c8ef0de61502550c8ef07f60a0a503c8f70e6e281a54fc1e907fa1df44464a9991ea352c4638d4c8dbb2a5c59f86dc8bfb2da42fe418991ee1f9c3444187830e0624121478b88b223dc230878b136619ca090c11702412a5e599860916692a5647b82d9152711b45374a9198760ad461e4a6f91ee29bc221435786ae23ba547c043040d19d624b8674951b26dc67a4a8b91ee0dec544c8f708da1b024dec3511379134e42f84d2950716c4320414386a22a0a09dc1430275148e3a482d080f323bc10380330a45017e03c82c900bd230e2af84c711852a0e019828e924f0c2c493830c85ef109c16382f6950304640ae4a7f953a2a6c2b38565120529f6506884294c318c452fca5f0366298253dc46d058e1c5a53cc7ad14ef092c31e4a738bea30ca37bc6f10dee080a538c079060529be4b2844894db182c306820294d723d42c38875033929a647987ad09e9299e30489fe8b3b1bd42ce4a658a2e1dda4cfc5b90ad11f7e25d899f0935011635087de807b00f40228288901700ac405406f86421e240374a63807200dc3524a5d85f62de45c74a5b902e194a50fc2c503fd256e181895b0609147628e867c8e37045c1d8405585da015417a43298be2175a17dc71b05f5094e38d86e116d2094c5be86e917261bfc19484c90bea1c24619871918921c8c62e8a1f0ffd0b4638d82d094b31c6c19446e78e361b9a52bc71b04a5295647a88bb1335162e47988a10a4114764cb867480df162c103406980de01a40af430199da23d41b18cf506021ca467087ff19ba1474682437385ea0bc411a837294a7115c1114a518d42161c2868918949f239c018875e85970b2c39d88f291fb0db447e808b00a30c34028830286830d04161833c900711ec107899c8e03306461a8a4d0dd631743808c710e12320c38c8c950e4627f440187fe949b30d449449678ada259a21ec8f70e6e10f2525c8f70e8619f24d6c037129d1f863f089f490d72df42fe862510d504a6094897910c91ac647a86b1135a1ad2524c6a10b0e1952523c8e3054d260667e8cff10622602467cc3b187a08a44674a4586a61eb43e94a438c1e1f2a136c26d07d6290603a83b8947f136c40f4a3d8de61eb431e4a3b90a621bc42746158c22185410148c399c2230a347c6830d1e1a0251ccc3b0a4a30f251bc5850ad128d6379892c94670ff41fd89e7108928c63038904945f23dc4a5867c945b118422c86888e372e740f98b9a84af1c6c12b89431625095e12b8b2a92872c7458f8943161528ae6298c5105961cec479498199fa260467f4a298ac2158c1044a2788c2108c344440b8816126a4c8c3431321289619e8347067e24021bbc8e703fe028c1bb45358de61f5443a8857109d14c629885350405288e0c1817f12012636426898d108528862a186350221287e6388d05190633d464a89fd136d287657c858f164e2ca44428b0b0af1286e47680a503d213a647684e903b51aae47987b10d552866460867e91c322ec303889f11c11ade35f824b0d6d285e0d9847b0f39285604285d48c9f16cc0fe864e8eb73244649862318f21d6a26ec4dd11d1266e47a858710ea1ac24a5c2cb0e6e23ca40fc6a10599063605288e6831306240c684268dcb1a5c17246e18dca1b845b78b7116ce252c5ad47178c6a1164223436f91ee19c44cd8674847f1c5c11f435f86de08fa17dc2fb06bd0b061608b2a8e37095c596423f847e1c6a1b1c23f19cd09561b1881f04aa308a2fbc363183d17d61b18c1c86d7329c1b545f3862e23cc28d85f70be617d24fbc87511e907ce0f988e68a5714ac4fb4a1381a602fc37d899291bb21d43f388dc942323dc30480c8933b199c0ff85e70ee504ae09588f48ff718243fd48bd8e6222f2485c461133916762ce890a8fc716c43f14471892e11c23b2c60d0a021d9221ac0d9086926061e4898086fb0df416282330aa524ae49588ec928f251c479454f8142153a3dac7b511dd)))) (q (q (ReplayFast.packedGroup 6 0x103e4788245055a0aa2109cb1d163e241c10b85f0842331e45b3886b172629642fa8b6316f21bb46198b8f18920bec4b38c190e0a30bc3674099813201f420782110426104203bc0770b81185e43088f48bd331e463985be8bcb31b46708c7f12bd15261868309048a15222f1cb8f05f5176e27b8b5116c51706186805110510c0e26e881f11d10a261238302806b23bc01a82b3051116fe64187150ec61c644fe8723136e33d4682858d1221144e1fe884a89eb23dc30a843c89e307fc272c247044d0c6e18d806d061513863ea86da898323d43ea89871182215447a8661098222d424d447d88c60142205c12b13e50d3639189b710021ffa14fc8c10ff90a761e383c9040d085667e882319fd07ee62289fd158a26dc6368cf518fe341464888c3122107e66378c7f0eb6297c648407b80f6102447841298b0a27d2077c6390c6e07cc5654093834e048203dc07b012614e44744095914228c2049c8f500f6024c47585b1095e180407788f50da201ec04988eb012a18042d881a30ba223a2077c695101a2b5c34380ef11d1025630084af0b6204a41e985b10f5a1bcc3cf8601095e27dc54a87e7131628ec42788b71162216c04a869911d102563408683012a240a094c695101a2b5c34388e901df161c379821b0f7a1f0c2a68a3b14b502563de88e8812701ec2d886d107a20f2c1ea83d70d2a23ac300809301de025447840ef85ca23c40e6847c8127024c04a88f0812723d403d83d511ce27dc1e983d10da21a542d880f30b0e177447585bf157a291427888ef0fa60d6401b89730c020f2c14683d70ede1e7c478898f1196056c37d86f9080e046c1ba8197012628dc10b8463040617c41e185c0812b01ec29e88f507aa239c4fb83d10a261a542d880f30b0e177447585bf157a291427888ef0fa60d641a6803712e618041e583d7080e03bc37c8a0d145628dc08d8081012903be47a85b10d2a203426e89f701e614fc29c829d053e1f24270821509e218042c385dd0796213c3d281c9025223d42d88695101a13744fb80f30a7e14e414e829f0f9214f42788601115a03bc295840b0d8613d2094c86703f207ec45584e5021a04a456e45c18a0206922dfc6010d2a16c434284350f5e269c4e786f9109e16fc35e811f0c75152e16c8345014a0cf2289c8f10a26239c47783d5148a2af447583cb051a01ec368854b08da1e7c3d186fb0df229b4474829905260acc01b85b107960f541eb869905fa1dbc2a788fc8a9714e4474451391d201ec4758539154d13c641e89cf0f3d03be47a88c50b0e23c44fb87df0d62185c07786d5134e1e7a257c7ad0de61e9a20ac53105f90cb6289876485fb1a642ed899505f906c63f388b9131501ee03d88e8821b196c086407b8da223b420a81ab07aa239c03d8a4503d22b441eb81b1085a12bc37988f10c7a0f2c1eb83d107a60f543f280af11ce07a416c85530a8600ac4dc807d065912be0d581b107a20f2c1ea83d711e211f60d58a99152e0e920d8c3d10142149c1d281b0882b0f54473807b148a23b40f48ad10da20f441eb83d3125613c44e884150de6029a20ac3d511ce23bc3e9835908a20f2c1eb88ef140a00dc03e89b882f71d543ac40978d7e25fa03dc07b081223c203dc8ed0da2239c1e883d707a611f44fb83d507960f4447388f50da223b41e98ad100f6167c04b81a30b66161c475841508c222b41dc880d12ea03cc30485e302f623ac2d987a911d105ee104882f02f6086c474447d925606ac46a80a10a4e0e940d8c55311e105ee47a849b036212ec463817b089a1aba04bc46113a101ee03d840911e101ee03d86a111d101ee03d88eb012e23d42cf880d043623a20b8c17b02e213d210fc787043d10560d587ad06a623bc142802d08fa23c210dc4db09f21404487409780f62b4447683d113ee22a404b86a111d1025e47a85870b3e178c07985dd041217942f4819d1182231c45a84150362113456384f480f7167c47a88e707ae0f4c304892b0b66203403d88eb0c0a13e426d88e880f7167c4fb83d711ce0f4c304892b0b6623d42c385dd0bd2179407985e3015e2b4447686d107a20f2c1ea896f051a025c47586030c0a2834427885d0b8216fc2a58503041229ac46088b513a21054257845108aa029c10d807b12010cb616c8abf144a0cb41ad8ac9120106c60d8817109752b7647a88c513e2266a56dc6030c0a080a502c3cb07aa23bc502828c95b323bc1a2828495a323d447588a11461280e36388048da323d447b87e70da21a6c47546d191ee1f9c3688609087a23aa368c8e711da23dc3f383d507ae0f4c2cc80a511d2291431e86d115a219c2368c6f90df61854475469b91ee228450141d796de197c5b8407b83ae01ec278467f8d3619fa35ec6d10d7916062c08568824b178c10484d902492b5e34a868095ab16cc4954a2b8df614aa23eca2b0a85102e47a80f30b0e070c27288c10256102c23e86489123309c47888ef182218bc44847e18b5a16043f047df87aa0f441e583d30b7a16c447a89f70fbe161c462869501e61924287878e95a7220c103832199160c84646486190ca15dc0ce88610c91248661388f1183630bc49047c58f8a19fa4c2cc8b191a220c4c2851a8be317c42fc820895a322844754acf8c0e22ec33941e583ca23b246bc46511ad07960f281f503bd) (q (ReplayFast.packedGroup 6 0xb643798361081a101448e81db0bb2078c0b481f71372057c5128039022e09cc12e81ff09aa018431d8005153d19ae04c89f7007a16c431f463991ea23ac01e89f701322a0c47487e90b0e086c3fc84f88c0b18043184121825e0482137c03707f60d14137828e8ab306a447a85590fce23dc24b80990c0a23aa318c5310dc9181630088f50fd61fa42d88695134e0b922acc099007a2a0c47a421b8a221d9204cc8e7035223d447589f711da02940f480990fce23dc24b821b0c12181446a87f303ba13e42db85b3059a136c474421b91d623d404c87e711da06a447b849711ce07a405289f704360774419817703b623c210dc8f511d2161c3f486a11002086c50a409991ce06a401e88eb13ee0264304855911da23d424b86308ab323542db863e813306a4473803d013227dc47588ed0c7207a405284e90b6e1bcc42141db8fee1dfc03b409991d223ac0d488ed0c72239c47a8631014a27dc35081db013223b42ac88f0813323b40f4813d005602620edc8f50b0e19aa04cc1610132076a335c8f50dba1764328865b0cd51b7647681e9014a23540ee85b701e519ae47a87cf13e518ee3d487cf041118e624b8671114223da128c97704a118c647b88a1159d176646388bb0bb106de09881b71165176647b82d914dd158638e86a48613132c18445598fee01da2a5c219119d13ae42b87d5109510c657c883c864b33f467f84e307920f1c2ac4321800a28a2168c8ed125610b40508542835300f437987ad0c7a23a2049c12f0125017647b82d9152a1dec0d4805c83cb23dc0d1849714dd012e1808ac51146131a01ec8f511d6025401e88eb0c02012c0f288e904a71a5c2ec41e58b6200f20efc36319e9012e47788e711ee00f447a804b0c76064c478404b807a012c29c88e88097077c01e88eb0cd619a402588f083bf00f4475860115ae16c401e419386c2098c2a5404b91de0fec473803711ee18044fb82910f621e8c3cf836d0dfa0a3414982990a9e01dc02581930a02165c47441938df60fec0f4803711ee23d450684f9041e28dc1d2811b14de243c0ab846d0262064a025c6fd11ce23bc1fd828d0532153c03b829303d200dc0e981d511962aac1ba83a500960184218875a807b23d4475809511da23dc01e849711de23c41b082630a96239a045c2d104261ac43a44077835a06ac2a18635122100f647783fb0c7223ac5a28c7911e2239c53a8631006e28741488ac106a60d445a7803d18c623bc478862f184e327469c8b870c4a304447a8af904b2095c5618b530dba34344748a851002077c54e8a9b0ac61584271863d193a189467688f51a1a1bec50684f90c0628dc094856b19ba146c129403d91ee23bc1fd88f111ce00dc148835311da07a453a8c9d0c7234e45c388eb0c4a33b447a8b451a1a23a454288010c7a283437e820f0fd6180c51b8035051a022c094811b052633740ac880b02ae00f41d2807708da207c4b284e51391077e6088af904b2095c36e8ac316a61b845c38a570dd2309c47788f10c5e1bfc2fe8b9314b217d46198c4912ce1c1469c88f711da25842c88b79171e0bec4488ac518e6320c38a876313fa0d7c18084c703f2246c16887490c262d6c23681a314de0b1c16e82db18c6272463681e518fe32446458c8d11060c844168325120e13ac5858855081a101450081de8da304c401b81e90da224aa094c60302510ed61da8965075d246e60888ef11e2309c317817a8c7323bc47588f711da18e40d181ab0b6e23a440088e7006e07a40b08099085a149c00080848eb723bc01b86fd051a23c414c875b137624461d284e48ddb00040ec46398b6e23dc4768639092e2354473409982d2026231cc91111d100f66088af904b2095c36e8ac316a61b8452b86e9049a28745608b4f0bfa2e4c52c85f511de23c431786ed184e30cc62489670e0a0fec63c8b5b138e2e3c17d8891158a31cc2f48c8319fa33fc38a8763078e0f2438c89fd007a26dc4b0891b0c2633843a48638922323bc1fd88eb1002239c01b89110c7a0d4c14888f092231be4042490f83d2217247ec8ed0a4e166246ac8ed014a1662461c02b11cd22c661787fc915327840d980a505c9219e511816090c31eb4379879e863b322c646831d064a240242ec037155121560bc8b0a907b13dc4b0848d163920a6042863e864f2e4c52c406f864e01ba045c297051a239a024c0490115208e5938ac085230a441424821908e26bc421475b81421d6a256c4ad163d207e16e8a70900314042cb47fd988a2b123efc03713711f260d98a348f0f0864514429185220a0a30bc04f00b20c1a0c9c6fb0df216dc47a86950b0e207430c85dd0c2e064c463837500a20b7416d83a51392083c4d389c288fb1dac23e8a228eb723bc1338a968db700e401b869280ef0ec41d7843100ed1b460b4815a8b2f18144874195991632345698325063a065212fc2ad04bd15fe66e892912ce31c463c8c830e2a1c6467688f51242248c5628c8b191a220c2f4878d13010a7614e8cfe8ae315fc41085710cb2165a361c4f716a11ac627b86128a930b0c21385488ccb322c646888300dd18ee24b866511ed18e616884c70eaa1d640fc406f8f1a01ba21dc085087518de30985228be331145628c6c857330ec15c8c3c8b832484562441189b2175a057c0f30815026605789f70131) (ReplayFast.packedGroup 6 0x2d6c6138c2f011633f467f8831105e0f241e3898504261c2427b871907721d54490883d19061d8c4fe8301098e19d40ed495991e22564476813f0c6e262c39d893911ea21f41e888e70aa607a416885b3059a13742a7854311fa23a410784db0495262e31b873711ed24e631b85b50b5a092a253c8f51176161c253893901e625e6087812692ef0d6441049738d2a07cc33c4967919e085c51c48b18e7e1cf4445882890ff2d3c4e3463780f600f224dc8f1184e18bc458419d8ffa16fa093c49b033a049c10443b996b618da0fdcc950e4630bc0fd433191d22a141dc42e986620ba23bdc6f3108d105629c877a8423084420a82088cb31a5430086588d4b2b4c0ca887e81e303c435240b181620de24b2c7e104a9156601b8558926f039c349493591da04fc50d48e58bee30ca2a5c54b147119662bd865911c924ce34a85af09b60b3240cc7b91031248e3e18a18824725e432941138246044c32586530e2e18242244921984e23c460d87f9185e303c31787fc923701ec01e491582de1ee4336815a9223150c0f481e28bd316442f4466d83e607a433648ff9196081a1b3c58703390bfe17f83668cdb23b430086950cd9239632989790259237e4e385e28bdf2a745148a9a8bdb17b42f78902917b09342bc48b398922002451c8ed026224ca31bc8eb168a189431b489787a600f244ac3d3007916fe41e85be9123321464a47f986561b74613875486e334041b842fb8d7e0bea357c7ad14d225d435747a38f8214e43d144ad895a2c72216c9c908590dce479835106e5004e00b801314411bbe06980bf0ff11ade37780d90d6d1b9e008800f137d0956373825490ab295c12a46e98dce1ba2255ca570dd10cc6255833085ff12ac17f470592ce1c1241ec96718e520064b38c7085830b04561425784ae2b0a3f0cb9514b11f6e5948ac08e2f231c47a46318c6223b2302c60511d903be44a80ee8def1c5c47b46a3941a23fa20ac41511e5084610888f2853f1a8c14f425384a623b217ec2fd11d914ae56788f689af26f447744d58a72290a240c7391001024e1c18092876b120426a41298fb604a20fcc6030fc1076e0fc8936808b13e4101852b076a180c08d8a36807b00f44fb88f5008a076c26b86f3139e14fc29e89cd0ded135e0ed803d0ef623a2120c5850481133e26b84ce86432a7454d832101fd20b605289e10cf5209e4138cfe8483145c4cc42278482089a261cc3b187a08a42618d04903f07cc0f486768eff04cc09781fe853b0a7467e439d970a178a171c8c50d2a0e72148c2e3052119fe34a85458c021a02170c8bf0cfd0a4617086350125076e02281db0a7223a20edc8f111de0fec01e88ef11ce00dc14883450f621e8c3e088e882ef2de43a3404591ea00f4476804502621dfc47381e902ee07f42a288ed03fa07a4098847103b610b22a2c8f711721f9c2a28a3d11d105de01e817711be23aa0edc8e903661e920bbc8f5007a231447688e703d21dfc022813111d2145c0bb81db092e029446a8a0f0c1219242c2881f11d223d43f488e2903f1bcc04b88e483b71eb4379863c82ef1dfc01e88e7008a23a447681310f4a125c46a80a5106605dc0ed88f08f4b1eb43e087a28d3b1a944d1869c8a8b286c49886090a891e1e22c89d08eff23bc4768045026205bc47381e9006e05823bdc7c1095d1d9622c82d313f51bde37b8097040519d63ac8c3b187a08a4261c72b0649128627b85908257084c27b4045807a04ac25088e711ea1f9c4fb88e9147a011433a88e9147a23d445c84c28ceb286c2db863e8bab1eb437987a4808b23d402285870d4216d426d85d489871f9c4768675114223aa250c03d094204ac37987ad0c7a23a2250c8ed0986128447444c391ee125c0d18a94894323d43a488ea825723d409587e7007a22f4475404591ea01143ad84a0825723ac47b88ef11da239c095819311e104ae47488ef11ce00dc478812b0df2130c31e412b91de23d401b88f1007a1f044fb8765010a0fec14887b10f4a1bec50684f911ea231428b86a10c062924095865b15b91d9647785330f460d4c1fd82908eb723d446286d50fd2266a3a4c8c50a2e1a841cec58712310dae44b836a872f0e5c1ce815d82be24540ae46e5943a2b0236ecc47158914a647380370a52032c0f486788327125c0c9466b83d204e455846398a7a28322ffc5b115ad17a63128b788ab30d1414744c386a60fec148443186ea0a3a045c92912ce23c463c85e90d9e2b1454882b9011624821dcc4f708622c7a1d9ca9d15361e1c07f437188b60dc425585ff0662130c17443598df61be4295421b91de00dc1ac83ff05210846362878914d102661dc8935076500f647588f50132084401e88e8842323dc3f3869a83531edc541403d843623d401e80990ab206a447582d90de627dc4e68210882b140c3c6894682af046c0ab42fb88c2116429042118b622a0c3db87e70fd20ef420a404b8dfe13245ad8b670c4a2df466e8ced11ea31e45a789c7172a29642fa8c331892259c6388c830e2a1c641088b8f19fa33fc17d8831079230644c28c2f192a31144fe804a8437086c47444d587f211541a381f10445086e31c88f511d6025401e855911ce06a416c86f313ee02644e686010d2e086c33587b70fd213e455f8531057e04dc172876f108e22a447883fd0416))) (q (ReplayFast.packedGroup 6 0xabc14982ad08fa055a022c8eb007a01ec01e872d11d2011447a407b806a23bc01b89f7009623a434b86010e6a1ce429c8137122901160bc803d0e76062437989f70096180403d818d076a1a5c01a87350e7214e415f863f11521dbc09b8519008a13e43be80a904162ad44788405081a0d8433a85430bb2078c31d817503ee00140888a25111a07fc14d831a80f71cfc39e82bf00f5063634b87350e72269429c89230de60afc31f87a10ef613e43de885b10a62ad447588170c021a043418903114e22d4328863b1012087a0c4c035081223c20bcc8eb11ee22844fb804b11ea05be47b861b11760622025c035110a2be40ed8a610b1e208c5c38ced11ea063447688eb168a2d3c4e385e30096125424b88950e6e1cb439a87391a7231e40bc88ed006a04c41fd816f0fbe239a0bcc8ef181e30640cd88e7170e221457c8a610b1e208c5ad825904ae2d545b3886b064e23ac5a28b4f138e178c2fb8a4d00161b8412a8c350dd61c1431f84f904161fac379817919ba327468688ed0262006c47488e3156a0c942df8c27185e1ff461e84db099905e60948a0d104101ee445863e8097239c01e872d18f21cdc69c82b91a1a2e1c01a888515f2076c530858f10462d6c12c825716aa2d9c435832711d62d145a789c70bc617dc00586e104aa23d40c688ed026207a454288f1184e24740ce8c33009623bc60786eb125232742758c190e0a337403d83b902f205bc4198161016629d454d89608037006c14f42b9806a1024478429f80320074440422998921c120edc8f70e6e00f203dcced11ea1fe43aa883d19061c543b1871913fa0c044db84c719ea076c394875909861ffa01ec07b007906e647583330c4a148a0c6c18d0e721cd4042404b91da23543fb804a833b24741fd88ed0cd606740d68473009506360c6803c833b1b44476418d806a1024478410b93c60a7201ac8eb11ea21f431b803502161cd40428603049628fc474412b892a1cdc47b407781d61a4a028c8f50fce129a01ac0350c6e1ce439a87b900a21744474405180a218dc39c80350e6a1ee447388f510fa01dc0e9890f023604ac49988e880ef18dc39c80350e6a1ee434a88e703d2014447a887d11e20fec03b893311d101de39b88f711ea04ac0ce811b1049014647a805110fa00d431b873911de2a0c27c893311d1014631b8739006a1cd43dc88f510fa0f5c1e588e700a201dc49988e880ef04ac08d89ad12e6263a028c8e7006a0f541e883d311ea21f434a86370e721cd43dc82cd09ba1cdc47b89a50e7623bc37988eb11e20144463844300961744474405191de1a5447a80f3059a15dc077811f106e13e436289368097153c03b40458f320b9201ac0350d4223a201ac8eb0c4a2d6c57c825904ae2d145a98b6716fa002c3718b87064e095447a887d0c6e262c476818d092e1ce449c84950e6e34e4396873500960fec64e873b16162c4c16688f1184e18bc37f88e909b613e44218829006a1bf414b828d11cd00d647a82cd11e218bc61384dd01e625dc66e8c791a1a161c67680ef1086284c41488c70dfa0114608840f006a17d41928c3318921c142df849b1832178c4e38b4f1046084c483882f00a2092425d418d831a1a84474418d91ea21f449c82cd09ba03cc475818d0c6e1cdc39c804b13161cec476858711e223a426d87a909f204ac205884b02361c5c1fe819d14de04f413388250372236a0cec7370e721cec47a824b09f2083c077871714de06b42398076831b063435088e8831b012c1f888ed0c6e24e447a887d059a239c4d6811b0256136c474412b8e72092c27c85808097262c49c8b8711da23d443e863711de303c0258495092e18fc68688b1193a1f543f5872d04960674475862516b62be412c8257168a2d4c5b38b7d064e17d400586e3095631e466e8d390f6e33b447a8b0b16260b3426d88f1184e2a1c619824d0dd615e43ed8b4f138e178c60c8929185e1c140c68717100e113467f8c630b7e15fc3fe83b915220ae4095419d8d4223a20cdc1e911cd063607985870c921944432810f09c628e40ce40ef91ea161c079808b8c9225e4328404b92b223c447588ef0c6e262c39d893911da23d443e85870e6a1ce44d286f300961e443cc829f1326146442384f910b6214c105818d099e19d42a185d90fe616cc166865101ce047c40b86c50ac1012e64e893911ea21f44ac88ef09d6337431b872d131622c469c8d0d11e2303c5c388eb0c4a2d6c57c825904ae2d145a98b6716fa0c9c2fa800b0dc612ac5858b1300961a84543824d0af21f6c5a789c70bc630645268c350dd61c141e3404b993a256431b88f1181e2e1c5ad8af904b2095c00588eb0c4a1b8c2558b4516a6262c49c88ed11ea21f42c38b0b162603cc2ee804b14c215e2025c8f510fa23bc2758cdd0e5a22c469c8d0d181e23ac3128b5b16ce2df419385f5168a1cec2c38ced0fb62d3c4e385e31832293461a86eb0e0a03bc09e8c27185e022c19284e30452196c025865118c61c5c37b81ad14dd03be60788eb0c4a2d6c5b38b7d064e17d45a28b4f138e178c60c8a4d186a1bac38288f510fa23bc2758cdd0e5a22c469c8d0d0b0e33b46138c2f011633f419284e30452066c32d85030096194463187170ea611341c480ee8ceb09cc27243c7981e306463c88eb0c4a2d144778ced11ea) (q (ReplayFast.packedGroup 6 0x116402642f191e601941784837840e1dac01889b886cf0d9c47a437386e6056a418c8f308c208ec175447d88fa23d2197c32f06a618f2416c8e30a0e1e8200cc8e70032007401884bb149d20a631a81ff074a1d4e11884e48c93046c2b6885c821f194408786488c97194c3a9864a904f23dc3eb8aae8ce719cc56a8918812f1fa404b48258de620922d3c685139e17fa016c0a1005a0f1a10fc8ed0b4e209429c86f90df6087a412c5a70c61186e30d89e49033150c227419b833623d2321c0530c861ed23eec1a3044723ac5a2887e83db07b411146218fba1882409c1310fbd175639685d48a0b1c5c2828918901306ac088480791d62d143ffcb5b0c4a2aca3fcc8f70a861312310c89f0c4116f633385bc8fe707fc2f381108c5b161451b862d0ca11f4629c88e88f2b05f408c816289db13b40ff46b991da27242cc467d91721e544cb867c8b7f13b44ce40e98a2e03a22abc8f70fba155a23bc5b10b7d0ebe05a80b905d9052e475800507820ebc23b811b02961ae23bac8ef04e21dd2120c46304811f3608c817d02b9007e00f801912961cdc55c83068d571aac11e82848f3300bc46545ef81c603842f788e88eb3080c26d87d085830b0458e825704b22be44a08b1e8c7f274c3ac41378d2e04da268c50709a11586060863e853f098c14f43c7802215820c4c0c1078d035e06b81888e6706cc416473186f61edc49e84d286030c044784013801e004a0c6c18d11d1086e132821a8e5f1a7c49142e190f60b8204bc72f012d06c639881b08c4323dc34489ab0ce10fbe2d5862080c30b740d6809d00c107c60f883ee8247048c328455385b6154a1dcc36d077109e613c88128097012c476432d8e660cb235bc0d30d6d076e0ed86e48f2b282c47b477d803a006448347778046007c48347598b760afc2dc824b13b9128e3e1887309451abe43687cc898f1ef423d84c70f4e0ede3d585ce866b1dac0ae4273884e249a0d3c6af11e500fe1db803f02bd017602e827711e1017602e88ef04c623c202ec339067601740d388ed11e209cc13c8849107e24ec47341a780ba0ce419a87590eee23dc2368443034e212447847778b622adc47a405d8eee005419c800d00ba16c455b88f48eef005400683390676017447a8015001a23b441f8ab70fc6239a3acc7b7150623d22bac8f7117615d22a8c7170aa11d4e30487171112110a10fc21f11d9001e00382b08e7f23c4154891d055501ee03d88f68e7b23c437e821b13cd1cae476849912691ca61bd87ec8e3f183c44f8688807f00fc46944158e5a1052318c631108d0bc618a82f08e3b215c01b88ee8e2b0fc43ef470186da0d84323404980aa012417a41e591ee0b640f246f5902e18043cd443f90ae15021c3c8230c8a1b921c2c385070e10fc47e45bf8faa16fa20cc8f70c0e22ec20c46d390ea1f9c4b746218c420f82349c5850d251b46307897c84db08ec13646cf8f7a240a20bc73711e608e420b46b391d61254476860f11d216c42e846938e8625b21b9c77106e513fe09a84fe8d1f11ec470467987da1c6a33bc06303fd19d644f874312d519ce34b89188c7f160c40c463792ae0a8a25ec8ef0d9223bc42b84bc87df0d541f7447988f218c64d888448c070fb456643d7845e180a127c3d70e3a093a301c47309c9154e1c28552818f239c032834b01fa031a2f4c8e706a2014a2dfc875109516a65068a768a1723b40f4850a8b0307fc23985608aff180c2c0456192a627e22a2c6f30f42239c032891e8a5f2d3c5b4886a885b23b40f4842c89a3080c47184d089ff0fb43be44eb87fa217c0af410791ce23bc01b8053020d133e30684fe899b209c67e43498692239a263c8f708f619c209bc601026d032647b861b0191130e16582c30c7912ee0b088cb151d129e47b87430a5d126e304860f0b3111f647b88b91495105e4a5831105dd103e21382ee881b16c451d868f1205102e213877115010fbe1fc88a487af205c38f824e87ab14e419e43d18f5a141c31e43cb94820ec21e3c417146d0ee612482a0867b1a5c2a243338a722a9a16bc2d70ce90c06156830086371324384429f86c20b6414f4301848a0aaa173c8f70c1e10f2172c8f70c1e0ae6450807a855f052424c83e2823b23bc37a85a88027045408e8012853f028c1a2833c853714f44f542978f8214e432342938a2e0fbc36988c50eed09062348900843f1a14536867684370fc42de41db8b1e1914411418d8d2e0b9a0c4c41712fd05e61b0833c82a72d145a785e911d501ee33989b30ce1012e33b897b0cf100d601a88ea808b2de43f0403591ce05e401a86f311de0fec03d403591d6063447889f7009600d447a8409008a062424b8601139a05e40ed884302a618c447441db8b76092a0c6c18d11ce00d4478840913ee012c0bc87350e720afc42383fd00f5063601a89f7009605e4478840911ea0634474419d8f6e210a0cdc6b3130e12ea0c4c1790e6e23da0bcc897008905d64628240808b27dc0258189008a0ff41fd88ef0b621dea0abcc330dd6132460c8c2f0d9e055c3808c3b187a0864395851a82af30cc37584c918321c046178883119e1b3a054c669108501164738045031200d447888f50faa10340bc803d0e7627dc025872d0e6a1ce415f863f104223bc10d86fd0df628343ca8037051a186451b881f052e) (ReplayFast.packedGroup 6 0x126447c478787d609944d68037023210c23c2c37502851bae4368853109d1b466458785191919b654488f28bc7149c1e3c1ff0cce00ac1e344a988f612a22e8ca0911dd0f6e2da86fb11f50b2e165873707b6249a274c13f09d115ce2a184950d99159e2e888ec8acb2c2c32287c489cb14bc19343a987460ea456c43ff9176181c3f384350ae50f6e18888f2879f16c443a884e873b1bf41fe83cf0a810cc62d88534845b1f5c36841eb83d6120c1ff8a52839b1bac6138c32808f23ac4128a85049a1b943c388e90bc6239c3e98af90c1229d419889610af22a7454d8b0b0ace1594478886b045a003400881330056011c2e885ff034607342c089bb0d0e23bc37e87ff11e908b643588f1150a2be412686e50f0e178c3e9882514ea258454e88e9153615942b38609073a005411686fd08e623bc2e885ff03461a1c3ff88f4845b20945428af9049a1b943c383db0bc61f4c4738a7512c20cc42bc8b0b11e221ac445839d002a16c433689e311d2182427288f510ea17440e58829045a23bc07f876b112a1dea3ffc5b110ea1cbc3188853102e1ffc4814895823213aa445ca85049a1b9416d839c90d72a1412686e50bc614e44744825950a0934372878715f221ac542824d0dca209430489490bc61744474486b961615e453a8330904b2a1412686e511d2178c3e983db0c1223c42e881ad0cce1fb23ffc8b50aed1f7628884f8851307fc1d282888fb329842bc47d3801e005c1ce47c787320e7c0ae417582ea27021edc8f5150a093437285e30f0e1f1c3db87d307b61edc1bd851287b71f6437e83db00611f664738011001a272401589b9150a093457c854f02da2c2c2bc8a7506611f4e542824d0dca23a42f186090ba1144e43a85b10a251f26125891a8ba316c42e847c787021f1a2f1c8ed170e1f742f147c7873a2984372439d8a860e743bc82228f8b2c4c411478791d62d140a985e30ffe068c5c2478191e6090c1774773941a13e401844d78d2a1f1a138c8ef04e2135a321c73b05b218f21cdc0cb010e190a097c1a31145041e083812f02660e6a377c27704c623bc34fc7e7150508060fa8201120112ee0658053097519ee47686970cf503a606988e90d421a8c3e080e88d1b2d9c5be443f8de610fa115c85704550c3e1ae830f124d19f6346868084e70b0c139422f91de027429383e7045e1f4a339c48102522832310c6f309c1152637e82651041055e34181568a13091c3c044c382361db2115c71d07fa08ac477444f8cfa23da206c3fd07e2212a19dc209023e143c32a422b955a0cea113c22b044d0cee1fe871d050909764378851109507563d089a90f3d074637988570c6104a62dc8128837b22fc34f88730f8901a631088f6804b009403483810706149c473406980d223dc30788ea824f0d842a441158e2e289a034c8e911ea00943db81d1037a23ac47380a1013a18d417388f311e201a401288e7014202742f387b7150501a6477806911d606cc3e54069956211cc4034025804a23a2018c5b110ea210a012c8f1037a06cc0e88115004a23bc473809d08e62ac455388ea804b045419d88f10b6223a447388eb039a075401288f30c56183c08a812700d21ef43e188f50dfa06cc12e80310d0a2532018c2750a4e180c05c803084bb1f9c30782c70986106c3d9840c804b0454093827500d2009437e81d503a207340d9892d0c3e0b7c39a8739059623ac30084430d2e1f6438b88e7013a149c3f9820f0c06162412580390ce6153412e412780d21ef43e188f5022a1bf40ea81cd036618c4429885b024e07340ea862b156e23d2093c8f30f92218447b82df154a23ac3008717102e15da034c8f5022a009437e81d5039a06cc32387a1044a0b2c1a988f311ce02744748069089e1bf411288f30c8e049c2ce880280d318ac284874b00620afc55b4031813a23cc01281d1039a06f413a899d07da1fcc3018069016a00c44a2462b8f0e23da263c68511d5113e42f8824824f23dc4eb8225098a23ca08ac8e9022a23cc0ea81cd024e23dc22c89d0824f23c408a88f303aa07440e688e70142027443588eb0ee607fc47a88f30366044422781b30b621a5c30788f51176162432887a9041e1f9c379861b0c56241423d8ab510ea049a227c1110b12083c30784a30fce1bcc2278121083616c44a6887514761a0c34386ef098e240a435c8e7022a23cc403c8ef06a200dc3b4444f88b20b1c227474787d610241f1444f88da113a348c23305ad045608a88e689e313e451b43a182fa058214ac961168a184c53081db02a623ac0eb8746822b04540ea81cd07fa23c4278873b0e6e1cd439c8445057e0e8427288f50a4e083c506829489e3029408a81b310c20fec477429587da18c20abc6910529045608a88eb11ee1cdc17288f4822b029447481d503a223c40de81cd0142027454289cb022a055c0d988e9154e23aa0abc66b1051045636c8257001632740d988ef181e28d43d688610de6105447b8d390e761cd439c822518f22a944788c27088a0afc3e187bd08da23ac5a2845916b623d46768b5318c62a9c34b833d16ce1b8457c86e50d061a1c53a886b169e133437489c70fc217d408a8159007202cc25e8a9b19ba258440381571a1a1fb4406854d0a09045608b83a709e102b608a80ac91131bec12e487f8492295243ec8f310cb))))) (q (q (q (ReplayFast.packedGroup 6 0x29c16588e6814f07942cd88f30e6e23d43f388eb014e068c34d40a791ea166c47981e50e6e23ac3f380a705b21a6a053c8e703d204fc24c859b004a078c0f2827711e61cdc47a888b05ca0cfc1a3837b11ae029a2cdc72b11cd164628386bd04050c8e477832305321b9a157c27708120aba092c6990b3604920f2c8f708da07922c7c14f0051162e0d182668af312541bd83e28ac318240d1843d11d513c637d84f114190dde1bb88230fb6250c3ec455991da16c417e446b91d6189452e446588ca11ac158453184121e3c501452d910a208a00ec361003a091413945298f7a1eac3d344bf8b9e12fc344451f910a1ac2093c18102fa049a18fc8f305860132038c71500e2263a18cc76b06320c7c511451d8d921eb4354424d849a208c3ed8943117914264548b130fb6159457c88bc8a0b0e1c361864515f1139636f84e489ef0f5c1ec86e1114e22c20a0c8a9028113d6625880089cf312c41e449b98961c12248cc49107907362fb81cc890f17dc61a441b8bea0732200c5f518690b061608b5287c30b045aa400b8582002a12bc25716a50f6612b8b5487af095c00543cf92c216421e6c9610c250e1e4b08b5086ef29842c7435794c21b62126c24d0b1d02be05788f4869f04c441b433d8c02169a00ac01507ad0ce61328746866f11cc414432f8a621d6218ec0d90ac10c061f68a32859709dc3e9427f8e6e0252137c7430595099e28f8a8a825f04bc47642558e3e23da111c8a110610836130875284030e0c404402d84ce00b20f5c46d0a09007e3a1801e831318740c440d781a6035a0edc51d11ed040e1a781ea812f1bc404b4013828a004a053c9130401001e4748103004a029c081820d04aa001c47b81db1822088c0d18767092a1bcc2d888f5150618c43f587b70e1e0f6c53c866c8447083453086d904ae1b945aa8795114e088c4b2425594c21b6412b86e516aa1e5400388f708e2229c1118964841b0ccc47441538f8227043d3410391d218042d88252814f298436c825716162c4c1c387950206029c4748a8514c22c2c13f89e30bde12b427b857915f21a142cd833c82070d5c0a98964814f14e447440758fae1062029c5390c1e106c02984a30d9d014e481802f8f561292003c00711da183c3908007170a2be412c825700162d145a986e110aa0c9c2978a610dc9001e542824d000e23a436c8257063a2d145a988a704aa0c9c3f08b8704461354372400791e2076c60888b9150a093436c825700a61b943ca8b5500ea2a1412686d904ae014c3728b550f2a07a401b802f06a2001c474813f07e214b446580a7004a2e1c42a8327168a14ba053c4e909361a642d8852880eb1bcc03a803111e901d65c38855064e2d14297405383b6304437988dd11e900be0ed8c110de622e447488f30e6e1eb431e834511e61eb43798737014e00dc0f480750e0e150439583cf11e9001e0ed8c110de622e4474800711d2076c60883df07b21e1c47980531296017c47885090206083c0ed8c1111d21e1c479805300be252c1ec83df11722a1412686d904ae142429385ab005e2e1c5858b13070e1e545aa8855064e2d14297410388f6082c2ce866b03fd001e2a087070e1600dc0f488f102061bcc2a0870b06021bcc2a0870f07b6211433588530e16216c2008339065e000400388f50b5a2ada003c47b0c7a0cdc24b8487092213d430a88e3040623cc33887a7041a08ec44d890b0f861ef413789030626001c478432f814a0d4433581e9006e08ec2ac82ad097604f41bb43018c7a1d2c3a6899311e9040e47988a10e6e1d8419780a7020501d6081858a80a7076c60888e90f0e0f641ef83cd07a6125424c86f3117218f438683db00ea076c60886f30002014c293866b11ba23d2029c1db182223a43c388f306a20f641e68495117200dc0f480530c0e19c427381190b5e23c203ac6150ce2172c273811b00ea0c042d683e111e90c06479823b06a2238c478864706da20c418080650f0a081a3c3c499025628f2272c6e109c916be24a843d11e60d4413283f1006e0dd411d828e8b57125449f88e90c1e135434c81bf05ce1c544c788f3006e01c41a888f10a5216bc2d5847b0ce220c4032823b0f0d14a613283f10a5210c60298043046a10c2274c1e909d122e63f388f491630c9c42a44e589ca2152422c59f10be1bcc42248a9849a1b621abcb5516a217f20edc35704b2095c0058b4516a61b84374852f14c2076a453cb5b0c4a1a322d0c517118a29222b6c60101aa16842b6818889af1a1430084d7114d0a3611b828c8f2b002c5aa86e08b8f0fec3ca435786ae2be447586850c0217fc29c88e886af298436c825700162e1c25586e1168a2d4a162c2c50a110c765ad800b0dc61b843128b4716a506563f38a1283232834427418f832a063c0c8831c809707cc0f4804a819b239c2e3835701991a7634e88ee914f14e447448a587fa1f323f9c8f30622268209dc13b0fe5228e34a85dc893b0e6c08c876c85bf1cdc16f40d781b2127406b440f91e60b1c2074235846a0fc447f467d8c021a0c33e47558c021a5c3d4451f8d66147a15bc8f1056e0aaa36ec9d5129623da2c0c6dd184e1d52028c8f510ea0142017c1ff005e160244bc8c514c92256476861904a5222e012817890d709940a48746904b161c47a47ff91ee0b9c4d98a068fa7) (ReplayFast.packedGroup 6 0x147a1b3c87506cd019e03384e6869b23a4300856682af030406985bb0c09021e47388ef006e0fec0ab8263068a021a14fc5470da20d32010c0e300420a7a1a6c5ed0be509a6134811485e304c40f4834c85cf01cc18a8306846300b44798351058e0cdc0dfc01310f9060613c82e701261de41ee412786ea06fc1034115806e0fec1188ad8803b0d0c1618127030205f408a82f10039110e47a82e511e61f9c47388f115060f4a1f7cb63070e0fbc361440b83d200dc2e3401d803a081a1b9c8f3006e0dca200c78302c1017647388ef068a00dc02e849c82af239c1a2803707f62ac405184ba805f183c0ab40238f7a00ba010c0230042026a06dc0db01ba029a071c0e301ca029a05bc0b702c10f4603182f280d323dc307806884ab23dc45d825481eb147447740f181ea03c21d9c5390cf50d3647982c706a200dc1fd82c90036102a14fc3b3079909261638427060d078e4fe8d39069903b607684d911d103b647488f50802239c1e888ef0faa14e401b84dd0c02120434b8137066604a4339876f053e08943de87c30a9a112c0f1825301da18fc124844310ba0eb43e4444b8d2e18043ea88ad0eaa1e6c3c7811f0cba195c36383fb0cc2130c402429f8c0214e434b876f066604dc24088f1006e064c12982bf00022aac14f444391e20db431b89168803239c1e888f307a623c21f7c77706410f7605184ec843f216410f43d391de00dc1a8823b100e255c55043d1866223d21e3c50d0c950f0e125859083c707f40f480250346078a1dec4a108d50dfe2c48200868f1604636433f962614b219cc1a3004a1d9a197c60f11ed0a4613c8290802f183c33a4015858e005c1c08014865709dc24987288133119423a408f811e0262191c7fd09cd015e02b84b080f3341460c8cf500f22052188c03d056f23cc1a88063056d0c16472821685fb306403c42f58d861282173c3810d210b9639b809480f3121c03c405391de08ec3ba805285bf0e0c38d425591ee1f5c12a42c991e608ec22c82f4856f23cc11d845905d90aae1fe83ed0a81088e39b8898842f22cc49284f4840708ec14741ff8f6e11f20f9c8ed0a720bf20e7c3ed0f9906fe0c0804100b506462318453088d062e4538b470a5d057e60c8400829f0dec19c414d860a2574185414b84060afc51b413b91e60fb43e688648257306c195412586a2088a088c4591031041639d8737088503361648a1e815b21cc50c40a7947223bc31788f08137233c478408d80ce126a041c3770aca2be203dcb0b0a1101e627a8067984e30ba01ec02d03fd003e47a803d092a003c479812b05ca23aa007c8e9007a125447b800f0c1e23aa007c03d004a073c007853900f2019c263894c80f316fc473406780ce23bc33588e680cf003c0538539007a125447b81cf037e24fc242848f004a23d44aa806700f21c0432387bd0f860234056820f11ce23ac30788270f1601ec041803d092a23dc475860f0a721f2a041c89d0c060fb408b811100721bcc0af803f08fe16243cf807300ca026c066808301fa240423383c512b6032445d82490fde12d419788710a22205c52440ad8b7e239a046c37f0b7e239a03cc8eb011a183c3a5874d0a72083c23d87cb00f102362df88e680f3083c28383ed022e05643dc86d711f5019e053803d092a23dc4aa800f0a72073c012824504720c4447584d500ce1d343a587b911ce017c2df8603100600e437988fa80cf23dc307837d11ea1e2c3808827124e0b24029c1ff0bce19e2007c8eb11ce00f424a805311ee009413d858f001e003429c837d037e24fc26a83ed100e0f1c2ad802b1196109c033827b11ce014c4038065121214e4379899080cf081c03386f31321019e11c8245000a23d4053803d092a23dc30787ff0f1614e440386470f861ef44aa84dd0e020fb434c807b1136227441381bf090a123c01282eb00ce0f4c15b82ab011a02643db818b12b6132c2ae875f020a28a42b1814b0afa17b433485de80a723d401e849511ee239c105847b09aa0fbc461811b07da253a01ec0a711ea23ac01e8609033e06840d1866711ee1ffc47988e90a721f9c02981f2807b0cfc03c87b711ea00f40a6814f0fce0eea01ec13b11e623ac47a80a700f21edc16f82e50c3e00f447585b10d0a19fa01ec3ed0fce15e44e88861007a23bc1a388e680f3239c03c88eb014e04ec479833f11ea07a409f82e70b620dec16f802503c623a42d981fd09b60f7406980bf0182187c497887511de0fac14686fb03221a8c3cf80390b861ec425d407991d604ec47982e706f60b7c23683c311ea262447580a7027623cc173833f06f60b7c23683bd08960b6c16e866311d21a842cd88e911d6029c09d88f305ce0dec1de82db05ba198c19f82df11ea18343058a6d0c3e0f4443a87ed11de0fac2bc8a0d0b521af43d888e706460a341dd80ad0cd601e410b81248b37239c2cd886111dd166e13283eb0af21ebc01e8347874e26b219fc53911d104ee4b488e90276017c473413b91d62a2c053858b11ea04ec33387e700a607ca156c11b1015014e37984a30c1e16c44a686eb0d061a1c02941f3900e239a09dc8eb151613541bf800f06fa198c4758a8b0c1e029c2c588f507da1f9c08b813b0242128c2c485b110ea253445181f30d061a1c473815f0cd617ec02988ee851b23bc156828c814f)) (q (ReplayFast.packedGroup 6 0x1632116c8f70c1e129a113c8f500121d2447440cf859e275a017c8f3047200ba02bc8f300ca015c067421f801a23cc169831083630aec1bc416f82de23242c6812903620ba2101c8850f89080609482e8839f04ec0e741ff82520bfa0fdc03305660a0a05bc885016d06f667081bc83c71c2420e871903c507be09d8d05039f073c17f41c5827627f40e282fe83db341417481cf8b1a04a20e2c9c5025106f666e816f1192163409482ff0363116c0c8cced0e4d0636670816e83130d8c392417786c633da0bac9b70e4905be4db8cf682af321464b415399061c4a005c00b0dc5052e1eb86e08283002c370413b9a72164a09ccd390c6504a669c8594807b11cc01e411589f2052a083c3ff11ed03b6098840a81d30b1c0c840d586f607fa05fc0bf018203a2064c0d50639030e242813a8157110c47640a980ba0f3a04cc261058900b609c8200801b0034016408f81aa0622034c30511e101761bb8386809b08e419a402f811e268200bc009013223a400b802f11ea02a447886f303621bf4034804d08e2087c055805c816f05044114099802e0024034804d08e223a404c81b30ab1026604c8857002e21641fe871d11e60d0c05486fd107223a4083804b0c1618345064099805e23d43ea88750b62212a02ec8ef04c600dc1a28291076a0fec14288ef04c600dc1a2828704f204541d4805d07261de40f78098815723bc0498115014502a601788f50faa00c204fc09f04f223cc16783430126116431a80a31092089c11983af00aa0bb43b580b6809b013447a8129001202a401788f50faa00c2054c29b1419013647a81290c02005c00488f311d21a5c28b879b009a14e43798797141a123c4778597006e18a439982d4809b002447488f5005e005c09487d500d202a4026849702ae180428b86970f3606f43e085390766054c0ba86870c52189c26788170296071436a8896809b002403480ed0f820132054c7d510a221b4426409189921c42036c3fb040500be00b802f11e1005e00b833111e9014e24a8338802f16c447a812911de00dc3008009002e283431c829b0a2a207c47982d5004a094c474401791ea005c43a8820802f23d4004801711ee23a43e080530c020134129849501d9014e29c87c10b7221042dd89c10f3901364748539031900be004832b00d10026029800911e6228447a802f0f6e1cdc4c4402391de08ec138400991ea014c004856d005e02a41bd86850f6e03243a6874b0a76169430d88e8801308b447381e911ea014c307816f0ffe02a43e8802f0f6e052420c88bb0192118444e8abb0e9a1d2c3f98963039e006c4408373084e013403288ef05de0d2c1a183550722253c0ae880b0186060c0bf85e700da024447888e9003e02ac4808009004505be017837b0151014e01780a906f623da01ec2c5007900be47a80a9045a014c01788f110d60cc44774053845a00bc054849504aa23d2017c22d0152014c00788f0804716c43f3802f004504ee1f4845f06aa07b209ac3cb0099014e26b88f5015208b40a488e7039e07ec47981e90036109c0bb88bb00a605dc45d8135015205bc39e822d0292239c0e787d107da07ec30788e90d2e0e3c09d85b10fce128c22983d50dd60184343881711e219441bf85bc80a723bc40380530cd60d4411d83d107cd05be47a80a9045a052447381cf03f623cc0f4801b084e05dc45d816f015205dc09a88e90d661f44379838f027505be4778053100e19ac1a8894b07ce018c258413b8c1e16c43f3816f094600bc375889d097d04d605481fb045a239c47a88f30292073c0f4801b06860b0c09a813a83f705dc17288f482ef08b40548177001e23c20bbc177066623a20bbc8e7015208b447b84950292073c1f68493045a02a45a28af904b2095c453814911ce073c0f4801b15a61f4447b8495063e1b7c3128b5b0dc6180469c802519ba31e44748697090205dc05488f7065623c20bbcc9d044a1f0c3de88f1184e21ac3f6827504f6303c30f854312221ba436e873514ea27fc3158a6f11b22a1410281f7057e0ddc22a88f519da318c38b89db0d0219f45a787cf0dfe1a1c5b183210992133402283dd0e1229cc0bb87191166306464181fa892723cc229862b00c206ac2de88f088cb150c4e8431f8de623bc43588f085d705fc0f781608047183c37982bf00461bac25f422d888623a2029c8f306a200dc307822d04761e4c3b482eb04d6018c029413b91e60d0c232831e826b04d400d813a891f180434b876e88ff23dc16384b288fb2d141de446588c205ba054c0a908c911d6016833688cb0ccc474445383d223cc16384590fe62232221c5b103e50e3e3de87ab0f410a3663c8452824f0e8c1c786ba818b23bc1fd828d0f9a00dc0938375110203143da434d86da0d8411240a991ea0d3447488f10886239c05488f308ea0f4a054c34d0262239c4748601090202a447488e7069a12043798464815323bc1fd890f1026046c0c280a881c7036c07180a70a9618ec25c83150e2e26d223ac6f30d2e23dc2d8887508ca146428881eb089902a629c86970b6221d42c385ff09e202a42f084db09f1119609886970b6221d42c38a830c6227343f484f907fa1a8c26d80390bc206144dc433587220e3419a434186c2098c1a044538ec6019c641444b98f21c4c3848c83062e318c17e43dd85f2) (q (ReplayFast.packedGroup 6 0x13600488ed0202011c2128483091623c4019813103ce02f447982c703d204c40438781009a0e3405d4101808e002447681010142027431a4101801200cc47681e911e2011c09881e70a16077410281ad085602f447982c703e2021c31a878100560e341c8876c81770e44030880b0c69011e0238111086610a400488ed092e120c24588f3058e00cc0f4813111d2006c17888f10202021c05d83130f0208cc0a481b30a4e0a9c009811708a621f430b80b9115e0e643b64149801223b4023848b090600cc09881e9092a125c088842905e223d447982c711e2021c08080bb0f0208f418987e70d5e10cc474850b0c0e16cc0fe80c3117605242998537029e1a4c220414f860e132c0a2864f0e96195c48283b70c79052600488ed047a0c4c163803303d223a41c782a7060e132c327865f102e22bc42d87b307320e7c0a3c6db0ed9044600488ed11e6113400488ed11e603a40238033083e23c4080c8ed11e60b1c0f4813100360bc4043810103ce05fc0a38161046602e40df8526820323cc16387f3026207a400d848309161e043dd82430466100443e84b10056004c33b4087803623cc163840507ea060c3e6810102c221f4207821d00720d4c11e89d90d39011e00488ed0066011c04380a111e60b1c0f4813108b204441198146810f002401988ed010e04c421b892b008e108c47982c703d204c400d81470466149c009802d10fa059405c8160828f006c47982c7028d021e00488ed008e00cc0a4405b8e221c64391824d169e237c0f1841d1a1a27f410d8a8d181e341460c8087185e34043fe8cf118da3384099895e808f23d4474800911da00cc0f481dd0c1204bc0988a0f0f52053c46880a711e623c43f38c65170e07bc57c8a85049a0f64453832709ee011c0e684c9062e06b40d5803d181e0bf460c81bd193a142c10281e719da0b1c04f8d0d087e33746138c2f0ffa31b4448813313fa016c67e8cff078a08fa0a7c00911da23cc0748c65170e07bc0198af9150a09341ec81e9025e229c19384f703ba011c0e684c9062e06b447881ab007a303c17e8711183206f464e88f511d218240988a0f0f52142c10281e719da0b1c04f81f1047e34344ed8c27009730bc3fe8c6d112204cc0254149814223cc16381e90262006c22c862b0a8608cc0a3c3af0742103a099cc7f0e9231e2080c01b0f8e103a069c52703b102f647982c703d204c4081837305020fdc3c0405b951a34142c6871112be1c64670818919e20dc2019c03311ea09fc00488f5086a00cc47488ed11e2016c0a48495029e120447787ad017a040406985a882030024478805b11d223d401988ed092a05240a788ef090216744f640bd86f623b424a8149014a0b6413b82af03ce2afc0fd8469040a0d9202dc8f5006623a42408435141a016c3f488751319016e47a803311d2120421a8a0d0b4627b431886a10b0e21d447d84db0b861782020c7c10e5a0a4a019c00911da23c401983830702087c47786f30e6100ce47a80330fce23cc163800911da23c402080330da623d2020c8ef056e08c41a8823b02660e741454033801223b405e8483091623c447982c708b200cc00488ed017a125447a859f00ad00ce47782b704620d4411d8041056600cc09982c907e6061c3c0810100b5038e053825101c5030e35387c3015902f600488f311da23c447a88e90c5611340d581ad03e623bc12980bd0142267412a40bd801223b4479862b035623c40d681f311d223d422688ef04a61bcc42f846908b203a416380bd001204c447640bd83ce095433380c3133a244c0a382410f02090c3dd803906ba08f4258868b017a06c212ac6f30d42134c2ce87dd03d508fe11f88f284a721d447a423f877e26043dd8886845b02a452e42278906115c22441ff8e5a1e920fdc3e5119a0d6c51241f3835a06ac23a41ef91522a120e2c54d0aaa194a0dec84911f10606686858c82df125c3e085d4828b06cc4718a0f0b0a246209bc8ed092e2352099c1fb11dd035629b86ca8147174c26840878abe021a04fc6670fd9024e4718646804317043fe80210a45021e09c81fe80d723b40a281ab1255015e42f86f308f1014e4fe805280ab239460c844b185e1c643fe8723051a0712029c5e5002d012e4fe895f047e077c39181ee805f33740de401799ba05ba004c017001223a43e08539005e089437c86fb14da1cb419689d30dfa1e8c3d8841511de012c00b88e9005e00243e08539044a1be437d8a6d0f95012e1fd803700961db408c839b004a2252017c017001223a420a88ef0a7218041998697026e1dbc134808711e1005e0048017005e03541bd832e805f23d4479801711e20f4c3db8a82802f23d4004822d002e23c447983d3001223a4113805306560a5c3a287410f7207ca00bc00911d21f0429c88f311e20f4c47a86f3045a1164067801700aa00bc00b88f311d214e400487c109ae23c41e986f311ea08b406782270686027c02b4055862a1512017c227001223d4116801711e623a429c87c111e20f4c37980cf08b200bc099809311e611641a1805504661de4051806b0efd00be18a8544802f005c26b88f3001223d4116845911d214e43e088f107a61bcc067802f03020a5c3a28741057e18c41fe825311d204c405542538f9a0d3c055418191e6002447a822d11e20604113407980f2) (ReplayFast.packedGroup 6 0x5e0f486a515f213ac08b8b450a4e005c12389db013608840278059061501360098c0f008e00244768005092e23bc3d6849511d2309c5c381ef00662be4542824d07b211b4453832714e6052c255841b19da118c38b863d0e6e05bc63c813103d2006c47a8c9d1a1a120c245816102fe06140c789db04521c2402688ef0f5a18f439a88ad0faa215c2b885d109be07440758a7915b616142b7864d0a61013666e8719168a29d400b40218d82111c631806b168a33742978b4f064e106c264804d0e121c6401081210a4e0a241238073061a0a7418c8ced02c21c8c059813b14ea2a6c17482f9025211f403c4021801223b424b8c9d19ba07bc0198af9150a09341ec814b170e12ac2978327083613243848719169e309c24a8d0d11d22d6c46f862518320bf4617841d0042014a026cc8b191a1a943c6874f04321f341fe80f8805b011c474800911da001424b801311de1eb431e87370c8612540b781ef00662be4542824d07b2052c5c38c0f095623d464e8d0d0906122c4a481e90262079c28581fd114e0c9c20d804d001223b40028497193a011c24a801311de1eb40168039097a3374474816f18f2122c019813103ce120c23189db03de2be4542824d07b2052c5c38c0f0956142c0fe88a7064e106c47a8c2714e608a40f4863d005e0ff43e686a50e121c646768737003634345a28a75002d0136360844718c601ac22884c9168a33744ed8b4f11be112c17e871902d60e5c67e8c27009a00bc45286a480970af41bc401799ba18945ad8c79049a2d3c46f8c19185e1ff414689fd002e2a34670872712be04ec63f82e918de04a40bd858d0a46341408583cc805f1ce439a808508f100b600488ed006604c428581e902d60582009c8f1001223b4019813103d20014241848b01da0fec3ef800d010e0274030850b111a0dd418c816902ce091411b825f0782288c1ae82a2800b00244768047026223a400286f311de120450688f1041e00341d2820d01a623b2002c00511de0024476803303d219ac47881f3001a077404e8336800b011c002827f11e900160048b8703de00cc57c8a85049a23b40f4812f09ee0f6445383270176303c20d8005058e318c264813105b60b440fb8205008e0b643d68c9d11d2006c5a28b4f11be0bf4017852703660704009802d03fe27444788c2715a623d4676816518f211540358451072e276c66e8cfd00b500be004803311da07a4002813105b60b440ec802b02d60582002c8f100122e1c0f7803315f22a1412688ed03d204bc27b83d9114e0c9c05d8c0f083618945ad8047026223a400d8b45169e237c60c8487011a0014052809d193a1eb40d981ff18f2112c025845918c6019c6868c27185e01ac66e871900420a3463689fd18fe00bc4af88830cca0a7406d8ced00a9008657c8a75004101ae364885707560e8c0a3406791da04c41f6809f00d600b408b816502b9012e00488ed0066011c47880bb181e2e1c0f4812f15f22a141268b45169e237c60c81ef07b2229c193848709ee106c046800511d202940d981ff18f223d464e809d01422afc098801b0c4a2d6c4e886bb0c1206ac2a1871708d233b404f8d0d184e30bc0338c0f00122e1c01988ed03d204bc57c8a85049a2d3c46f8c19185e07bc1ec88a7064e13dc20d8487011a23a40528047036607fc22587ad193a04c400d86c910ae137c10a80f50db619940b082eb030605f40c2857112ce1ff4248804b18c607c411987710f760af451182f706ba02c2033ccdd017a30bc10b806718c61ff452880e2817b02f46458c8d11061e3414e80c6817b33b420e81e313fa0a741928a8d13c6036c05e87fd18fe31bc0bd852314ea0f32063c54b00a900160048b8703de00cc57c8a85049a23b40f4812f09ee0f6445383270176303c20d8b45169e237c60c8487011a2afc4788047026223a40f3850b0b32283c1028609035606b43d6809f1a1a23d43d48c27185e051464e800508aa116421089db18c604043fe88b318da3374099815713fa33b40934005801200cc4788abf008e23b409885990f5a051464e8c270c1223a40f4812f141e142c47a87a9035606b404f8d0d040a079c5c381ef15f22a1412684f707b2229c19380bb181e106c5a28b4f11be3064243808d0d761c5c67687cf022200245c3803311da07a40978af9150a09345a788df03de0f644538327181e3064243860911d21ea43e780a7184e30bc3fe8491008e1eb410284f708360234098801b115a1b2442b84df042a1f5429880f50db6199431d8161023614940db8711000a059c3b5876d054a0fe43fb8a23018e3274631804a8223029c66e824d169e237c60c8487185e1ff42488ced029233b40f481f1037a044402a83bf130213bc3dd80fd0eb905266318c6d0266055c4fe8126828b23b42858205026216640f381e90fee09e41b08a2503b2060c16b824702c208f439f89d914c5049e54680bd1106188c4c0805482231cb43d280970a2e0512080c6c9024e215c1d58146817b1c444af871919c21c9c6788d07039d02ee478800911da003401980bb013a021a05dc00911da04c40f98598810f19ac19b404791e6011c37e86f3100d011e00488ed0066011c17888ee809b09345a788df183230bc3fe8c6d112204cc4fe895f02ea338409d817703d9011e023800911da0134050809d0c69)))) (q (q (ReplayFast.packedGroup 6 0x3d63db87e711ee068c54440c78fce1d2c3a6879713250246063809081df04ac1a3409199ba0242076c38105b60832075c8f70ac22a4a071cc7f01c503a60d581ad066d038e4af8091831a064405a809105d103164c080c481bf212c42386fb09f1036e0d781eb14dd034e06988430ad62832069c57f14f902ee2b5857e81731a843d48a510c121762048c129017633b443c405b864617c4048805b0171033608f82090af61952048c317012102e638c89fd0171031e0ef8727016a0ba409489df016d02e65468175017202dc10040c5816e04a2020c0df01ca0102060c3570406004a05ec07b11520cfa05dcd07030102e66828138816f34140c040b59a1a04ea059c4c902a5017602e85fc811b1b0c2fe4067811a019a032c60100c9026e4a3809a8163186408a403387da00ca051c22711ed027e07488f6811b0234282406d86ea01b2024c04900d9026e35586ac811f084c0dc408d816e004a045c1f90d1d00fe08c803e811331e418b841c81071a5447a87d50b6201ba03cc4a911ed01de47b819511762adc3f385ad08f6076a03ac60711ea22ec035863a80e723dc44f807480df23d443a80ee80d70d9c47a4067877a19140eb8af90459019646285870d2a0cea031cc79062e0daa030c00f156d016e18b889080b301bc434405790f61cba02ac0fb0d39014e27c8640809f167c02b404d8d4223d42c3848909b2022a023c5f9082100f60428a3e80670fec1fe8aa2805b146c14f827c803f16c4429886f0ef500762be83288037216424f401386ae020a004c7d70065001600288f700121f9c47a4009800a23dc004873711420dba004c00511ee00243f388f4801323c4009800911da006c47488f307a607f40f48131000a23dc02f8073003a0784050803d1296007c016888708de119c1a583550172219a01ec8f5000a23dc45d81da803b004c00d88f311e20f4c00488ed11d2017c47a86f3000a23dc0cf803d008e1d343a589928037001447b801b0fce23d200dc01d11e223cc1e986f3001223b400981e90262001447b804d014202740d988e9054e23d4027874d0e9600b400d84ff1325006e00d894b03660f4c4408427048a08e420b826f061e117422f836d06d21294511835302c202d4179404f800a23dc47a88bb03b500b63a5874d0de6217c40885a3005a213a026c8f111e60f4c379800911da004c0fe81e90262001447b81e1033e068447a8047009a1d343a58992809b00244768005002607a409881fd03c2284447a404786fa178a00ec00511ee181c47a87e7087a0024476801303fa07a4098893111e209e441f824706c2001447b88f50fce1cac30388f307a61b4c379800d003600741398119008d012e0428ab68027001447b88f511761f9c4788607001223b40f480330d12076c51788f308c20f4c3a586f3002601340328315110e247c177823d0466013c02580b90a4e083c08b85750eda0ff403b83008097001447a88f111ee1f9c01988f307a6012c02680650c0e22ec517868908c20c5448f88e903b61d2c3a680530812015402c83df14aa1a840b68085077218b44164059801205ac419405587da23c400288f511ee1f9c01988f307a6012c009804d00ca181c45d8a2f0d12118418a891f05de08f4027800911da23a406186f303b61d2c3a6889d03d204c40b0815d0072298c36d811b049e20ec047857511c620b444485cd0389014e00288f511e223dc3f3803311e60f4c45d86f303b61d2c3a68992809f217c08e8106809b23c400288f711ea1f9c01988f307a61bcc30388bb145e1a2423087f3001223b40f48131009a23c400288f711ea1f9c01988f307a61bcc46e404d911a0aac3e6401391e2001447b88f50fce00cc47983d30de622ec0ed874b0e9a181c517868908c21fcc00488ed03d204c401b8351024a100403180131022179c10581068097001447b88f50fce22ec01988f111e6076c00488ed05961e5c3a6874b132500f6479806501a200f4443404789d6150201ec909019900ce45086071176088a016c74b0e9a200c06080a28027001447b894b11e60d4411d801304ca0fac017802c8027001447b88f30fce004c1078a1308f500be1598142805b23cc47b87e70c0e22ec2ab8a2d0269004e00288f7001223b4478803d00c60494303890c801b23dc3a187e7089d0016002803300121bf447686f3001a23c2002c009000a23b41c183810a4e142c0b5801280430e3c40b401787120e2c4054013801223b40198005008e23d41bd813103d223a4240801311de1eb43db8017035a04dc31e87351325005e0b0802b0c69004e004803311da04c401b800503d20e0c1c081610a4e05ac2854005801223b401980050dfa1bcc478800d91de003409880c500c2021a002c00911da001424b8c9d092a3434241848b1292011c0f7803315f22a1412683d9029607a4098888511d22e1c00d88f1002623bc607816f0f5a12ac63c86430c7a1cdc01680a1013a06cc1a68021008e00244768005092e004c47787ad092a23a401681b3184e23c41a681c70c7a1cdc321816f03de00cc57c8a85049a0f640a58b87181e12ac09881e9003623d464e8d0d0906122c20f846308da33b44538327083629cc0268039017202cc25e8a751536337402e88df183202342258719005e0ff43e6801702fe060c5118155076208f4044804b14c5) (q (ReplayFast.packedGroup 6 0xb342ee84dd0bd61b9c0b180e9022e23f2001c6f30002000c00b88f111e623dc1bd826507e204fc01b89b911ee040c0f48351092a0f8c3f28099013e101c168807d0562090c480828f06ba254407e80430469005e00188f3002e162c47b401791e2000c47988f7092a23d443a80170faa013200bc37b000209941f588f3047600bc22c826d081d003624a800503d204fc07089ef05a1000e00188e9000200141f588f510ea1ce439a800d11ea16744f6400d935a046c01e8085026e092c56d8a3680071eb431e88e8800323d4002800d000616c447786f3000223cc0188875026e23a2006c8f1001a003c001400d91de1bcc47a8005000223cc0068003104a1cd439c87b90d2a18044068875002e14e447440178d0208944748933038a189c058400d91de1bcc477800111e61eb431e88e880070004479800311ee1cdc4778a3d11d1000e002800d11de000c00088f30e6a1ce447a8011810a014c01e88e8801b23bc379800111e61eb431e88e88007000c00088f311de0dec0d1846d092a04143d688e90de618f2001c00111e6000c47b8607024e23d2001c0010006003447987390e6a23d4002808511de1bcc00088f310ea264c09b88e8801b000447788f30f5a1bcc31e88e88007000447980030e6e025447a4003800a23d4477800111e61eb400687350e72000c00888e8800723c4002800111e6003439c8735010a23d41f6837b000621d447786f3027e07a424a87ad11d200f409b86a10b5204cc40e857f041203cc08d815914c605cc0da819a8023021443a803d026e02ec2d4400d91de1bcc00088f30f5a18f44744003800a21d447988ef0b3e25c409b88e88003000447a800d11ea0004001874311de004455b86f30fce16b42a088e9148e18f438180d6802300440d182668023000447a801e800723d40088003003223ba008c005000223d400186590d2a16c440e806505c6143c4f8887511de1bcc46286010aee195c2c3810b12d217fc0ea86b50d0e1eac27d400b867a25c2001cc0f170e001458588ef000223dc47a802100061bcc0138a8500f6045425588e915f222f43e08a75017a002c193841b0baa319443a862119ba07a40d18c9d118a145c05f8ced0eb62b6c06685a10cb6029c01c815f184e223c02d8cfd00be2a2400b801080732c2c45e807b0072278c2568b45022100e658588bd168a019a013c8f70346116424a837b13fe13a447481b30f82033a001c6f311ee068c22c87f50e6225c44ff87e90fd61b7400188e8804323d4000874911d1007e3a488e880071f04049400191ea0004477800300321a7c00788f0803323dc0d1858b03522a22000c00111d1004653d88f68003000447a88ef00ee23c400188f501ea23bc379800111ee1b4c155805f002207a410785ad0c22160c2b482ad1339004647a88ef000223dc369800300be004407a847b1176076a008c20b00720f6a000c8f1058e007c22c80030b1623bc47a80f50c8216b43798a1314f21fcc3fa81e90a82216c1fe85b70d5e11b40d1805f05ce004423d863d0f5621d4092854107fa284c22c86071176205c43f8a49099614444ad899306da000450b86b9003210e401f824880230b1c22c87f303d211b40d1805f0dee1b0453780a300220284015880b091610b40b088cb072207d410381990f01007e47a807311de23d4379887509c2162c001400b811a01743bb882b0641000e47888ef0de6000c2d8860111ea21d40058005000616c434a88f5101a1374012860100a223dc1638495098a04c40e5827b1186009a005c0310d3e007c318819d139e216c22687170aee23a437980c30041000e47488ef0de623d443a800300e607e43ea853509c225bc2da808b14f20b1c22c87f300fd000e00288f50b0e21d447486a111de1bcc00586d304fe181c3f388bb09e6014403a82ab157601e42db85ad0b6a000c023847b02ba034408c887c801723a447a8005170e2c2c54280bd00f6062c19388ef0c4a2d6c6078c9d11ee0b1c22c812b0016001447781e911ee1bcc3d684810c7a1cd401e808500a613e424a813f0241002e63287f319ba0c5c0058b870956106c63c831b0e322a1457c88bd19da23d453a811f14ba0bf404489fd151a1c9c03f8063016a03bc1748129016e33f467f83c9105e03fc047407f83d223dc163837d092a0dec09f83ed0ff20b4423f809f014200ac13d84690ebe12ec3f2807f0f7504ae47b8459058e161c43a86f30b3a167c42f849f0e62211c27c844d14ce1c5c09c40398072180c4ce411f825620ac2ed40e5950a01ea070c5870412047c09a88e881bb04b435088e8819b039407080dd0d42033209cc6a1112503ae1d280ea8267140c47b87ad0d4228fc52887a90e2e182456d8105026504de2408a3f09f104d635083c682670bec4e840f3847a1b142a9820905a216cc079412191ee0dec22c847f058e0df4533871702420b42098c37d0ff1013647b837b000a116423f82c70e2e299c02688e8825f2944057412b950a09341f788e8824f23dc39b82b8820f041c2cf8875147d01e62d685b500f1049645b84b6824316cc037411d8582050208ac3e10281030606083e0817b02f41f0411185ea11aa01ec875007902464fe809082171efc170409186be0242080c195011503ee20e80e38e4627f454680b5016e04a4174406399ba0c5c63c806301c5) (ReplayFast.packedGroup 6 0x148400b8005002616dc2cf800f000e002447a858710ea000405288f105b21fdc0bc834911f223cc0c988ef0de607a429080f10a02175c01085f910c5005e2808209010a008427c87cf0d6e00a438b8058802b0004478800700121fdc47c88f3032623bc35f8085090223a2009c0070012068c00288f50b0e003c00080a511e20b643fb8179069223e4304810d06c2064c477800d11e609fc43a81ad0356203440e84dd0a9e150c31a824705ae08f40d38011041208440b881bb061a1c5c35a401181b61f3c2658717051100360d1858711e6182439688c5012e048c006880f12ea1fc2007c6a111d1003647981a30c121cb446280970ff6203c2094009800200344798005014a1f8c0f4866f0b6623d42ec858710ea003c000800911ea02e4474400f815e04dc474400d8012000405281e90cde16cc46a813d127600143f1800711ea21d43b285d90b0e04bc47440098002029449d86cd0fc6001c478802f032623bc55b88f4800f23dc303800711e6049c47a4007800223c400382cb00ee23d2003c8f711e2000405288ef068a001c4a5800911e6228429588f48013000405288f1068223ba003c8ef04c605e2001c65b021e00ec3cd8717061100060008003001223d42d887e710ea23c401284d704fe23cc206800d06a200dc0f4813f00e2001a006c69f07a5002600188f500121bf4379880711e61cdc04a400991ea000c004873701290026004800107f6000c47a800f11e6116411d82df001a0054478400d90ea1f9c369898d06a208bc00b4009800623d408088f1000623d43f3800f0002125409f838500120044000800f092a23c4274809d0142021a004c60711c2002445d808b00d6252c47980dd0b6a02640064011800623d443a87e700361bec045400f91d2000c00787e711e9003e001800f0e6e22841b7400f8006003c3f388f4801f003c00188f111e60f4c37980010a821c2c31e874d0e96012c47a400f80060044007873711420dba008c00107d623c4479835106fa0044002810711e9004633589ad03d200dc09f85270232001a007c7e711e9001e0ad82650862032a001c0010006001c474833311ee23c43358038800f23a447984810002004433580050006004c4748699001e23d443a85b1033a1be43db8a1314da1bf40f4800711e623dc506843b01921374324854f03a603aa009c00f06f623da007c001002219ac0028003001e23a434c81e911ea21d42d888f7000e068c47986010b0e0b34011813709ba27344cf86fd0c92153c0e983ba801f000c003800f11e1004647a80130022000a009c00711e2003c00140118d2a18043d7853d0a7e10d43b940078006000400280370022006400280030002001c00888e9150a23c4317862516b62c2c53a80c10d1a0ccc57c80130fb2047c0228cdd0c0214e44a6868706662be44798c27090229d42d8869516b6318c47a8ced0b0e21d440e80df0e9204dc02b87a90bba138c63c806f005a072400f88b514fe0a5200cc8f103f223cc45685b10c0223d404187d510ea11dc46088b50062144c509825d12ee152431c824b04b6042433e85c90136070c260401191ee0dec09f800107e2125401b80030c0223cc00288e90a721f2c2d888f104ca03b41f188f513ee004400c8464802300d41d3894e8007000c008802711e223d443a88f50c420f4a013c001002223dc01388f1007a00561fd803703d219ac22c823b06a20b1c00a82b7139211cc0b088cb009100f600188f1002223d402783d2804f23dc00083fb0022116411d82df004e23c401cc0150a4e0fec01b81e906a217a41ca808708e627243cc806c804f23d40018005004e23a2017c8f708da068c53782db0a4e00f2008c0050006004447988e903f200bc4788003002223cc474848106b207e40f485b70b6a27a42d4898306a60eb4115402f804623d2010c5b70dda0212008c8e9002223cc01088f4802318945c3803914ba00bc0088b1d11d22c7c2468af9150a2d1453a80a8803f327437f8069003d00e65a28005000623cc008882b10ee146c6318b8716160b0408e8c2700720c9c29780e4807331e466e8c9d10aa0734034831b0e3200e2008c8f3002223a447a80218f821cb424080050d42000c02080d509f2008406c86f90daa25fc2d48757112d008627c88c50b0e21d40428adb103a034c19d4011800a2c2c0178af900222d1412c87c5170e1f64088401191e623a42408005005e00040018b45170e2c2c57c82590f8a0f84272852f064e073447a88f10c5e33b463c8cdd18c623cc0088c1105fa00842f88c27111d004637987ad0c7a1cd4008401f8166107400f403d91ee068c23686b905ba29ba01ccced11ea31e466e8c9d0efa1ddc43b832515a603ea017c00511d223cc00188f50b3e21d42c3813709fa171442540278b3e10d4011c875090204dc53e402198fe318c4798c9d0166055c38c89fd01222a344af87271916323444180b50f1a0314174401f8e32038a001c8f706f6000a00bc3eb0046201c135857280070004001801711ee0b1c478809911ee12541f580230ff1005e47888f711e6007c09f8016803f04fc0008265092a0fc41f1800513ee23d413280ed0cd6149c2b988e904161b9c00c8299108216b40a88a76802f23d4478800111ee001443a859f002d006618186e6802f209407683eb092a07a401b82d10b66))) (q (ReplayFast.packedGroup 4 0x137400e401180221e4439c87350ea202b40428a1509ba153c31a8551021e1944057824f09f2039c34e40118006118400780070012068c00088f10fee23e447980a511ea09fc002858710ea0b640bc8349032623bc3798011002a069c08980f9106a2b1c10480f10bae03dc02a40118006001400080a5000e23c41b0819311de00243fb88f905b205e41a488f5001e00340d1858711e606b4304880d103a13742a785430c6a091c16b8551047a246408781a7099608243c4814c8007001400080a5000e23c41b0819311de00243fb88f905b205e41a488f5001e00340d188f304fe161c43a81ad0356182400987390e6a285426e854f0022001c00481a3000a000405288f106c2064c47787f711f20b640bc834911ea003c00685870c1206b447980130e7221d439a8a1509ba153c31a854305ae08f40018085103a082447488f1000e00240d680010fee23e447980a50e72001447a8587001e21d439a8a1509ba153c31a854305ae08f413f82d9157e091c04281790692064c47786f306c228fc09b82a90542014c1258033056a100c203813f085e298c0408a248027003c0038009034623d42c38001014a23c416c87f702f20d2447c88f30c12064c47786f306c2043400985b70b6a16b400b88f311de069440d8501106a0f0a00bc015034e) (q (ReplayFast.packedGroup 3 0x101c0ae81971449004647a800d11e6001400088f1000616c40078011001223a42d8880d0de621d4061853907aa04dc29484af0d0e28ec2a686f4802301840f2400f800e0004478819311dd003600185b1000e23c4000800d0de623d443a845911f209dc3fb86ef033a1112006c00111e2001c0c988ee80131a54001c00711e20004052800503260b6447780090c12068c0d687f711f205e4479834911ea21d42c3800f000622ac0088003000a0004052800711e20d840c988ef00121fdc47c82d902f20d2447a800f001a068c479827f10ea06b40d586090de607a406d87cf09961c5c2a882890e6200ac09e855b02c2) (ReplayFast.packedGroup 2 0x8eb11ce000405588e8800300040018497093223dc47a87e71176031c0ed40038002001c16c88e9001a23cc00887350e72001400185b111ea21d4004800111e2003c2c385dd001609fc1b08007014a24cc09b8053016200cc13b813f06f6244c1f1811b157e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008004000008080001000000000000060008000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008004000008080001000000000000060008000000010200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008004000008080001000000000000060008000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 101, 102, 156, 175, 183, 206, 219, 235, 250] 0x400080008004000008080001000000000000060008000000010200040000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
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
