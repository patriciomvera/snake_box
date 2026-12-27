import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xde1ac33863)) (.fork (leaf 0x2022043f861) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11361f26a)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xe05b9370)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x146685508)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x11f80e)) (leaf 0x117197)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13065927a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xfb5ef3dc)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1606b9296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xb4d62234)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xda17426845) (leaf 0x1398c2)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12a824)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x152e9e28e)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd45a1246)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13b66f4dc)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x108e0a264)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x16f6d729e)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 28 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 42 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 10 1 5 (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 50 3 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 46 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 39 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec578ab)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xb214424809) (leaf 0x118e2a26c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe5dc4250)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14c69128a)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x121892)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x136e6627e)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x101dfc260)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x165ec4298)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbdd742e6)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x128649276)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf3de0258)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x15a6ad292)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xdbdb024a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14167b4f4)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10de14426)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x17a6ed2a4)) (leaf 0x1722d41c835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 15 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 44 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 51 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 34 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 19 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 41 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [26, 28, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de33c5788f)) (.fork (leaf 0x18624c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x115623444)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe35bf24e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14968b288)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x120810)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x133e604be)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xfedf625e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1626bd578)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xb8d6a236)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x124e42274)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12b8a6)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x156ea6290)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd7da8248)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13e675282)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10ae0e41a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x151872)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 14 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 43 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 37 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 2 4 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 33 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 11 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xb0d5a2b2)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x138840)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe7dc838e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14f69728c)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd0d9a244)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x140850)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x131832)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1696cb594)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11e80c)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12c651278)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf7de825a)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15deb4294)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12681c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x144681286)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x110e1a268)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x1816fb2a8)) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 15 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 49 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 42 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023fc4087f)) (.fork (leaf 0x12622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x114621440)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12789e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x148689288)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xc758723e)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x132e5e27c)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xfcdf225c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1616bb574)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb6d66234)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x122e3e272)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xeddd4254)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x148860)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xd5da4346)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1418d2)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x109e0c416)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1508f0)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 43 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 1 7 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 32 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3946a8c5)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11ae2e26e)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe6dc638a)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x14d693524)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xced96242)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x137e6827e)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x102dfe3fa)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1686c9590)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xbfd782ee)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a64d276)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf5de4258)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x14a8e4)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xdcdb224a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x14267d4f8)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1348b8)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x17def42a6)) (leaf 0xbe15c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 38 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 23 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 4 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 34 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14227c4e89b)) (.fork (leaf 0x15226444809) (leaf 0x2bd))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11762726c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe45c124e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14585a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xcad8e240)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x134e624c2)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xffdf83ee)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x164ec2298)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbbd702de)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x126645274)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf1ddc256)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1498e2)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xd9dac248)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x142854)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x10ce12422)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1776e72a2)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 14 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 37 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 3 3 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 18 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 11 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb2d5e2ba)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11ee36270)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xe9dcc252)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x150e9a28c)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd259d338)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13a66d4d8)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x106605262)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x16c6d129c)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc357f2fc)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13d84a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12e82c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x15eeb6294)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xdf5b736c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x145683504)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x111e1c268)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1857032aa)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 0 6 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 16 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 42 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023e440879)) (.fork (leaf 0x2022043e879) (leaf 0x15787e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x113e2043e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe0dba372)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1448d8)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xc658523e)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13165b27a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xfbdf03de)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x160eba572)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb5d64234)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x121e3c272)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xecdd2254)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x153ea028e)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13be704de)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x10960b414)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1706d929e)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 13 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 6 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 50 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 1 5 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 32 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 25 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba354668c5)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xd216424809) (leaf 0x1378be)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe65c5388)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x14ce92522)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcdd94242)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13766727e)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1025fd3f8)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14d8ea)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11d88a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12964b276)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf4de2258)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x15b6af292)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xdc5b124a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x141e7c4f6)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x10e615428)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x153876)) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 15 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 38 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 23 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 19 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 26 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3545a895)) (.fork (leaf 0x15224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1368bc)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe3dc024e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x149e8c288)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc9d8c240)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1346614c0)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xff5f725e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x14c8e8)) (leaf 0x6d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xb9d6c236)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x125643484)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xf0dda256)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x157ea8290)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xd8daa248)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13f677282)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10c611266)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x176ee62a2)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 14 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 37 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 22 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 2 6 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 18 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 40 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb1d5c2b6)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11de34270)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1298a2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14fe9828c)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd1d9c244)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x139e6c280)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x105e04262)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14e8ec)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xc2d7e23c)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xc214427849) (leaf 0x12d653278)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf8dea25a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x15e6b5294)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xdedb624c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x144e82502)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11161b268)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x15587a)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 31 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 39 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 42 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3345688d)) (.fork (leaf 0x18622c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x114e22442)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xe2dbe24e)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe619431843) (leaf 0x148e8a288)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc7d8830e)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13365f4bc)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12f8ae)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x161ebc576)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xb7d68236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a844)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xeedd63aa)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x155ea4290)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x124818)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13de74282)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10a60d418)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1736df2a0)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 43 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 47 3 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11be3026e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe75c738c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1468dc)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x122814)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x13866927e)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1035ff3fc)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x168eca592)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc0d7a2f2)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13c8c8)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12d8aa)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x15d6b3294)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xdd5b324a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x142e7e4fa)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x110619268)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x154878)) (leaf 0xee19c2b847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 30 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 15 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 38 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 23 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 4 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 49 4 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da394568a5)) (.fork (leaf 0x1922a444809) (leaf 0x63e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x117e2826c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x128820)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14be9028a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xcbd9031e)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13f8ce)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x130830)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1656c3298)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xbcd722e2)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13b846)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x12c828)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x159eac292)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12589a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x140e7a284)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x10d613424)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x152874)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 44 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 51 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 41 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x11a804)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11fe38270)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xeadce252)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1478de)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x123816)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13ae6e4da)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x107607262)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14f86e)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc4581300)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f65727a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xfadee25c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14b866)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xdfdb836e)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x145e84506)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13583a)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x15687c)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 31 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 46 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 5 6 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 50 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 13 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023c440871)) (.fork (leaf 0x2022043f841) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xce12423843) (leaf 0x113e2026a)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe0dba24c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x144858)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x11f88e)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x130e5a27a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xfbdf025c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x160eba296)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb5563234)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12163b272)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12a8a4)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15369f28e)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd4da2246)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13be70280)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10960b264)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x16fed829e)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 28 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 32 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 10 4 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 25 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5a8b3)) (leaf 0x19623445883)) (.fork (.fork (leaf 0xd214424809) (leaf 0x13783e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe65c5250)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x14ce9228a)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xcd593242)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x136e664ca)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1025fd260)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x165ec4586)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11d80a)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x128e4a276)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf45e1258)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x15aeae292)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xdbdb035e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x141e7c284)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x10e615266)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x17aeee2a4)) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 51 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 19 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3544e895)) (.fork (leaf 0x13224444809) (leaf 0x2b7))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13683c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe35bf37c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14968b514)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x120890)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13466127c)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xfedf63ea)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14c868)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xb956b236)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x125643274)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf05d9256)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1576a7290)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd85a9248)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13ee76282)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1338b6)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1518f2)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 43 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 37 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 22 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 33 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 18 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 40 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xb155b2b4)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1388c0)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x129822)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x14f69752c)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd159b244)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1408d0)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x105603262)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14e86c)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11e88c)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12ce52278)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf85e925a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x15deb4566)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12689c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x144e82286)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x110e1a432)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x181efc2a8)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 45 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x114e2226a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xe25bd24e)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x148689510)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc758730c)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13365f27c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12f82e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x161ebc296)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x11b806)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12363f272)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xee5d53a8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1488e0)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xd65a5348)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13d673282)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10a60d264)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x172ede2a0)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 14 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 43 4 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 32 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 10 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 40 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be36c678cb)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11b62f26e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe75c7250)) (leaf 0x1161a7)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x14685c)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xcf597242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x137e684ce)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1035ff260)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x168eca29a)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xc05792f0)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13c848)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12d82a)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x15ceb2294)) (leaf 0x3ec3f87c0f71cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xdcdb2362)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x142e7e284)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x10fe18268)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x17e6f52a6)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 30 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 38 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 23 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 49 3 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x19226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11762744c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe45c1380)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14b68f28a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xcb58f240)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13f84e)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1005f93f0)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x164ec2582)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xbc5712e0)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x126e46274)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xf25dd256)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1596ab292)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x12581a)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1428d4)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10d613266)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1776e75cc)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 14 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 44 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 3 4 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 18 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 48 3 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb355f2bc)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xda14426845) (leaf 0x11f637270)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xea5cd252)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14785e)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd2d9e33a)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13ae6e280)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x106e06262)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x16ced229c)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xc3d802fe)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xe214427811) (leaf 0x13d8ca)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12e8ac)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x15eeb656a)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdfdb824c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x10218428821) (leaf 0x145e84286)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x111e1c436)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x185703604)) (leaf 0x1b235c2c857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 31 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 16 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 42 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [43, 44, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023f44087d)) (.fork (leaf 0x2022043c871) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11462126a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x12781e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x147e88288)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xc6d8623e)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xe214426811) (leaf 0x13e8cc)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xfc5f13e0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1616bb296)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xb6565234)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12263d272)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xed5d3254)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1546a128e)) (leaf 0x1f63cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xd5da4246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x141852)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x109e0c264)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x150870)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 43 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 6 4 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 1 6 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 32 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da394668c5)) (leaf 0x15a2444688b)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a62d26e)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe6dc6250)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x14d69328a)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xce595242)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1376674cc)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x102dfe260)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1686c929a)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbf57723a)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x129e4c276)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf55e3258)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14a864)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xdc5b1360)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14267d284)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x134838)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1538f6)) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 70 [69, 72, 86] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 38 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 23 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 52 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 34 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 19 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 12 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c4f897)) (.fork (leaf 0x19224444809) (leaf 0x2bb))) (.fork (.fork (leaf 0xa212423809) (leaf 0x116e2626c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xe3dc037e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x149e8c516)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xca58d240)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x134e6227c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xff5f73ec)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1646c1580)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xba56d236)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x125e44274)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xf15db256)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x149862)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd95ab248)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13f6774ec)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10ce12266)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x176ee65ca)) (leaf 0xea1941a825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 29 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 14 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 43 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 37 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 51 4 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 2 7 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 40 7 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb255d2b8)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11e635270)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe95cb252)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x15069928c)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xd1d9c336)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x13a66d280)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x105e04406)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x16bed029c)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xc357f23c)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xe214427849) (leaf 0x12de54278)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf95eb25a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15e6b5568)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xdf5b724c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x145683286)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11161b434)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x184f022aa)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 0 5 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 31 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 42 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 27 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x14624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11562326a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe2dbe37a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xe619431823) (leaf 0x148e8a512)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc8589310)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x133e6027c)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xfe5f525e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1626bd296)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb8569236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a8c4)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x12b826)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1566a5290)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x124898)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13de744e6)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10ae0e264)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x173ee02a0)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 14 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 43 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 22 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 40 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63cc6d8d3)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xd613425843) (leaf 0x11c63126e)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe7dc8250)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14ee9628c)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x122894)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1386694d0)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x103e003fe)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1696cb29a)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc157b2f4)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12be50278)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xf75e725a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x15d6b3564)) (leaf 0x2023e47b8e9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdd5b3364)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1438d6)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110619430)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1548f8)) (leaf 0xda1ac2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 30 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 45 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 38 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 35 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 20 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 49 4 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc568ab)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xd212422809) (leaf 0x11862926c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1288a0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14be9051e)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x121812)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13666527e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1308b0)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1656c3584)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xbd5732e4)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13b8c6)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x12c8a8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x159eac556)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xdb5af24a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14167b284)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10de14266)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1528f4)) (leaf 0x1622bc1882f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 44 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 38 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 51 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 3 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 48 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 41 4 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb4561234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x139842)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xeb5cf252)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15269d28e)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x123896)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13b66f280)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1328b4)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14f8ee)) (leaf 0x7a0d40e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xc4d82302)) (leaf 0x114197)) (.fork (.fork (leaf 0xe214426849) (leaf 0x12fe5827a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xfb5ef25c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14b8e6)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xe05b924c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x146685286)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1358ba)) (leaf 0x19e31c61847)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x1568fc)) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 46 3 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 42 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a64686869c9b870f843cc4dc1852e0a5468e4dbf84d609c46904dbd981a30726b7cd6f149536ee6b78a489b7335bc5234db79ade29126dacd6f148535166a289689b6735144b34db19a8a25926d7cd4512c536b66a289609a87350c4ad4dab9a8625626d4cd4312ad369e6a189549b4b350c4a94d419a8224fa6d1cd41127936866a0893a9b3f350449c4d9d9a8224da6cdcd65125d36666a788d69b2f353c46a4d959a9e234a6c9cd4f11a136466ad88b49aab35544524d8f9aaa228a6abcd57112d352e6ab88949abf221c6af8d4b10f136366af88749b171e143004d898f0a14926c3c78508f9361637587949b0708042fc87969b031d6423885ac9aff1e2404482f101a135f611583749af71e342bc88110aed35e63c883910422097a6bbc57b0a3615726bacd350b9a16c42f34d7389f213ec3d34c6998d234726b8cd2708d219f422f4d6f947e34ac5204d6d827e1e326b5c78901a2310c06b4d698f16157c2ae8635049610d401b87869897093462582549acf1e2c2ae880b0ab5332645688af1a8f11cc03b87929a8324cc69489349a87253c4a88d5182361e626a6c96b12da3526098878b0a861e326a2c95d1a62257a6a9c4a7015e1e3a6b1c91f123a23c43e988f2998f241c06489089acb359448c8907121235646b28d5d1a9e246466388c711ae23a46b28d4f1ab62464663891b11fe240447888f311ca23546b188c49ab3236c3e888dc998f242448388bd0f8a22fa6b2cd65198e353c46c8d5d1196356445d8d551156354c6a28d491a9a35446a18d411836306441d4d419a8221226a1cd4310ad35466a888609a9b35344374d499a9221fa6a2cd45111d354e6a9889c998f353c6ae8d5b1aaa355c47688ef11b6237446b88c7119222f445f88b7114a225c6638d4b1a8e21dc43c887310ce33244324cc7910e220444180cf198d35966a78d5d1ab6240c48288f111e6358447488d71192358e45a88ad0f8222ba6b0c8f311e2236c3e688dc9abf357c4318d2510c9357e6a38866998f135c3c44d4f919a34bc4674d5d9ab6356445c4d5b9ab635746a78d4b1a8e2224445888310ee21e44398867198e21926aecd571131356e6aa88a69ab335646ab8d53113535666aa88a89aaf224469688929aab227c69388a09aa735146a7888c9a8b35246a2887c9a9335346a4886c9a9b35446a6885e9aa335446a98c19182e20e26a9cd41108d35466a188549a9f35146a5887a9a8b35246a2886a9a9335346a4885c9a9b35346a78c17182a20da6a7cd41108935366a188529a9735146a388689a8b35246a2885a9a9335246a58c15182620d26a5cd41108535266a188509a8f351442c8d471a92304460788309a93350441f4d479a8621326a2cd451a8e304c60888329a8f35044204d45909e350e3c1884a9a831dfc41e4d3f801220240054d3d8012201c0054d3b801220140054d398012200c0054d3780121ff40054d3580121f8c0054d33800a1edc0034d31800a1ed40034d2f800a1ecc0034d2d800a1ec40034d2b80021ebc0014d2980021eb40014d2780021eac0014d2580021ea40014d238f0a1e043d14d218f061dfc3d04d1f8f021e143cf4d1d8efe1e0c3ce4d1b8ede002a68cc73f0015345e380800a9a2b185c0034d138c2a001a688c613000d343e30880069a1b183c0034d0b8c1a001a684c60b000d341e30480069a0b181c0034d038c0a001a680c539000d33fe29b800699fb14d40034cfb8a66001a67cc531000d33de297800699eb14b40034cf38a1e000a678c50d000533be285800299db12440034ceb891e001a674c48d000d339e245800699cb12240034ce3890e001a670c485000d337e241800699bb11740014cdb88b6000a66cc457000d335e22a800699ab114c0034cd388a2001a668c44f000d333e2268006999b112c0034ccb8846000a664c4210005331e20f8002998b001c20e80049987001c20d80049983001c20c8004997f001c20b8004997b001c20a80049977001c20980049973000c2088000996f000c2078000996b000c20680009967000c20580009963000c2048000995f0024203800a995b0024202800a99570024201800a99530024200800a994f00241ff800a994b00241fe800a99470fdc0044ca187ea002264fc3f1001132761d1800899370e840044c99873e002264bc2fb0011325617c8008992708940024c9184460012647c2210009323610f8004991708740024c8984360012643c2190009321610b8004990708540024c8183da000263fc1eb000131f60f3800898f707940044c7983c6002263bc1e1001131d6093800498e704940024c7182460012637c121000931b608f800498d704740024c6982020002633c0ff0001319604c800498c7025c0024c61812a001262fc09300093176048800498b7023c0024c59811a001262bc0610001315602f800098a701740004c5180b20012627c0570009313602a80049897014c0024c4980a20012623c04f0009311602680049887012c0024c41805e000261fc02d000130f60158000987700a40004c39804e000261bc025000130d60028023000d30ce0028021000d30c6002801f000d30be002801d000d30b6002801b000d30ae0028019000d30a600080170005309e00080150005309600080130005308e000801100053086000800f0005307e000800d0005) (q (ReplayFast.packedGroup 6 0x3b726a2cd2508493826704878a9abf19f433c8d1e9e573cac6af8d451a86368c4a68d411b32365c6b28d5b1aba353c497891d1262236c6b08cc711ba236c48f891d115a22bc05884b90f0d331e45a88c9198e237446d891f123a22f445f80c709a61e22663c8d7118a235447588ff198e24526cbcd9711ca366c6b188fa9b33366c6b18d9911fe245c6b289309abf35344bb4f2b92f226226abcd4d12e9368e6d18d571aaa245c7958d991201355e4968d551222241c484892b123e1f5448e4d559e5623f447d8d611e5f36544704f2b9b2a365c4734d959b2a3cac7978d551aae3cb46af4f2f999222ca795cf1d11853cb67968f2b0f12220422388829e5b1e447968f2b0f12220c22288809e5b1e34441804911013cae4408c6b11053ca65188d3514653c9e5358d3314d93c963ca8a791d6229ea791cf230f122cf417b8b3a9e472cec7278b3c9dcf1e2c773879717661cd45da4ee797660e045da4e339c662f7c7698bdc9c671e5c7198bdf1dce2f72719ce330f3536465fe8d3d17fd3c866028d3f180d36666cb88eb1b323c746ae88c69b2f365c7908cc91b213c8678e88c4999322b4664878700ea22ba6a6c78b12d635343c7854912d93c7e52f87990426297278ec8bd011622fa78dc91d123e14142818d229e332aac55f8ac115622acc55287f315353c5e03580629e2b10a42634f139a463c466978d209e1f082c11981ee9e1b17d43504f0b885a157a784c7971a12340c38a4f0781de3482781c65f1e053c165c9836117293c0e3318d229a271e5c6898d0b0e313c0624a842908493bfe26a8de89dfb1e5c3c885f50e3e342468986489df714ac37f86029df33544045817099b31e342b98cf519b2348a77bc7970e3620a438e4ef58f12339467684dc9de71a5c3c94cf58f1a3a5c67a85729de30a2c1408d209ddf0fa47528eed9d4602046904ea582263a92775cb03160a399c36787929dd31e3474b85731aa233d46c44d7d872235f2773c3bf1dcb3b4c3cb4ee3875e1e6a770c7890966176c26d4e0d8f2236fc69080391c19321e15d8c8705813b7e6a88dc30f323b76108833a9db715643c54ed98f220bc476bc03f04bd35266a485490f1d3b5633f87949da71d5c1e1879a9da31e2426f8ce11d9f13ac6914ec182fa05fc0c18d2104fa3b043d24ecd8ea61e5a765c37b07061e92764c7a5039a05f40ba4ec7899a1e1a762c3c70306059a761c11702e13b061bd827f04a93afe0bf810502d531ae63580450f193af61a5834d1a413aee05280a71a393ae618f831d1a393ade3c8826304ce1ef472787889d6b1e4c2fb86e50cf63ace3a98eaa9d63189411b87909d5f1e4c34e88290d3d33863c484df19c2136a756cdbf049d3aae34c87929d530eec18383b29d4f1c5c3cb4ea582fe05da751c17102ea31b4750c1811a413a7e36586d11a453a763ca881b0dc13a6e2c587a69d3305943df81689d2f15bc3c64e9586e61fc41b74e938de21bdc3d34c6b808e11243c84c8587c60eca729c78d0f22394c1cc8df304be04fc6428c6b1a41383e3478e0e9d23187468f4e8f97ca0fbc5f34e3397ba2f7c719875b0f253a0e1c88e829d1b15dc40785749d171b0435f8d229d1309843c84e87934626d2742c9e7030a27a2741c21104d13a0606c87889cff1e3c29f85c49cfb0c4473dc39106d939e635087929c2b0c1c70a4e7786220e4c1b64e758f2a127c34786e09ce706ac3c74e718a8a39be28b85109cdb0db43ff83709cd72f1c69c8bc89cab1e543768e549cd3186c3704e6796060b2c5824e659a4617cc3504e63851e0eb2730c28f075d397e3c487c301a9397656a8aea9cb72d2469b8b4a9ca32fa47284e5986220ea272bc7f7076139563ca84990c3620bc3704e538f220e641304e2d9c5a2fca728ce2d17e1393e37e82f30f21393624c84c89c970c0471e4e4989c2203c2714cfb8f16156467d85569c8f1e441c882629c8b124c22f4e4387820eba720c3070f2d38fe1e083ae9c7b1e6c1f08e149c771e2c2bd85130abd37ce3c683991be538e62be85810f4d38d669c8e349c6f2e4c1a78b949c6b0de41a38389074938ce5ee83d117bd38c639d836c9c5f1944408864e9c5b2fb469d8bee9c5738ac3c44e298f12110c7144e2b89b6206426e4e298f12176c24b84da9c4f15bc40f85709c4b195c32c87a69c471e2c2ab881f0aa938863b387690f4d387e2fe86469c2b38543cd4e1d9a2a348a70dc1190726051270cc5f70ea61c5a70bc1ad0f1d37866f087929c2b0ef41d84e1383521e3a708c3410fda0d0a707c68d1a3d38363c88e0d0fd60982706c2650f21382e69d83f29c13042c29087969c0f0eb43cd4e05845a08a468e4e038f1a04641c98d6c9bb308c46ec4e0187260e542b74dff8f1610c42bf855e9bfb34a42cf85150a2137ee08c833a9bf316442ca8dde9bef1e3c0dd81ae9beb0b241638d209be705043c64df18b9a174c3d34def8f3620bc3a64ded8cb619546914deb86020eca6f4c4cb0f0d379e1888de587c20ea26efc6b71bbd378e37386e30f4d3786686869d1bbf1aec6914ddd899e1e1a6edc78d0ae61e64188839506e937661178d1c9baf0f8404181709bab037406f8d209ba70f8c04381709ba31f842d64dcf8eca1d641d84dcd87c60ea26e5c3a91b930a6c14c8d1c9b8f05e43ed81749b8b19343c84d0d8f26) (ReplayFast.packedGroup 6 0x38ca828cbd91c653da65eb8f68a09f2f547b44e6b976239aa826cbaf1cd53cb65d68f2ca0972eac7964d8d97523632824cba71b19411e5b58f23a08a2d6a6a5cb391a95363e59b8d8e9cb72cd472d8f231685396e72d8b50a08b410c8228b2f1e462cfa822ce5b1699410e58d9041960e40fe578903d95ba40ee5659039956a3d5e54f8f1f9e4a2a226cfca5b1b3d369e52c8da69b53295c6d44f2794a636c2792cdb51e4a3c9c5288f1f14c13c9e7938a6e9e4b3c9453e4d6f944235ba6ddca1f1b7536e650e8db89e5328646db4db5a06e36d47948a171eae289a794cf29146940de500903593d640ce4ea9031938240be4d9902d934236764c78da59a9a25f26d6c9231e3935367738d4d1b5a36944a289211b3935366a6896e9dcf242c6c8c8df11e9364e4398d929e4321c46c94dbd9b7a3c846c88c029e433c846054dbd9b7a3b9c6c88c009dcf3c846044e6b9cd62f147738bba9cd739ac5e74f2d9e5a2f0c7738bb89e5b39ac5e64d8d9b1a2f047738bb69b1b39ac5e54d4b9a963c8c5a34d4b9cb62d526c7cd8f1e462d126c7ce5b16a533266648f231681332672d8b4e9b3f367c6648f1f14d133267938a769b3f3c945424da79b4e367c78f8a669b3f3c9c53a4da79e4a2a0a6d4cda91b4e3c7c5324da79e4e29ca6d4cf25150136c66d88da91e3e298a6d4cf2714e136c67928a7e9adf35bc6d88f57145d36c67948a3c9b7736ec6d88f57145936c67948a3a9b7336e46d88f57145536c67948a389b6f36dc6d88f57145136c67948a369b5f36bc6d88da1129236a26d7cd4d12e53c7678e8daf1b4e367c4a34f1d9a9a25c26c9cd931e3a33246c78d4b1b1a3cb2815c435006e1e1a814c3170f31409e5de8f4d177d362e38385190b3e3e9a77dcb2d16563bec59582e316593bee6c287929c9f393c17b87889d371ae435a8e9b1bbd36266a882131b123bec6c54dcb8f360f7c6e550258f360f8c6e54c698ef61e3c1b88375026e31a2811cd29025604540814f5196062c147758f50a043349c231845e9e1b1e4c3618f0ca03f349c0338062a03b1e641ef8f4a9e1f34ac7874f0b8f1615fc785501b9a4e027404180629e0334947804ecd83e61e4c6c181f51d9a1a6a737cd291cdd4066693808700c5405e6938062a02b34ac0fa830303dd404e69b86c50e0540466938e449aef35dc3c5500f8f360a746e6500d8f1e06ec0d94de79bce1e6a78bc0ab1a4e02141488f169bbb1e1c26488131bb9402e3c78e730fba06ba804c3ad0f35397e72f8e809c5f38bc3c850079a5e026a802c5730f19400e2bc878ca0030ec43cd4fff87521e6a7fec33b0f313fee2ba878c9ff315dc3c64ff78abe1e2a7facd2b0bd134e669c87409fe71c643cb4ff19a761dc27f7c6470f2134f669e83f89fdb02fc3c34feb898e1e1a7f4c4c50f0d3f9e26487869fcb1a7c3c94fe38d361e4a7f0cd2b03dd361e0458d869fbf1a743c94fdd9a5a11627edcd370e053f6632487909faf192c3c84fd5865a1e5a7e9cd2902053f4615087929f9f0a8c3c94fcd9a6e0bf27e5cd310a753f2669380629f8f02e43c34fc581761e1a7e1c0bd0f0d3f0606087869f7f34940184fbd8dc21e527ddcd33044d3ee619887969f6f0cbc3cb4fb5867a1e627d9c3450f313ec61a187989f5f0d043cc4fad9a720e927d5cd2d00b53ea66a88d889f4f34a42884fa59a6a07a27d1c71d0f2d3e862ad878a9f3f15543c54f9d8aba1e2a7cdc5570f153e6638f87969f2f099c3c84f9584be1e427c9c74d0f353e4638a87969f1f034c3c44f8d81a21e227c5c3ab0f353e260d7878e9f0f06c43c74f8589c21e227c1cd2708bd3e0627287889eff136c3c44f7d89c61e227bcc4dd0f113cbe2e2878e9ef7137c3c44d3f9a7e0fea7b3c35106ae1e92769c7970e663b4c7534da19b423d9c4938929123e24746b18f7b1ece249c6b1891d123e24a427887891212243447b8f2f11b6354c46e4f7b8f0e03943c48907121a23dc7978d5991b623746aac4b70f293d9e7b38d551212241c6ac8d55120e3dec7b38f791e5e23e446f8d931e3a33246c78d4b1e5a363443887bb10e53dee6aa89071ece1e1c47988f71ef23cba6acc8f111ee35647974f7991b6028c46e4f7783a206d2745cb031d162c127bac233046a34726a1c79907d21e6408c8d429ee726742c1899e9c3338643cb4f718f221be430d864e9edf0c2c68e4e1b98a2311c70d4f6d81ae1e227b5c6c50d9a1e9a796cf2d110935566aa89109c6738cc5f14f699c662f827b3cd551225332666488b09e3b3c744604ec1830205fc69081fb1d8209527b2c08903b605c27b1c5710f193d860b387d702d53d7e1cd838d0f493d76558827315653d6e58186bd16093d666998d209eaf28946ae8a229eab27dc4e989da9ea72ac432e8ab29ea31b1c3d34f4f8f0e02ec3e480b89e9b0e543cc4f4b84220d127a4c11906853d1e12a87b904a13d160fe829e9e8731ac22387889e830c5479fc3931e713cf60a1878c9e771d443a787a69e730dcc3f7836c9e6f1e5c0fe83cf06593cd635c86b50f4d3cce33986771bcb37943cd4f3188e211d46cdc78701861ee405f4cc7811235861f481709a9f05f40bb4d5d9aba353c0ef85df0f19353e2f087889abb07543c74d5b87521e6a6b2c2d90d7a1e4a6cbc443088a366613187909a830cfc3cc4d43873a))) (q (q (ReplayFast.packedGroup 6 0x109c6a2519f80da06040b5519d8f1a073c8cdc1191e7946663c88f5d157d465e7ae8abaa32b0d7c3cc4f2b8f2e1d4c2f88ea6a3233c844bc91911e55464e5ab902916b13c864a08e091285364e3c58d9320563c828c8cdaf20a9463e1c88376a31b12c421f90bca3173dcc4bd51898f3208448c3c3911ff94616397872d1a45460e16d82e50f494606258843f1a8945fe48f80e5123945f62f78ea6a2f712b42588d1e9f0b3e146668f7ea2f311c47555177902639e28bacd111a163f8a8b9c7891a4610ec768517187260dda8b7c78f025e075c709516d8f161ccc28f8e22a2d70e043cb5169841a3f82713ce270f19459e75e8e10a22f01ec88b516589ea13cc3d35125a2ae4492639cffd1f6208246398d20a0d72b445748afb20d5458e7a68fd6a2c30f841d9515f8f1615ec28d8d77101a3fda888c78f039e44428aec57b1a45456e2be9004a2b32e745cf8e3716fa2e1a8abcce719be3de28aacb871731454e4ce8149133d45467b9898d208d3c761c383c91a79358e5718af7161936ce6d98d631e39453e1938fb0a29b2aec8a5ca8f154945264ce8593133d451e2e88d80a28b2e4c3978b9498933fb46248fc4a2872c0c1698b04a2830fa410882bb0ff60b1274dce9b1fb61e9a89fc7991a821fac7d8513d96e22e1a89dcd571b7944e64ce858f133d44de1de83b29d3f2c0c74f8b0499cb339466f8fdea26b39bc68f51339cf233a47555131841e3ff2897c07d200d44b63cc8b7f1c6e41cc5c58b9d220544ae1f68798a2030d2488051298bee1c82884c5131f4d41ae835909120da2c8c8378d8f2211449e2218788a24b3bd47ef51238f1a15ec8018f631a9238c2890c91f123a447e07980f91a4144767d38d1ea23735243c5511995f62c4288bc0651f9144565888b22a22729346c18a4ea22304bc709510f87220dd2886c1d11c25442e7cd8cd11f3944268398b632206441e5ba910597162e726b2cd651a41440e83d904b1c5a413c6ab8e511b7944061a387a4999f333c66b8f78a1ff35447fe50fd8a7a150468f50fb938e276a87cc39321cd43de2328f8299fb3a9c67e8f98a1eb3e0440b8f7a9ccb1e4c6f08ddf08de3992879c78909d211e47c250f18f360f047c550ef8f2617dc3b18eaaa1db11ec7c150eb8f0e1bbc21990e98f0e11c42e88feaa1cf04bc1b650e5825e0e641b650e38f1e06e40e38f889dcb0f4c77250e187d204647b250df8f2611bc85850dd8cd219943d350db8f0e13a42358de8a1b31e5c3c5851f0e6a3e8a86bc5c71cfd360e6c181ff0f2543560b987d902e9434e68d87a6a1a33d341c88feea19f17d47c850cd8f360f8c6ad501181fa03ec3d24eff8f0e119c77f9010a19705fc08790aaa19315342a58d1ea18f022c0448f7ea18b17ac2fd8ff4a1871e3439b8581200943060e781b499b33fbc7eb8d0519b142fe2a385451a3d42f62158d44a1770c141818d1ca17335740458f7ea16f093c3f38252a16b06040408172a1671e4c234876321631e4c2fb908ea15f1e1c23684e91bd142b625987870dd211b427485cb1bd1343e7d18d0f1d4d351e6a38786a15705dc3e381789edf0c247b750a9811611ec15f50a783e63f82852c20f1fc1390e721879aa14707dc7f050a1822a3f4a84fc31b0632347280bc08700ce405a84ec03302663efa84dc5ff0f320e4c18a908aa13312ac7c150978e0a1c1c68f50958e0a17f47fa50938dd60b8c3c9509196222c4c7338af715b22b8a847c7930dca3aaa846c37f05fe35f2845c79907d2045c7fe508996da2e22843cb6d170533265ae8b31199142165848b1ca10740e457c508195be2be283fcadf15e540be55b8acca06f3c945504db595162a82793ca8b154d3ca67948f269b6327b45014db793da2822816d02d13ad40ee4e189d6a087270c4ee4d9d9b3a26d2822c97f132d35366a68990a08f25fc4c85041a0822e5c8238b80a0833c8c8238b849e473c8c820904516bd3c8e7918b6ea083410466490431665410681f9041163d40fe81e903f161540f681c903d15e940e681c903b15c140e67ab9039159d3d5e78f8f5715713c7e7928f1f15453c967928db71b6236d452a4f259e4a2a326dbd0351b6e40dc50d5035a06640d45025033a06240cc4f75031a05a40c44ec502da05a40bc4e2502d9b3a40b44db4ec987720ed47644d9d9b4a36744d24da59a9a36944c94d4d9b5a35344c0507d9842307c692803f1c0a00c2719cd27014a01a40314f138516198433582811e25391634584651a4e168423d8e449ce334a438385a31ce136462f284809dcf1cf42944d958efa19ba6d9cdb31b293c766d9890d1e3a3b9c4924dad9b6636b46c8890e9cd739ac719504da09a38ca828ce6b20a141ee8269050a0f32e445d15077971e2e8a83acb91174141ce5c78ba0a0e32d945bd506f96ca2de2836cb271a9541ae5808b16a0d32bfc58b506796022c52832caff1629418e56a8aeca0c32b5c575505f955a2b0a82ecaaf1585416e5578ac4a0b3367c54b4d6f941e35ba82bca111add368e4f189f89b4327944fd4dab937a273a795cf2b135d36564868dac9b6736cc6ca88e29b67237c47c4dbd97ea36f26abcbf517f1415682a89989e574154795899a9b5f36bc4c15055a0aa355c6d98dab1b42368c4a550559b5e261a829cdaf130936f65fb8dbc9c5b2fac7164e3397b6) (ReplayFast.packedGroup 6 0x17543c34e539aaa12d43c451bd8ea646f2639cc730f3131466288e52a2d3309c8b452a18f1e06ec7c450a39eea34747b790a2a37746ec3cb51e787d202046e38c65057d43b6338846921d944ae89591e6a31b15048c651db997a476a8f1c73b23c60dd286cc37f21b1435e86b878ea12b1a2484a50998b3611a484c509d846242727a4c79907c23d22853c22f0626429a94fc68721d94a763308ef10cd647e291cd2390f1d47568ea87929e3b0b7c78e5045a0a6411294dc7970ea6343a94cc313062a347294bc79b0eb2167c6f752958ea61e6a949c3110f31385e3ca8fbd1d3a385c25480a90f0d4a466ec928f86fe0dba946cb231b1d4a2e2218e96a51301047df5287837a06dc3d25169a13e45a2942c44119b14a0e6ae8e12a50310cc815824ca4ff15fc7fd527d83a2371a884c523221149ee7e087cb1f8d49e6186830f1a39354e05580ad1a3935566aa8d530f0d49de836906ea4eb2a1c5475273a4ba49843d24f439e8611143c64c5998b2316c0b352718f0e01b46cd4e5b961a47ce8f98b211cb549be3928b9498c33184632816698bf317c6318166a4db30cc61581d11d4549ae3c38de910163b1a8aec57f22b949a61c98798a4cf1a4c34a8ea6a4cb34046914dd5986630c46158ea11ba949160459244a4c730cc618891f123a4484073878723861e228dbd1b72095445688a8d8ea4c32ac41448ab2a4bf17c47fa4cfb99f637b292ecab3050a2ac292dcab10fe62aca842d0851991496633f828f0f25495e14787929d23187c74852558f363e2c3fc9000a4a73bc4928c7910df2110c7eb52278f1a04bc913524f8f121be47bf524d81ca140c3c351fda3fa12a446e8db31212241c8e180a111e236b28fec78711e6355446e91fca497440407880f71d7949264ed89f0a3671e2c21991b2a3331e1c47991fca20f47c48834f199e324662923c6f90f1145e63ac9178a25f45e43c94dd59baa44ba750c17f1d41488e8d39222a48b0604803524387820eca920cffd19123ec291fc7970a3a3a9a91ec6830d0e347a91ac137183e08c40199234a47700cc1264f6781c2038c7b38dd49d530a3c1f18ea8a4733e1c3e58e129d131e446cc87e91d1139267248788a147082c14690a2a46f0c4c85252359a3a3aec7df4d45888215042148d44a4671e1c37684331fcd48c684986ed23f548be1f48ec2a3b3279c8ec89e89d5b0dfc75650b786fe42da7a2d0930dd23d143c9522d813a027c68e522b85ba1e92914d1f116e9489e1cc8d6ca44b01cc75a522386f63b2c90282dd05da3f327e7c7e51f9d48862368d22a43f1e641c98ffca43b1e641c98fb09f1f0d743cc4f8d9f1a1f247c74df388ce17c468f521ba4361e5a628c7910f1a00ec1cc8e8918a237ca810c79319ca40826a3c0751a8d3b068c28d2d1a4142de85b80351d81486e7f9881d1f31486669682cf1a413ab61158eaca42f33dc7fd521582ee1f0c0b94fd5820e3f52904c03505c248226b5cd5d1ad5321e01a8d20a2fb1e5c68f909722f935ae0448170a42348446b58c871a4135560518d550f11484e54d879115762af47a98a871b6943b625690eca4231e2406e807f1ed9483e7e28c5f1f85456e3c685d922b537366e6879aa41b0bc404482baa41713a4767520983fa0dfc126520788863dea902c0e101c61e92901c105021a3f4a853c28d041e429a900cc931a4147fe3c5837f0f2e147c39a8f9a9e8701247a18790a3fb36cc6d6917f120d47ee12587ef04a547e66988d22a2ef1e4c8bb8fe2a2071dec3c75079a04e2e3483c91b7220541ae8138efb23262b045698abb20d544b6813912ca3ef409c881504da04e4132836cefb20d933268c98efb1991412681390489e473c848c98efb1b26444c7918b889cb73bec72d50539e42414a794d1131e513c9679091131b263c945534da9a22636a2819cf211b2640cc5044da7a226369a82cd11320b136be7908daea0ab3c8482a50399b26444c790903915e53c7e79091131b263c7a81bcd931e42444c81b502d9e42364c81650319e42364c818503d9b26444c790903c9eaf364c79091131eae2b326a6cd931e42353281acf211b2640d28facd931e4240cc5014d9d9e42364c6ce4da59e42364c6d24dad9e42364c6d64db39e42364c6d94daba32236aa841cf212226364c841507ba04e41ea735d0271cd5414681390509e5b409c796504ba04e412a838d19320e141be8c9906e9b1f3bec6c74d4b9df62ca46a551f3a3262d828f8d19316c547be24e84a11a3d47b608b8fd2a3d7083c15d51e9825204b468e51e78f32479608c8176a3c70bfc3cc51e19a921e2a8efc135026e34728eece8513e9476e3c48cbf08723b428e8c78b1e1610b42bf91d0a3b316dc2da8d22a3af084c3cc51d59fc620947ef51d38f163fdc8e8c81d1db5473e5588f13156547361cc813306d9472e0198fc4a2f31ba48bc51c99aba05d28e3cd5d1b8d4716138803504a5470e48f84f11239358e3c98adb1cce358a8e0ce090a3e05aa8dfc78d0bb6400a8ded0971a3e17c439051bba12e3cac68f51b98f1e04bc0e78f86a36f2e7c5bf8b86a36b1e2c21491b38ba23e6a8d8cb93230a2e528d7c78f03a202847c451ad9b263c846d28e871b3a3dcc4c651ab86de20041b851a9a1263ef28d3c26d04de1e928d2cdbf040e3e5a8d1c7871f861efc7e051a1886e)) (q (ReplayFast.packedGroup 6 0x46b28fbce8f23ed409e96989b11ab241548138f2123263bec8898d9320823632791d2d31362356482a8f22a05f4b4c8174f259362356482a8f24a06735644d89032a0c74b4c8314e5da5a6397281cd2d31ab226c482a9038a06f35644d89036a05b35644d8902ca06335644d89030a07b4b4c4d88d5920aa40f26a6cd591a9940d66ac89b1206947d66ac89b123e936766ac89b11b3936966ac8da49b6735646d94e8793623a1a6d5c9b11b5546464d89191137a2742841d2d31362356482a90829c5b3a3c7164e519d1e39429cad2d315a14e4e4d889baa72326c44dc538fa5a62b4a7abc49724161342879c789092e1bec87991729e3f26c49698d591e3e40bc9ba8f56a71b4c4c6979184a173044c0bf8ea5217205ca679cd51231133be6778cf31d4d4e2e9a590d6a71300d47e3537b9b063d1a770c1a71dc24dec1c88f389dc34dec770521f87d2487a770c1a7034a028405387890f2a1e4437c877b1b963d043c684431dc2022c91753878886338466c4db79b6e36e274bcd511d2d4e1637c92fca70734846df81f104a54c560839314a7031e2437c9206a6ff0bbc69f537d823242aa9bdc31506263aea9bccce126414dde2fb9342a6eb2a6c92d8a9c9eab27847aa53738332065469053718f2619c43748fdea3bb274c4ef91dc9f6f3ee43eb8fb6a6572e1c586932aa6df1b6c36a8e78a6db48a45c5536b8c42188c68f5369a05609329b3cde31cf148ee170923aa6cb1e3c0e88d531f114d6e170935aa6c70ba497053619b6a3fae6d88f289d5b348401a8eaca05740ac3c54e33810e0a447194ccb9f7a332c7f5535f9a3a3aec6e49018a6bb31bc63a90aaa6b700d412b53598946188c6a253579ede477c1b75355a0fe42129a9c9e7031227a29a8c38506e148f668f923d1fe935566ac8789120e470c6d251999d4205e26d6cd591b5a46626acc8db11ba35646aa8788a61327244ed93089cc30f8c73052eb81124baa9a7d2ab15514d361f1828f1c854d2e2cc859b1a3d4d2618392b2a68f36fc0c891a69de71e4c779882d1fc536b66d68db3238624229a2cf6f06e94d0e3c986e51cf1463630f918ca6830dfc1838374a67f48148088f7aa67b04bc860533b9a8e01cc7f14df38f2645dc6f98eaea6731e447898e2e9b2336443b653379b0607f48bc51f9859e1b2c8fc520d84220fa4906533595623bc4559532981124ca2999cdb913e2281a998cab1265f4a74559532d851a3472638cc711a414cae8f98b70a6530aec3fa82bca64f358c8f95179a2f21e4a6dcd0551b713ca682a8f289b7741546dd5057a0aa415a6b7d0551add3c7e82a8f1ea06f415481b4f57a0aa3d5a8fcd1f91a41458e1c89162a64b1e3c0e78e12a6471e64108901d18de3ff2990c7910df2336298fcd83064a3e6477283b2a63b083c3cc531b852619fc3c9510798aa05c262bcc5518ae0aea62ec2c318ba0aea72ac7950df239527c9c79b0eb219cc7c94e6d873239b2830ca8f15563c6482d8ad320c22b9c8328afb24ee2c44839928d220e47da78ccaab1e314c6614d8085203d4c5e7ad8aeea62b0f3c0b153139f1e4654690527f8f1a10f493f4ef7870a0dfc77b53118f1e46e43e59110a50b1e343119284a61f26742cb899ea61b1e3422185db19e94c2e558866b15654c2674289f0a60f2d9c5b853058a7e1e2a981c38506fe3e42760d1951d81499688592651f394c061dc8d3ca5ff45746b352fd8f2a1b9430d8e9ca5f710f43358fd89ff3400c7fc8f431e9a3e527d3cff7101a3e72974d2e91f4d4be63ca86e525c94bde2fa921aa44348843c952f59a66348a760cf8f1d814bce1b28f9698db07440ba8c6d02e14bc63cc918707224bbe6378fb2a5db11ec7bf5221a44237826eac06d1ba94ade3c986b7256d4bae0e88170a30f461c3cc52e98f3235448c352e78e0e39ba738cd511ce149b603e926ca43f1e6408c921ea5cb1e543798e68a5c7354490a52e1830605f43d252df9aa244726b8c5a11ae14b760bf8113242936663c88f970f7a366296dc08b24f94b662cf85a11a3d48ae173922aa5af1e340e7812f1c053b1e3c38ec7101642ba82aca152546284a838d07120aa4b544ca5055a0aa26aa96ac99d133e26343ef898aa5a72b2456382931daa1e4a88ed09722394b4627b84fd1a454b3e0b18c7b02c94b3618a91eca597080c7f052c986fe07d41264dfb8f320f846fd510f8622443a7f9c7971fe6209c7d14e159c2a1e6a62cc4ab095e347a630c4671f05317e62f8c6118b2401a963c78d1aba07448939004a58b06ac3c752c38f2636147ef510da21a1e3a960cb99170e2dc495fd1f3257b2c345878f5b15de41fa95dc78f03763aec7394c6b8f1615ec28e8f9c9e873d0c6358788a5730a4c3c9867b0f294ade2fa91769d8f1e1c23684e91d8d4ad63c78e730f9e3e1a959c79b077a49526d0cda113a6277a958ceb91ffd4abe3cb87551d4d36a67f38ce71fd547c60dd81b4a1a71dec73950cf8f2e16042be85510af6378c6918727219d34663cd87970b3e14643aa8def1d4e3fcc68c90d2a0db41b48f84d4b9a9647c2837cd4b20dd36e66dc8da8a0e341544d651f1a3e241c26cfd1f116ed369e6d391131b3e2a62956cda715294aae6d38a929b1f2c946c752a99cce1e4c74f858d0b163d42953cd5509361e22952cd55096e1e22951c78b038a) (ReplayFast.packedGroup 6 0x488665d8e9ea8b3516491053fb8f222a747ae93faa8b7377c2c68f34a8b317cc8bb5127a24e493a923c7950142491a9e7ca8f279d515e2f6908e9d0301fc740545587c637241d953a18f2a1ba49d09054a8a71ba49cf54518d5a4342819c9d32065513e6dd9056a89b110c6704d8f961a363a878c28f21e14de63c8878d0f12176c37c9378a8974ab4554544999da3922a23cb0f1b1d511616e92e0a887372480d91eaa0c33ae48305441a6323472a1fc46d0d761a8aa1ec28f1909491e9529246a73f12649cf543b9dca1d4c92a5247a48e3ef27b2c3e31ec93e2e77287531f15355e6ab8dbca873354c7bb4e3f851e38faa1bc4671d5550d66668d22a5a3247c968891ca86716142c387a6992f325c3d254319b66411aa17caa9285b2afc9c95079a39e41e2a15cd5d02e1509e5b98b87173e412c7358d57284e36f283ccaa9157e4e3c8329078a8533fac7935011923e404448e53b787aa4eda6a7c1c71a9d4c2e9f19395261636d48ec8feaa0f32a949c993e315f641e2a10d4210f29509e7b4904917322e6c71b942596ce421aa11d081257d324e64982050579508637992fc9f5700e47d553f7937e271c82193f69fcb2bf45885031937e40c47428feaa6871b949a188151fc94f76970828327b94d1e9a3818f234d507e6608cbb244150769958b989b4f2e4c7608b94a42f267490b899ea19f10e48024cd18aa6334486752359846308491a5057a0ae369a6b7cd6f1b4d416682b9058a0c735bc82c4d579c5a355a9c7d38f20c53ca69c78ae8a7274e3c5735071a0e24e4a6ddca0d1b754e464d49390a4470e0c9114ddb870a376a942d2850f213fe66bd8ff89f273e4c3cd52b1a5621e6a6c6cd8d0f25398e731879a9bbb37743c3512da25a1e2a9e0d3c10f254e8695293a0a43f487c3cc534da69a1e6a97dd2fb0f21358e0e792c69d1f3a3c3ca5319813a4c62884c53d221138467088798a57b4af46b14db19b623ca2a0dd1f321022c32969ca0b140e36ec969541980ce058aa0bc91f123a501489054159a8e3f228fad1f51e51504e0389006a82305c462d8176a81f27c46db511595fa44526dcc9d326114f769ee8ea0a06740cc6dc540d893e128c68f4ed18776495281fc789241640fc7685105a0e64412743ce872085502e6c282e11d5d36c68168e851b613e4e96c8f92a277412c824913aa79311ec7245395957a4e528a6d14d279147de10891f6a4a337b49284c6598ca0af2a04c91f01d224729f0c91f123a4f848905407a24a1b64670532f85e24cba9e2c0eb278938967128fd6a7ff4ffc79454059a664b427c6cf8d0f11500e4f389e923b206340c48f58a803367c5c553ff9ca236c29feca870f222a747ae93b499932ac4559930b1991484e8e793b4a4b74e5492d9212a7f72a949f153f9839606d29fbce8513e14fd65818b0527e70b3416887a4a7e303d4925507996222b8c9468af71a96396c83c53ef941636ea9f6c6d922494fae3848b94a7d32e4c9898b94a1734b7485c51eb87be34746e491eaa7cf269c9c84e059c0a45a2997c29b265d398e1e08e62a7cb02040bd51699b9245a468e53e395764e529f0cd3125a14f7e12d825d1e8d4f7613e92e0a7b7411c74352d3a55636e49694eb19d621e529eccae315ed3eee1358fbaa65f021415d4f65822a3d92835caa920b639745438aef151e4b4c5528b03160a41ac3688ab11552416c72e8a8715de2a3c9698aa522864cbc83553d79d0e27229eac7110e1e3aaa817c5db25153946743903aa3f32c0c582914323f13da67b48e50a6c34d8481753d39b6a4cc481753d195222a928fcc6d123f13a5e74b8172a79f2a949e6caf727972aec9e4d39515c5465e8cb93949b1b1d4c6c64f818f1213a46728f80a78f281c6dc52019d0e27244ed4c5d858631749004c6d811231b29e2c0ed0f494f0e1058fe0a3ef31746df5279a4f244da81ad0351e51441688291f6a78317dc3a99132a77f2e4c9c68b94a25b15ec28e8fa0a57b2b9457b92bd225a2c3284ec03d013e4272830d0611a393e360448f8c9f7f00cc7df53bd9b9244da980c1c305ce4c029ddc0a103763dda7eac797077a3f529dcc7610ebe1e9a84cc47b21314ede1da9000a76b36d481753b39a0e340c73c53b1816e02d412653af93ce06344f44c779c2631dc739535595b24d529d6cd59207a2bbc7ad9084a75701f469053a7820e3f4a810d021274d4ea619b8cc6a1bb2ac486e8ab29bbb10b42758ddca74f34346914fb79f6e1e5a9d2c1c9036e3e1a76dc78b0afe10b476d53a3a45e354a9d0c4a5093244343c4539f8df23ef28a6ca9d0f222a1c7ae914ca73b377c2368eaea737071c0da513b9cd63da489d5399a28634849cbcb03059e2c128cbca9d0f222a445529196a4332c0c582914324323a7a6c6c5f71d5541062fa920a9df74adc91052178b12163c6914cff99fe485a8c9c5f1212943ce3c485db21e54dce4f3937313d140fe40b8f8099ab17c49a54ccd999a33548024f219a5e348a81bd037205d364e3549370a22717c48974cc98cc2348a82ac7950ce21bcc7de5307a10a3564896ce6715b144ee7168e51227541866e48f0ea09f413c7284e8f8dd219c424c86f51f794b4e9698e8f20c141e67478d9f20f244b49834d59a5a635644d890551992444c6c98f21207e2c72835d2d31d1e41aa8d6c9b11ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x37d61478df5058935fe2ed8d5d1afd37ae1ef8deaaa2730cc61a8791045636fc10383911b3139661ef8e58993f1e2425986f919c13bd63c484431de9325e04394a89ebf073ca544fe98cf61e52875c78721d6174423888191fd1518e1bf946299531e2c219916c993b476469693531a413c1e7ba836ca513029c0199288989f313c6488f0719393c868a48f2122a532ae6558ca91ebe51ba64ecc9d192d387e70f87909a7b06fc69e523d9a3e17f491e4e8b9d1634b46b24c7b98f6327c65187a49e7b3cf40888d20a2cf1e6417f91669f8b3f8c8bb8d471f8954466ae8176aa1f022c0b951a5a34a3482a7bd4f7239d4abe9578796a6174f8c9858661156154368f98e671619504e0409412aa17084417882c4aa131bbc219873328b9541e3cd8307256542fe3c590bf1f35541618a836caa0742ec9d34eff8d023bfa8cdc78d0726466aa52c7870dd2119ca524f8388c211dc7c1508b8f3208448455501986630ac77754ff9b5a4f6a8d6d1ad0f154b0e9618d83049953f63c98cbb1982377c3398fe2a9f7330c660917f25a21e2289fc78909321bd4724536984564da263ad07112f236baa5cc79907d61daa9b3d3670f2542f674890bca8b31e4c3779458a91352243c653f9836e4fe26cecd9d29714a266119288a42b1e64089921518ea44faa62cd9d29894e769ce8792a8f751ec3c554e58b965392a6ad4d50f2d3ffe3bd8794a92f525c3c84e079c0e1e6aa3ed47d0f354e7e9cf87949c7f38fc3cd53b7a76e1e6aa0fccc3283d4dde9bb87929caf1e6c72b8ffea0370a5c80d51178536029488b4f0f85323c3aa4ad4950f25426633a90989acb35945815151a2a21e2aa7ccc2f1856454aa7bcc351862454aa7acd51027a3fea87bc68f21ed3e5601b8fc4a6874d0c3c94c479f2e311c7ca4f8b9b0607cc3c98f8b1d55312e1bf8c4aa9e70dfc1ba4eb39b0607cc75987929a7309cc69c54f18b9653729abc37f26ad53be274926a9cef519c73b4d319a623a2a8fbd1f70f2153b628e8d66a3ef47dc1088f9698e345746bd4f3d9e7a35b463854eba3be0db2a74ceb1299d337e3c484e919be3df2a73d2a30b963e227d7c7991f661f6c7d754e5a54646e26b2cb0522863592932d4db24c94fc63c4920b1a4611e47be524ba4964fc40778ebc9adb3cf46228d6ca02b083c80a54e39efe039427354e1a8f61e2aa6fc78b0b9614fc8e854dd8f1614fc63554db8f2e147c3aa8d0ea9b3425c3cd54d78ef61e5280dc0692035535628f87551f45534e750808b1b8d3e666838d111fb138763ca8eb104564e7c3c8523fa47e38747cc54d19852308c6e483e3057545ae39a916aa99f0e141b750a18252041c85054cda3c20dba928c7910c3649429edc98b0f1a1e2c4bc8f7327b54bbe9778ffca9970e241c79204a9931e2407182eb1ed9531e3cc821125e1322e64582c4a59707c4965521182264842a62d4b9278d387e3798e1ea9872c3c8f954c181124352706d2dd1c194f760bf818127ba09fc1438d20a97f09d49704fd18f4e1cac80e52af8a3e4aba8bcc7930cf645e2740c78901ba3a0262ec5d70bba3cd29b3cf3526cd4b7e96f921498df31bc62e50098f360f7c84f90089e1f0c747875289a3d24a227e7c7931f9e3f426f4c78708e21ba46f450bd9a3e45ec85e54bd9e86110c6bc54bb83fa0a92a5ccdad20a626549f38db8a43f1e641078313243d457e3c5853f22bd52de21987330ac15086a108794a87f1bbca1f54b587160dc2a59d3ef277627f28fac9d323e952c637d84790d6552be758861b221e1e42859c7930cfa42ca7e4c793203e3f243c38d470dd23abaa43c06b1f91454e4ce899f0f163dcc3c69153290d3fc60ae92b49e773cec7f854ad8f1e06ec8d754ab91e61e1c3c4890922fe40c2a12d1df277545568aa942517353fa63c386ef08663fa2705c3c51c1552a608c8d60a94f4ff483f54218ce25082a47d48f1a415296905926aa92f09aca4b54a39cba4192a50c46724d5527e9b18f96a93b0f5c0c18174a68f09ac1389346a9373a8413c92e0a39b1e543bd879b239a0c443cc54998b8e147c7ce5385a70a1e529a3d481268d47363ca877b0f36433414c822b2399525e1028f96a92b19c43ae86b926ed4e768a2939d2361524e2bf8fa0a9230e141ba4e198e66147c70c537f87ce4dfa62fcea118be3482a47c06d200d52363cb87330a2e1c1c70c548b9d4203dc970521d8f32046490e5489a8ce34740208e02a90f051c6904ead82fe06047565485a3e64f3458654838f4a4b840e08166a5a7416496951558f322dfc71b91549fe33fc43d354678266519aa40c19703263482a3fceb906ed51f618893b6a8f725e48a853238f320f7c9915479974a412a937d26f17253b2e1ed83d51d95317e0368c5ea343468468f54778f320f7c8c45475856a0acc7ca54739e863a22703c3e31c0d51c615382a91f2951be1ee937ea8db0f8408c8170a3cb0f848f251cda19a0a6c8e65249938e49249e3530187064c028a8d04527ce45449c84fad9d963eb2a32c0a128c951ae39a83749d3305fc74c54698f120bc47c651cd873247341b694678256347274cc1091d31519609781d723e1518e18383749b7727c46dd542fa55650ba7f3c787085e13ac7f3545f9b5a517a983cabf271d40e681c9306a8c33d4c543545fa08a4f9aa2ec5f70c6d) (ReplayFast.packedGroup 6 0x1e641c98f489bdb4a8c2e38f88a49b247c48e9263249a4cc26d4cb030d8e2c12921c28f2485489e3c68043244d3f566f38798aa530c44a944ca3953a1e447ae905e9f9b07ec6904ec387c23b0a9e2c1dd1a7d4fce13b94bea46735749c052b388864aca759c1f51d661e5a650cdad11e236cc6508906a50f1e54417939e9adb1e344c58f7326353f9e8ee93ee9a03340467c8ffaa64b06140bb51e9a3d24c928b5d16b1af952c635d94b0a05f40bc3c64f838d1e3e0a62bcc570f3153fea7f903aa15f1e1c3cb86ef0bee42bc7f38cfd1a4532266148c230f360c646e54c5784560e4462b81a706d935966238d209a6334c46b24dfb8f1610a48e94f498f1a1e647a48dfb191235b282ec3bd0602400282dd05b20ba4dd45545207a40e1e227e5cc3f1f955346178808904165342823cdad208d4ace37d84e69943037403f80daa63726549f354a18f0e1ba424f94a099d708bc7f04e979e9a446a7e2c6850f293a661e78e98a47708c491d4d858f2639e46c28fc4a1ab435474b4ce399c633ac72452259a8e4892a15cf4d07261e3429f90049c9b1e1c9058e4c9c17071c0e987a4a74736cc6d689091caa23ca90ed21d0f323ebc6a08d51274532be65792e11c1544160dd8f88a7473d341c8928b0f213c663c785db1cfd41ae3c986711cf1463e115918ea0ab1ba482a50798afe3f72a96c9df13e930fe39187290f4d39662ec85e30f4d43c63cc879b062243c43cd879906221e3c72c8135026e372a72cce59150e27fc3cd8c7523221e64188878f187e1e2c7b9952d0726262c4bc8daf132a4f9c4e68da120c64a3c5b3879707be0e4454d879115b21e4c5d28b7f17a61e5458c92a523fa4f6c4e48f5527de4aac554905b1cba41e49e38a8f20d62a9478c8f5b0ce24e4c833927713a6373492a943b05320adc9d18789120e110c8828799022e47b40a88172a20b3aec3c388f1256e470c6d88db5272a2b8c57e8b11251a48a48828b93228a0cdca15903ea7471f3c9d1507993a64c22835caef1552416c5438ad90f262dfc547906b17262e548a29195243241e272cc79b0f320c4461f836f2a5a1e4c3ca86e50f320e443c8861b254a0e3c1c4879b06221e3c72c925526363b946508fbd248e393c37c8789256a4acca3e81b7250e4a8c123823f0f2e1e2c9bb923327e64f147e652f98f2a4a9433892f8987f1e6c3c787990f2a54b41c992a51d620e443c88f4d0f260c441ef8c3f1cb2495498d8ca30f1e1e5495283631d621e4c37282391f7a491c3c586f90f0e10cc3c492b51faa4a8c39995091c4636a46f64ca3950e328c3748787247202846ae8789224e110c04593f71aa23f4c0a88172a7ef389c3c54c3f987e1e6c1888dca99471e6c3c787990f2a396498d91fd254a2c641c8879115b21e4c82a8fbd15de1be43c4879b0f1e1e641889255256a328c63a9191072653844e68da1071e0e245d28b7f17a627fc959815f02b606dc5b38fd327b64fd48ee833727ee2e4c9694ded8a3a37b2a96c79b0f320c4479c4e578ef61e5262bc79918ae02b4055929898af1e248f28c570df21e5262bd5270f324794727879104220fa462b8791062a4a647ba8c371af13c869878f209f9f1e4c14783c11f9d4e8699893e2a04326fc74290349c534a6461b8e02a3cb1e648f28e2906221e6a714c77b0f29394e1f192ea9c2f0bbc3d254739a5e33846df9472a4870f7c9214e959cb21e6a8f2d1e50f1a069c0d2819f1d2a1e44a6b879b24aa3b943cc8ee11cb20f7c3ca8787051e0a6498d87930b8216f43748f391c2e3d34a748e530f1238a477c928a9ca71e4c3ca95250f2e394c0508d530f0e34a4a6f86e929e24dac2df846720413a560d38f3907221e62878d0f10f3547960d38f3907261e62773cee708fd549e0d3952723ca3a543cc4e018f221e2465f843b19ae3f6274ac3931e714796a9381a7034a394c3c691e50f363a543c380a10f2a1e242ed8f390f320f841c88791224e110c23d8ef91c013a568f2879b0f1a3a54a93952527420f8c72b53a18f2a1e5c3c986710dd2537ca1d8efa9e7b360c129546d9ee61e2a8f2c77b0f2935b608c8d6d23ca51b462d8f3ca5cb1e5437692e4aa3f547c3c5552b9c123e6a74ad527034e3ce474a879107221e6274ace950f0e0284a9381a71e723d34a9583930f3154ae3c485c126193a563cc8e950ef61e527cfc78b08663e7a74ace952a4e069ca9487932a56549ca9487931d2a54943cb81a7274253a4a78552b8f1a43e475893a0aa531e6c1f08e569d2b1e44a9395250f2e069c74a83851e720e643c694f1a9e21e2aa93d52706221e62a93c79b0ef61e52a5bc51d296d3d661898d529b6f40b47428db6a1eb43d43c45353a6a63d648ec5525aa4a1e54183877b0f3554963ca877b25654de63c8878d08864de2945d28b0f19548e2f6934aa3671ccc28f91b29da33b443cd518f86fe463a8b8c37f22e15486079806f1f8d547e2198f9aa14701cc98a90a2aa3b041c8f6516d8f16171c8b64f679ece0d4c1ac9204a86b4c34a1a551b81160224a8cc7890bb612cc893511ba2360db266bcce11ef6335c6915131a2621e62a8bcebb258942fe28f90bea6172a949f1930b156539b61158e6c993b4ebc64e50c98f320e241a38fae9c030e447a68e012192188470f5515a26639e43648d22a03b1e641c883112039)) (q (ReplayFast.packedGroup 6 0x3942a27ce871d0a4cca745d1f31d162c32aa0c789120e470c6a6544192f236ca650c979207552ce189820d230d3ebe3cc83911f5d44a63999128aa731e6c14795389f371e4c3b18fe2a44f1e340eb9226a65f0f7c108932ea8b71ae4a19945a9e2b0a3ca9c50bf8f161ccc85f51efa3de172c78a549b8f360f7c7314dc19b8254e276bc21105e23b5aa4cd4990f1552fea5f827b1d4152fea5f949a9ed73dac8ae55539b6e477276bc7911eea3b5c68e53db839a061c03e8174aa730f84a9c4c5185320a6c8ef9467205e1e3a654c5d1195136e68238e50a78b0bd49e2555d8f36322474a8f390536519a85fc42b217d318624f8c60a2a3274c74289db1b754de63c484b326f15196a3291510f1a262c4fe878b12f23dcc6d7931b2ac136ce6d993e727224b54a185151a39a4542804d557132a4e446b6897b2861517e3c589791ee6517a63fc97920893f9e6d58fe6aac3410c6db8da123ba5582759cc231b063acc63f8eab1dca4022a39d4730f214e4e56093929e532b04794538f95824e3a82dcabf1e514ab6956905aa3fb4ab455552aba556416a655d2ab15554f1e4f993c698eb31d44e54ff398ea27328c8cc75232141c683889ca9b6f41c44e65043a0e246428d6d1ad208540ee8d6903aa08b46b44e44dad9b5a4112829cdad20a536ce6d990449f170e147a68374990331fc6408f8a995f329c6574d9d9b3a36da8d2d1a50f21427e613909ea3d347a43c75533aa663fca700ccbd1c0145c617f9170994b32946555515aa2a1e4a91ed36b2479540e6129502a94b12b4a52538ba7161e3a819cd9d20653c6678c878e9dbb3b743cc5563811249f282ad0550f294416882878e9f0712b47c1505da0ba1e6a9a4d3490f354a261169288a9830fbca60527ba4f61e1a8a8cc7522a251944fe9562a2a31e5440d87912ab65554543897922a247f492c8de70f3151963c589791b5e51946b6955b0b8216ec3ca9555150e1e34aae87911b72241c484907118a24f6c115879b060e4a3c09b813520494f6e3cb8ca911e636b49ed955320ae1e2c3cd878d0f2e147c8b68f9b0c5652cc09b81351942510492c95409b7325e46d790710f1635b46288db327b6554c6dc944eaabb55744bc8daf20e21e2ca328d6d18a216ec2e0955b0f36555454392b111e636b49ed9553289e274c98452b184561e2c21991ff221e1e62aaed555150e1e5430d85bb28ca1e348af878b12f236bc6b690710b8216f42e1955b0f36557495893db1b6636b448488f308861bb42198ca90f2e3d5c990879925261e6c1838137026a372a958cc510f36554c82b94b3026e04d4958555d8f364de49498137026a1e641888dca9eaf330c7ab5465a39a51943c84ca19bce1e628fecdb31b5a242447986ed1cd143d621c90f4a7473384a1a5379a6f21e22949cf4d25263ce27cdc6330c623e6aa70d1e50df21e52a2bc793231a357ca2b8d1e9eaf11ac7ab556398a2558a6b7d02921f21e62aadd55b0ef61e5285fc78b0b8e42faaadc7952ab61e34aaa8a870f1e04bc6b794e11b664e8c8fe89070f22075c1158ca09adf27fc63a8c511ade55749f7555baab6440c3ca4fe79b423f9aaadc7952ab6241c6d9900d0f2a556c3c4947b0f221be4aaa8a870c36110c7b889071b66029c05291e51e1218bc318879925325514957878aa01b1dec8064f098c3620bc923547baab6241c6d9905320e251ec6288f0918ae27fc6b7955d27dd3c263ca955b120e36cc3bd900caac735bcaae93ee9ee340a4aad89071b66414c83887951ee208ac3bd89ff21ca51ec9ed95629ee31e543bd878b0f2a556c3c487910df25554543861b088640a48c687991ee21e54aad87890f221be42219029120e36ccaaa8a870f22186c4179545248e40327b8c7970a3e1d5438287070e66425c8bd92d91c1e3e0c734862d0c663dc48b18f091e7245746a48fa0aa8b0dfc3c89555150e18b4a98916323c60dcc806822f03420294aa2500d93fe414c838897922a231446b793ef2aa64f6c0e7812f2019558eaa98c512ac34fbc6b7555f9ede4a427f3cfe71add556eaad94acaabb27348ee555b8ef61e52aacc9d31d0a368aaabcdb320a551963ca812f0376519486087890df24792aa9c9cd13923d52aaad55513fa418c63a9552aa5b274c742952caaab25e46d790712aaa25e46d7907113a6554c742905913ea277c4e6878b28ca35b2aaac9071b66454462889cd23ba41629a9d3af29f24c3c9a952b187c64c646e492b0a8835344a20555393a646447428da298a346444e68da099431e446d989070f1a010c1788ca118a1554633d8794a14b44dc3cb509fa13e42927d3cfa70f15553e29f878a9cbf00fc72f554d810e407aaa5c4a50f29390677287531c820ecaaa4c67b201d551e6198c2b03763a840368f60aa8b477c91c55439d623ef27a4c78d039e04bc7a455418f2a1bd474e4f1989663c62a9fc0371f3554a6a94879a9dbb0f7c76e4f2f90363cbaa9ece851fd54ae68148f38a4b74fec92d93e2a82706041649412a4b3496495c879aaa771dec8dc5539878236d618883b2a72b4f8c9ca93751b6954de09b8e7caa6b357477655338f2e145c90d85ef1a3d39a63ca86f91cd154c6314862d1fad472e3c3807305c206ec8e5552f8622490a9e4d3c90f1151de9499476a5a71e6494c9188a7ef01cc7624f498f1a) (ReplayFast.packedGroup 6 0xbfc85390bb23be08c41b755cba0ce41bc6c795caabff399caf04f37a0a63cdaafed28d1a96367ca00907b173a57ee83a8d56abf33fcc8ee55f79caa2422ae5cb7f0f321e5c5b48e372b9557d6a259274abbf419c57195deabe7413c6ab55f1951e50cc84895ccabbb419c72d927716e241dc5c38b9f2bb9509e83b9426abdf0edc69e54b586f652d26b8c4ad1ae1321e033935ea4e3468c9388c86abdb4ed484055eba2864cc2a0ec9791b59579eabf8181261d3cb679695e69a634efc698941cabd3126497255e7a3e6576a8d0d17b234157968fc91189ea704bc79f505ba0b63d4c9495275a60e3c247a9cf5324e9578e71b8b669f773eec16a82d70f493a2e5bf8799173a2e7c5c98b95228a2e1c1af8e8aabc3419caefcfe52b99511e834907f20de511cae555d5974a5752aeecf692ba9576e9c88d56abb32bdcad493caabaf25e46d955d5abaa355a652d077194938b683d8e2cabab412c9c855d39cd641dc9148e3716f946465b89190aba32a6c3c8905f28c24aaaae7d0652232573693b928d2b9741cc9b68ca5a0f62e74716cd5720eb412c8275087a10e2e6a6cfcd9f20e936f66cf8b8ca45348a483a5191a4522e326d0cafd162541a657d90689b472bec5894dab9b56368a821d0431b4141ee5e8907aa0a32f44828504f97a2413a7b4cbd320f547ce5e99050a7232f4c8275027a04e31d46d78995208e4e444e38f5527de4d3ca168afb16224a349148b8b13b64ccc5478aa527c62b8c57b8b0d23e62dc45c38b9f1e5a3da48c88da120b24aac72e906524ee41dc7358dbd1c5a2fea657c77b0f354e8e9d1878c9d67309c7594c5198ae3142a2dc6b528b532b66568cae9f233e443cb54bf8ef61e3a6ffcdff0f1143de24f90f69b1b36343c950bf996242fa9f9d3f3297d427e14c909ea31f0bfc8c74ca7994e3292a81cc212a0547be8f787869e5f3cbc3c74c618cfa31829e2c3e7278952cea598798a35b41148d652b998ae4ae27c1c5a11f055476182951ca513307c9445583ab0656da822cdad208957268eb8d40ab8f397483353a1a7422b8a64ec35d0e5a465464e4f918bea1cb47c8518787de461aae2c7890dea4bb286ec79521ba1dec3cd50dd8f323cfc3cc83110f2a1dec0958133204934ee9398d3b21b945268a494f6a1b324243c495ab2ae1499693290d8a4af34247174dc58f223f644158dc4ab7f56fc92b524da7c6493492d55c3ab861dec3ca5559a32255628b2d26f2a8a35cc8b255c38f321e6cae1829905365702ae1c79b06224332ae0d4671e7d56fe76a9384ab7b2a1c8a5547ba8f63faa701cf430886380a97acd2722d13a4e93795451d254c3e8a4930f25e94246577909125262beaa19caef20d2419457d8e6715b2563a949d05b25263ca2775ceeb1b5250caaddc91f0a0a2472adcd26f2a8a1e9aad8d5b11b614aa648f891d281214148fc5433a8664aa2926c78912124932adbca9b0f22512cad1514f8642453a926d24d206956d65488aa524b556cea309036ab63569c61a93e0ab5f4f8cad293beab5b1e64104834b1f6956ae4f4818513cd30d661a8c33266956a665d8cbd1991569e6618cc5199156966158c2d2669568ea1694612b1d4bd697a9152a57b4af48f9516597262e5493791b10e564592a90d5210f0d568699a93b4ab3f4314691559d920e36c2acdc8f3208e3944a9e55999d0e55f2acbd39515c555fe4e9957eab2b1e5c3b185f12435406e6d98dad120e406c4785593a7ae4542ac8d3e31e5132768e78c9cab07512cac1558f951e5622806ca87269e4034abe8a8eaaff4f5cabf558da7ae3a1aac5cf27272956268fe900ca85f3d74a174f3f86223cfa824cf69174a4122ac3cd83255d56163cc834d0602044c1f08d40aa2b05440bd50958c324252a7bd03b1fd62a1c9da94f71e3d52ee1e794ba9bff176c90353618f2e3af47db51ef996632d48f74f819a1a3e0469152d593161e348048d4d25a9327664e9360aaef04dc3cb9577060e1e3c1de877b24a94ffe4e98e8527fd3a2e7458b709f4f3e9c6ff95151c71423e2d285a7211d560e7ae942ca4933a1492455819ee64f5c4fe89d32aff276cabece85266555ee4df944eaaf32c0c5829143276a1b449984e658ce23992abbc1370f1e1dec3cd52fd9c9e4bf2abacf5b15de2bda979c791045608fc97955739aba05d276bc79107223b5a655ca8f1955469e3c3878922fe23cc48489fd0f163dcc4bc89d31b613d5e6df8f57234d457e3c585c722bd55c68238e511fd62a6c3c893b5249a3c7a9a9cfeb26a636c2ab7c73322f955b65488f26aad704bc3c755699b9237aaab3c08323bd4cb6148932caacb0f541da8db4a4d340a49348f38a12b17bc84a53aba756466262bcd490f154e8e3c484432746481a6c6c6ef1b1955165c9872b17294af657792bc999333247ae87909e134c1c949938e9e6f36b46b6897aa65308441f482f1265142ee3cb8d1d2176041c79b4f719ee650c4728500993164022a3dcf211ca14036a16939325274dd455253bd87c64ef2a43c0870522521a7abc08107b2062c0ba54378f261a04a1b53098f3253ce17f8391045653ca96ad3d7231641129f3c79104da0ba47cb52d7aaa2496474a519d8f1a04bc8ce8c4525ad547e3c587332a3d42de9ee90b69f6f1e5c17f8fb69b5b36b49f3939125aa411a958cfeb22a6))) (q (q (ReplayFast.packedGroup 6 0x4514396948d1e3653daafecb7f2bf936a66d48eeb1f964862a0ac78f03a22a6c3c3879129de513c3c589bf11e23cdc4e389d313b627fc7429333131625e4823878d1ee64ffcada8a910f2a4d645d286e916321d4ca848ad929ce50543c781d11c2604d409b8f8901124fac1f18dc902ea1e640a68db4a7d71e1c3c6944f1c2647843c594e723a253bc3ca86e909323b1c8d891c32bee1e62a0ac909282a1d2484b8b7f286e4fac9de54158f0e1e34a27878f03a2384c8f0878b29ce474409a8137153623c482989bf20e23cdc8ee89ff27de271c4e989db1d0a4ccca25898b12f2411c7b993ff15221e44a7795b52122542456c95b71fce574472e8aef20d22c649468d4b15c62bdc3ca9359174a1ba433d87531212505465b8d2708ce5284a1b8df323be37646868ced1b0655c48d88d2320fe31aca6193d51b3e2d9c5b88dbd173a412c89d8e6b1732355c5c3904f213e2df2a0ac78f03a2384c09a81370f1a47843c5878729ce02243c8879526b22e94a7786e90cf62c64a2787532a1227fc8418e530e9637246a88e6f282a347aafbca9b11e2414c4df90711e6e47744ff93ef138e274c4ed8e852666512c4c58979208e1e343c58f7327fe2a44ada90912a122b64adb8fe72ba23974577906916322b8c57b8ba507d23a94a8093352bee41fca618b7f2bf9420e48487870f1a47440e88a9b11e2414c4df90711e6e47749f789c713a6276c74293332896262c4bc90470f163dcc9ff8a910f2253bcada909115b256dc7f395d11cba2bbc834928d1a962b8c57b93590f320fa47529501266a420c68f85172a3e2a1c86c907f2986583484295cb2759420e3c386e915b217c45bf913323624ef2abbd3ad284d505669585f123be505475555d3826a54128acd0b51b4d3f363c682ff06fe478ca669004990b34b49f85447826a54729decae311e2414c8388f3723ba4fbc4e389db266656dc54d944b1fce574472e8aef212241a457b95fd2986396c83f8b03160a1b2cab85487a4c230d4ad28e0b1ddd513ea27879898db0a6c8ef544f8f2e38dc17f94ef0f0e1e54374867b11e2414c4df90711e6e27fc7f391dd27de5744a848ad91cba1e3c54d8791138e262c3c6878b12f23dcc823944f2b6e31b422191c309321be45d289d327fe3a145488aa524b62b8c1f490b906fe38748d594cd23c604dc09a94872bee4ef4a234c6daa122b644789053137e41c479b91dd13fe4fbc4e3878d0f163dcc4c58979208e513cadb879516d23f9cae88e5d0f1e53bc54d878912122e944e993ff1d0a07445488aa524b62b8c1f48089245e31b46428fcd2b6642046d08b19251a45647ad8aef20d241fc83795d2990b1e5c1de808907d20bfc6429455053255dcb045159a51a2da48338e5b20de45627e6c79706fe498ca048fcd26c1572ea0491f8a88f2dfc5b490811b42511c5778f5b2b95574ea619158a8b3377ca2c51b796e236f4b02907b1aae46dc82754878f1a110c61a95a5239e4cd47508cf501024722a84d5090f313ee63b987770f4d542673388f120a626fc8388f3713fe3f9c8ee93ef2ba21e3ca778a9b0f22271c4c5878d0f0e54bc85395090f12241c22191c31a9a3a141f48fb90f2a19ec37486f9093238745d2878b12f23dcca2791f5289649d4ada905b20ce274c85c95b315ca3f9458c8e55150e521c9468d4b1cce27fc4df837f16ce574c72d90832b4a56a49df8e74a90f46ac8ef94870342540499a90831cb62dfcaf14fb987d21e5c1e7837f05fe07f47dc87950cf61ba470e960123560dd4a4381a1066e441aa84d0a70f1e3c5c8ef83e9011258263c781d12c1139d65bf95cca5f31d4c3ca86e90de619cc30d84330e6617dc97c90951cea5424a1f94e721fa33eaa77d4ef269a1e4a959c4970bb64acaa77d4ef0ef61e52a1ec3c1062250f2959c47909d24acab06cb731b7a509a656ce5b1d1650045b39525194938b65b98dbc9d172dc46de96051d1638b283acae32bfd582e9ff93b4abf7395454355e3a51a352cafe95e32ba553be56d88f120a626fc8388f3713fe3f9c8ee93ef2ba23974a7787931536271c4c5878d0f0e1e2c4bc8f73208e513cadb8b192bf61e4cb058798abf71e2448391c323ea56d457189d31d0a56cc8408da11cce419c9468d4b0f26399c72d8ba515b657ec3cc90750f2557ee577907f210a2dcc6de95faa203497493991011959582e044878f03a23c5c853922f23be354c7095609a56a384c6a992cd022e052c0bd5075aa5e399c5d28b7f20e957de54d879111e21e1c9da95b32bee2a1a83ad28d1a96396ca0095fd20ee38dc83d8b671aae3a2c83a4f9faa3a4a42ab8c78d0f163dcc4bc898b11e21e1cad995711e362a1c28e857b0e663e7ab03d2e123915666abe9599231646b2a13d4270f3156ce54d87912b663c7a9c3c78d0f224e1c3c4560596fe41dab01d06f2ba72dc46de95fb8f322dfca979077170e41ec5cf95faa84f2dfca134cdf8f0e1e2422184990df2337aa92ce370f3153bea7795250f2d53be3c587970f263aa43cc878d174a2c643cb8f730f262b6c4789053137e41c479b89ff1fce47749f795d11cba2da454d89c7131638dc4bc9047289e56dc9ff95b515c62dfcaff515996d245643cb4cdf8f121e1c66f94eea2b32dc46de91592096413cae98d56a7a7396ca61914327a641fab00c79706fe) (ReplayFast.packedGroup 6 0x4ac64df93b5186a569499a9373256136e64c58db90f194ac69318f1ea75707446188c3324da1f6c9d5554191e255043c35397937e450c9cb95ab256140e67ae9306a0b7416c81c543991e2414c4df90711e6e50e44ff8fe723ba4fbcae8944f0f3653bc54d8791138e262c3c68787253e38fc7ad8fd50f12241c8e189d31d0a276ca7f93331fd6512c93a8a91154a496c82d87950dd219c43cc831107c254a471e900115b22d9c7728ae3256e507c7f2921716fe2c64af4928d174a2a1c9b689791e3e4204aee4fd5a872513c3cd878f07c61e6474a8c89053658268ef96089c7f1e1ca77944f2872541c5b38aef11e2414c4df90711e6e27fc7f391dd27de57443c7879b15361e444e3898b0f1a274c74283e313b64ccc71f944b24ea2b64adb90690f2a2c6437492770f1625e47b9904727fe56d45489091251a2e947ea879905320a6c18891df201e186c54396090f12241c66f91c31e3e454c83f8b712bd636f4a13560981125822807c79b07c61e3c92a900f219a4e7c14c829b0f12477c04481d1256a05340ba529fa89e4d243cb545ba8b641aaa1cd4ef28723d6c94f944f0f362a6c3c889bf11e23cdc4e3905320e24774821898b0f1a1e1c4e991511d0a276c82b95d10f320f84a9483111c2a2b64799900116ce3974772878b12f2537c7b985cb0a7e411c728940f2b6e419c5d287951632508482a86e924ee2a1c7588efb273a2a3ca6e8aa51f164c349268ae31fca4a349148f692baa2e745bf936ca8731e645bf944f0f360c441ef8d5b051e2b6414d82990f0e1e4458c8795253e53bc54d89bf11e23cdc4e3905320e24774821898b0f1a274c8a88e852692546c4ed90572ba240045b38e5d2872045c3c5897929be05cc7b9904702a23944966940f23be512cadb89fd27fe39baa1cd44f0f360c441ef8d5b051e2b644789053137e41c479b91dd2086271c8a890572ba239743c3934916ce40044e989db1d0a0a6c14c8b19253e53bc54d898b0f1a1e2c4bc94df1ee6411c728940f289656dc73793ff13fa477ca1c8789120e470c8105439aac60534a1c4e6f95de41a493b8ba5152256d48488ae3251a2bdc9b696052bba3da474f95d5228a2e7282ac795094a4152ad1ca9b0f224fbc9a795a32b564cca94fc7972692513ea6b944e9b3f3a146dd4cada56e348a97cd5b320fd454e5778ae315ee396ca619143272e41fc8a995b29b731e2c4bc8f731b713a2eada8ae2a0732bbc84890692b993b9e7738d86aa133574777544f8f1a53bc3ca867b289e1d4ca8487870dd240e4a0f92b7242e23c482989bf20e23cdc4ff8fe723ba4fbcae88ad91cba271c4e989db1d0a4cccadb8f5b20ce1e443798ba516322a6c4c5878b12f2457482393ff2b6a2b8c7f2928d1a963a2ca848ad911e2414c4df90711e6e47744ff93ef138e274c4ed8e85266656dca7790391eb62a6c3c38791289e1e2c3c687950cf61d4c374941f256e485c4c58979208e4ffcada8ae31fca3f9cae88e5d20ce1e3c5d287770ee62c640e892f9150e32b4a848ad9153626fc4788f37138e274c4ed89ff1d0a4ccc4c58979208e4ffcada8ae321024ed461a95a51dde1e62656ccad0e961d243cc83e124da4cc46d38d9f28a64a7c310878b0f1a4dac87e8e6f1aa2394a6cfcf5b15b223c482990711e6e47749f789c713b64cccadb8a9b0f0e1e44ada8ae31fca3f9cae88e5d20ce4a346a5878d0cf61d4c374941f256e485c4848d9f08ce364c6304d9f9eb6396c6cf878d0f0e4d644c588f116fe5004a138b9d275a44ec48f891d2b76502478d85070a1234c428e9109187e2d9ca0a91bc995b2c649468d4b1eb62e945bf8cac9d171e2448384432386514c72a84991c3a56cc54390811cb63a2c3a58749253e262c3c6936b16fe4424a008cc92aed3a2e7ad8e5b1d0a274c4df898b195a3a2cb068b7d16ce4eb41f490b91f9a30d4ad29534a53f119c94f54158e2248f281cd50915b223c482989bf20e23cdc8ee89ff27de271c4e989db1d0a4cccadb8fe72ba2397457790691536512c3ca8ba529de1e1c3748b190f22262c3c6878b12f23dcc82393ff152256d4571909115ee4a346a590390f221e543c394ef0f1a1e3ca84944f0f16505489a8cc70dd24a9c76391c303a21e64a808da72bed40e63c4890719be470c72a95b3150e41fca61960d2bd72bbc54d8791210a57ac81c5135815602b404481d10f0e4d6437487531ca61d2c3a48d51226a50dc6c18799245e354c6ec909ea26b02240e88799245e354c69590fd2269331e54d88f120a626fc8388f3723ba27fc9f789c713a6276c74293332896262c4bc90470f1a1e2c7b993ff15221e1c3c894ef289e56d4848950915b256dc7f395d11cba2bbc8348b19251a352c5718af70f2a4d645d28cc712121e1c3c88aef0dd219ec3a98ad9153623c465b8467294237cc6c68ced150e436483f94c32c1a42148a19331255240e2663c909282a02243c781d1153623c482989bf20e23cdc8ee89ff27de271c4e989db1d0a4ccca25898b12f2411c3c6878b1ee64ffc54887870f2253bca2795b52122542456c95b71fce574472e8aef20d22c649468d4b15c62bdc3ca9359174a1ddc3b9867b0ea61e641f495631d4a48bc66381851aa6354469590fd1a3e420c28b85cf1b52396cb06908520fe57f44bc878b11e21e1c5c98b951c6e)) (q (ReplayFast.packedGroup 6 0x40ec86d8aef16fe4a1c54e944b207241946238e5713fd311e58c8b6721b61e1c24c86e91d8e487c7b9879b0cf638745bf93ff188e2a448cb8e4f21223ef48db95cd257a2e4c5ca914527fa1cb4a52948d1d214a1e58c878709321ba47638f730f36535c2218e55250e27fc543863b0ee61ddc9ff8a8f24b647f478495f1236245942bf9079885a3f72623c7990722084490f8b7f0f0e52f462394971f2e4dcc7f58a91232e4244ae691b1085a41e2a27c79b289e1e6c935877b0f2949ae3ca89ff174a1e6490f90db07d2274c3c384710f361d4c3c491c3120e399c5778b7f11e2414c37484990f1625e4a2f8ca91ee6174428f90e924d63554aa99561150e10a4278957f27de2a3c95591fd1e12419482a8e6715de1e6490f90db11e2414c3c4945f2aa64fbc3c58f730f0e25e46aa957f19522a1c54791fd2ac24aac78490650ba21ba424c8ec71c9a1e6c5d289d316fe53cc5b38b1924ee41cc83d8d57209e412c5ce936d251a4244a01898b025e073c9dc50558f222a6c22186f9154a2c64943862125b2374485c941326fa4cd44c593e31b624152a27d1030f29415684893b520a957a6af49438a1b71e6c3c990db0f32429ca27960987d21e3c78b9608ab3305d40a78f88a1b71e6c86d877b0f293d7e7af9438a1b71e1c3c491c3120e1e4c7338adb243e2bbc5bf879911e2414c4ff90db13163cdc96a95411b6e3d5482193ef20ae56643cb8b691c6e4c9cae88e5d20ca2c6493b9073174a41ec6ab904f20962e749b6928d223253e4adb53278f325664a798796ab3323c482990db1e6e36dc48387870f12470c96a8f55208627fc9f79057131655043c98e6715b6487c5778b7f0f362e9458c95990f362c645d288f120a6436c79b8db7120e1e1c3c491c325aa3d5482189ff27de415c4c595410f26399c56d921f15de2dfc4e994f9255a57ec72e942720ca46dca019326ab33566495695fb1cba509c3c5897920ca46dc7b9903122724c9aa01c7870f12470c48388f10f1625e46548f73150e36c4547925aa2732a4492d4e4d8f0e2e4c5ca914523621cb472654f993a6276cabf93332b3253e489c9402ab3326fc3c387892386241c4789598a1b71e3c3cc90db0f361e1c3c491c311e2241caeb89ff0f1e1e4c7338adb243e2bbc3cc90532aa655849f78ba518e62d9c58c878b12f23dcc6d296030f361e641c9878f07d204640978f4120561e2c3ca8c7316ce073c3c38789120e575c90f8b7f2772174428f8f730f26399c5778adb13fe23c482995612aa64fbcae88e5d20ca1e243cd87870f2239545438a9b16322e948e1890726a225e47118da5085a55fcafd8a8f284e2a94ad75603aafe26fcafd92ad27fe509c72e8a9124b64a3483293272c05436e6398796a0571e3c0e78dd9220e44429dcc787093249a43cc839302320fa49dc822b0f164d442e8851f29aa4abc7118d83205610b48c2938d21b6386c91855fbab0657ecac7514f839e1e6408c83e907260dfc17f914f06ea408c64b8dd8a89f1dec3ca521fa43e1e6c3bd8794abd31e3c0978f412bd140de81b8f1f2bf757ec54e55af95de46dcae695af264d57d63c88a9b2be9496e3c393fb24b63954a274c73872604bc17f8f389c9b10b472653d9a7b2416c8a28a912b6a424482d91b717262e5472d9195243155e6abc92bca43f1e3c3c68799072604bc1f48119039e467490f919b02e2504463980871c5247a2681cd031b89415695e91b7a51a352c8db4ca58f361d5484b8deea36f46dca928ca4a73f450c72d542795de399c88c503b91e21e1c3c48907238640ea6decfff0f3557ae1cb93c49e43485c6d34f598f1e574c7098f5906d955eeac7942d2af630d4ad38f20a0f313ac1399078a90330d4a4051538422311aaf6d5a52bd932969468d4b2802329266fd04513b5403e2e8851f1ba14b4e1f482351eea045c96955dd97264fa41999410a7731e64108839d1f694df60e7937c9e6b1e4c79a93b8aa170f7c042950aa7734ee47ef4f45aad64a3285dd0f71a3d4a9e9538497222132a6654878aa36746cc3c55525aa4a2d9aa86d0812a1955ae7338fe49c7f399c833533da3ca4cf2a5bc57b296d44363c78d53221954a685093490f2d42863c390a12a5238fc3cc91710f2d50a674289d3137e23c43c389071aaa40eca14956aa2e31e54a6b86e90cf61e3c70e9170aa531e6485087872a5238fc3c987950f2e0bfc1c9837f079e0dd485d8eb1052201ac7a292869bbb1e1c24b85cb1bb955ae4df93e324b630d4ad3956aa74b4e943c750cb839e432aaf4c78f1aa645ba850d0a10ef61e526fccdf91e695206ad2948124e539b60838fd2a1431e2471f878f025e1e5c8b780ab015a3dbc8509290a1771e5c1bf90a721760e4c17f823106e945c60979170a0b72a44ada905aa42f0fa485a53e587d2073c08c818127c94d863cb837f26c155ae79093feaa5338fca9487970f221e6cab58794a35b26fc4bc91ad242d3c760de8f1caad71decab58e6caa531e44a9491cd1c7d54a63c88e3f0f2e54a43c752179d0a4cca71ecaf72b4a4f2a743c9bf1d0e367aa94c22b07320c1c87354ffa0e2410aaf2d5e525193f561bf822b03f609ac12a4e3f8f2e50e48468798a93f4fcca4f4e519ee63a1ca0789d31ca14a7e29f8c571c2553be23c8e4898db31b4947544f950e3c9a725ce4b0f35) (ReplayFast.packedGroup 6 0x1e3c3cc822b0f2a0e44ae9921f21ca073c08c812f2a764e948888313037a0fa486594a926fe3d5c88382b91a3a30dc74153b9931640dc57295ff2362369c8ed8d5d2a01542656c8ae32bc22e4c5ca939d06ba542281bc787238623c481b4ca993fe23c4829879b0f3225e46d6955327de55843c387892386241c6aa8c7f233a53e4956878b1ee6436c3ca84990dd23b1c90f8e8f1eb61bd43bb87730d0a2c64a798b67174a274c5bf8471195217447228de92772332c5438e4d09da13bc4c59097151e36c4a0191fd1e124a4caf08ae527fa1884820936aa33b436c3cd878f0f3208ac3c587890f0e1e5424c86e91d8e1d4c90f8f5b12f223c46aa89ff20a636b4aa993ef2ac20e44ae994f3174a2dfc3c6919d1ade43940e78119025e5394a5a83132912466c8d593511c9a444462a9107070646e46e383e506720ccc63e95e7255a1e1c3ca84990dd23b1c58c8b670f3646640a781811a663eec4df930f215e2b649ff8a872bf63974548958b2bbd436e3c3879b0f1227fc47890530f3225e46d6955327de2b6c8e189071aaa31fc86d94f92bf61e4cab092ad1cba1e2c7b987950932487c37a87770ee62c64a798b67174a2dfc83287870f361e244ff88f120a61e644bc8dad2aa64fbc56d91c3120e355463f90db29f257ec3c99561255a397471f878b1ee61e5424c921f0dea1ddc3b98b1929e62d9c5d289d316fe32a49dc898b1b62500c5718e6707d255acaf091b717262e548a291652a1a1cb489f93fd011611e48b991c90302369a832c9bf27fe2a4492d8ae32bfe2e4c5ca916506ba44fc23c91b12a1334b4a8491daa7731e6c3c787990f121e54a7981cf025e4ee286dc7930f1e08ac1c895d30f1a467487281cf023204bca5a83132912466c8d5911118aa0e0c8dc91071b8e31f41f2833906663a847ddc1f91f7550ce96c9108a0834b6488490411a31463e8ef918ea2573e4c96c8dd12255440ea8691b69e2f3c5c853907ca5874b0c7f14c858c42464a913c78d0232489aaeecb93172a4514aee872d19094f9686593e5266943a621490e89ed715f42c08f6a993b2e4c5ca91451939487e3cd921f22061e5290fc799243e50cc3cd94d7214202240e8922f07d2436c1178d532b31436e3cc921f0f2e1e1c86d94330f361e5433d90a1266e0bfc1bf81d106ea4ea47db521f8f3250cc044921f21b641943ca879b0f0e3d7ca1981d10f320fa4178822b2a2623c4829921f0f32517caa9878b29e62d9c115943305e207441f489d321b6419458c8795174a2b645778b7f0f361e1ca6b917113fe26fcab093ef21c23a147529501138e36e46df89db278e3fac74192ad152200e472e958927324fa4ae74f5f8f223d7c8b8878aaa27544ca808e0ca2e317443ac84710a3e4d4c6e89562a867419456c90db243e2bbc5bf87990f3623c482987870f12241c8e19433137e54a48388ba5163245c43cc94f316ce1e1c3c4879521b61e6c5d288f120a650cc4df94ff20e254a48e1890720ca2b6490f8aef16fe1e2c4bc8f731aaa41148ee8e8720ae274c742903b1ca257ec9568e5d250e41a454e944b188e36f44ff51718f222a6ca1c94d71caa45c44ff8a8716ce47749f78fe7235a4d3c547878b12f24aacafd92751ee63554a14906927fe4f62a19c7870f12470c483906515b2436c90f8b7f0f321e6c478905328661e5c5b48e37174a53cc3c88a9b1632535c72a917113fe2a1c4c58f3725aa55046db8f5520864fbc82c878b12f257449a78f7313a653e472e8db120b550ce3cd90db0eb21e1c23887892386241c8328ad9243e2bbc5bf879911e2414ca19879115362e943c5897928be32a47b985d10a3e35548228db7150e3d5482190590f2a2c64a6b935313fe274cac98dd12afe57449a7937d2bf62a3c72e898b20d21e1c3c491c3120e2bbc478902d1b624c2c571909115ee46dcabc8e5aa6a745e49ac93529fd3147c3c391471fd21744221875908e21ba424c917926b237a468685f1241633dc8918eff21fa4472a19c79520ca2b643c3921f0f32436c3c4930919522a1c478905328be36dc821955320b225e46aa878b1ee6564c9558e5d08e217443cd851f174a2d9c4e98f5d0eb2470c4838b7f0dd212648bc877b21d23b1c2f889ff08523934abf92d9151e50cc6e891fd26fa262c6d88f2727c64244837907320f6355c827904b173a4db458c928ca6a717c496c51b58f16147c88d946b236a46ea832c79b20ca535c3c75065a0ca1e649a990e1265141f6115839105e2477cae983711aa6347401f907d047a3a0a994d32928714d4e8328799214e1e6c1f4808903a248bca6b8d532b3141963ca879920ca1e5c17f837f1c6e1e6c8508b690f0e1e248e1890721b6487c5bf88f10cf61ba470e89d326122e941ba879115360e4c4c58f3725aa5564afc878b12f23dcc3bd91511b3a40b44ff90572ba2512c9a995f51632416a832d0650f2a1e24a2790db0f361d4c3cc921f0f0e19ec37484991c3a1e2c763914f289e1e644789053137e41c490f878923ba1e1c8e1890712f241143c58f731aaa3a1c5d28e6729e640e28a7c79128723d7c22186f9072604bc8a7808b218e4d447be85690ada35bca728c6b1dfa3b3a832c7950f361dec3c7503996ce23c48299071243e4774a7f90570f0e25e46aa878b0f12470c48390450f363a1472892ad13a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4a2a532fa65e534483e510da21a54a463f8ec90f1e07443cc83e10f261e1c188878b1e663d24a738ec90f1e31fc3cc83111e921e4c799910d0f160f8493692dd2a521e1c3a995e9256e08ac1c8916b0f2a574c88d86e9283e45746b3851d1df634b48e88d212546081c9b2829903e23f82a73d0f12002539c94f916f0f2a3b948e894390dd23bec8b58c6aa21b31fc764878f03a21e641f087930f0e0c443c58f331b9e3d242e8910d0f2e1e54374912f0be2559c7ac93590a3e17443c984710f1e4d4c6e88d4921ee4b7a7acc791045645ac7ac8edaaacf43c4800815f1f1144363c7831103a20f8489b9447053244346a99566ab8717443748eda9d9331fc3cc83e101120c447648c7f2b861e343c385c90f320c4404483e10f26552c6e7879529ae1ba4aa48e4b24aa1e5c0ac91ef24fa471c73f878a9d934384a1c82f104560e44845837529ae372c1bd92552bd600fc764826d1d053b5e3cc83110f224cbca688ed6a3df3aac3c54ed78722422c76b4eab8f0e1e4c2388eab23de3352a2cc5f11f3531fe3cd8c7f0ef61e52a5bc7930f16537c2e5853f296e516286ad57321a9452654d91490f2131fe3cc8c7f235a36b4af4d4390f1e04bc1c98f39062657a26d6c9ff11e225e46d690532aa64fbc63f8a9b0f161e643c78787243e1e6c3c891ad0f2a3fc42e886850de611c43748ccb25b61e5c639878d1ee6262c823957f28965584ae895f505fe0dfc99b8e3716d207444e98f5b174a2c645bf93ab1f6e4d84ad294092bc21e64b0491acabc32b64a1695e115c656d46d893a9121238741ba52db8f361d6423885d10f1e147c96d90f71ba253042e8878f0a3e07443cd875921ee36046a49097194a0fbc9928d511b1648f488e54c1994a53043c652db8e8e16842cf92d9247b17c491e4ccb8f2a1e1c2518ccaaacf559cacc50f788ca43dc6e892da9fe31e648d687932c13429cb044d498f1e07446a4853d253e3fc495a92cd029e354c93e8d2b011642ea8d6c78b11e2414c48387870f12470caeb8db72086487c63f879115361e6c4ff878f16fe1e648d68f5b0ce641143cb8b69214238dc8758a8720c62e94639837f05fe25e43c6898b25aa35547b995f922a253e44e9902d1b6257449a795f5151e4c2c94987951632514c99b95e11d623edc5728375069a0cdc90b95a0a08b46b43c387890f321e6c90f8673208a1e3463f943908e2147c2e88e450f22110c3a9879528a612649ac862126d6425c87e8f9325b237f41f486b11ba23544a88924ea08b27fc47889070f0e1e248e195d720a646b4aa993ef18fe2a6c74289d30f321e6c90f86730f1e25e482289db2666512cab095d12bea2e947ad87910df62dfc0e7811918e604bc1c992a71c062d9c9348f392bba1e5458c8e5528a62a1c3108623151e44aca1489bf25263284af08feb15ca4f949da512b8f361d4c2e8851f08e244aa8a4d1492b6546b63c788f120a6241c3c387892386575c6db904318fe2a6c4ff8b7f0f321e4c56d91ad0f2e2da471b89791aaa41147aa93ef20ae574472e8ba518e61e344c58f7329f2274cadb8db12b6a2b8c58c95fea35b2b6c3c9878f11e2241c3c387892386575c90f8c7f0f221bec54d879b13fe2dfc3cc9053174a46b43c6898b28724b547b984432bf255044e9956122a255fcae895f52b6e38fc8558b671e3a1e5458c8e5509322a1c4bc94031b622b8cab591b72a1a4ed4ad495a727e2330499894132a020b241f48c7903a64402855c7870f12470c48388f1235a4b54aeb921f18fe1e443c6898b2bf245444ff90532ac25744aa08f732afe57d43c98adb2b6e38fc54d89d3088650e45d286fb0f362dfc3cc8795163239543b9877709322a1c5478aa507d242e48558d5d2a0225e4a0193351b622b8c9da956b220542ae3c387890932110c56d879327023384278916528264e84aff51ad974a2b6c3c9878f11e2414c48387870f12470caeb8db72086487c63f87910df62a6c3cd89ff16fe1e640e7811918e604bc1c991b9254e380c5b38f3912f235548228b191caa3d5454393ef20c64aac9a78e5d235a053c85551ada35a55ec54795dd285241d263fc79918fe53cc3cb4edb8f2611c46bb8edb1bc13d663c781d10f160e446a48f5898ff1e6c3c7879904561e2c63f92271ee6487c7e281d113fe23c482989791b5a554c9f7956129e62d9c1c88ba516fe1e1c7ac812f1316411cabf92ad0f2a2c648ce8f5b0ea61ba478589bf27fe2a448fe8f09275656243cc878f1e2e31faac4cad9283e56246d395e115c6562c9fd8a8725ca523484a940ca75730ac9d54f0b8f2a1e1c8ce86e90f361d4c3bb87730f3231fc3c781d1072208ac7ac8c57244e487c7e2878b08e2147c2e88f0b1bf61e3c3cc8f1718fd37ee95b8efb283e45e49b8915d18d617c435a8dfb0e624b6479a85af228d46763c7879918fe3c5c3c94c7f93fe23c4829879b0f3225e46d6955327de55843c387892386241c6aa8c7f233a53e4956878b1ee61e5486d86e9243e3d6c24c86f50d0a2c64a798b67174a2dfc65489bf27fe2a4492d91fd1e124a4ca848b190f3253cc5b3921f21b627fc47890530f3625e46d6955327de1e1c3c491c3120e355463f919d29f21e2c7b98ca9137e4ffc54891fd2ac24ab4784925b25263a143ca84990dd23b1c37a8ba513a63d745bf93b90f36) (q (ReplayFast.packedGroup 6 0x547495d50f3a012262c3c6878b12f23dcca189200a38743749884ed5a95a241a6f2d28d29e349dc8285485a4ee5212abacfe52aea3682af9cf2524ee4f2c7a29050a8f70c1c94752ffa3be4b12828d36d2452414283cd58f1cba49dc839907b1aae413c7aa907926d94f563c987530f16119ca1b93d51a1a1c4c97f5373986a569c9b9947aa0a33d5482895f2a90b4a34a4294be9e932b647458af71b424a348369221297f500483b907b1aae413c9d0cf5528f2549489e538f95364d3c8a595b7271e49dc839907b1aae413c7aa936d27424a32910cad91d162bdc91050879732549484354d7a6da3d52a0ed41d1fe54be6a6195ab25f14e8688c8da316062c148a18af70da24e82a53d1cf29094e5eac6957c9ab335645cc5373986a56949b9522195b248829e7ca9d15de2a1c74289d326664f3c5778e5b29864e5ca535079a51a44646d1939720f15166a2c8792a8c351848a5543d95361e449e88f289d1b3a343c653d3aada565a833d067262e4e3a910d22119824f4a745ca9b1d15488656c87931cb648849e9ca9b27a61e4263fc79918fe3c54a1e526597324122a35c78b0f2e0dd488d946b24c93a3e7588e8ea87b1e64a1e879718fe0f84a6b8e14a87b50f43c48787297e1e3c24b94d70f261e6463f831107c23d241c8822b1afa47341c2878d29e2176c6f290011daa3b948e192b721e640fc7a19474a38723c43c3943d0f12470c48395d720a652fc4fe95611b6e47749f7879918fe3d244bc8da50f261e3c18891cd0f1a1e2c7b9957f255a37746be838529e23a7c56c8f5d1316274c6d891fd285a571c8468b6729ae2dfc57791190f2a2c64946906f215a4db48d890771eaa47ccaed4f49a9ae1e6463f83111e921e1c3c987950dd252fc3c794d70f3231fc188943d0f121e2c2e58f191bca4b5c644943b053638747558e7728713d263c683932ab952fea6b879918fe0f84a5f87870f261e54374943d0f1231fc3cc831129ae379476a8e1d1e920e44a9b95d31b953d263c3943d0f121e4c63f87990622535c6f28ed51e921e543748e1d21f20f848008ee50f2250e42388de90f1212643cc8c890536364c8ef9519224e43c49414de9a87a1e243c38c7f0f261e6418894d71bca3b541f090011dca1e543748e1d21f250e42388d0d0f16174424c8de924163b1c72687910df22b6447890532386241caeb8db723ba25e46d28f491ee6564c4e9898b1b3a56dc8219057255a2c645bf8aef19120a6caa18e5d23be53ac5b394cf23560e241c78c6d29e20e0c88c90f118ee4fd2a5fce150f2d535ea6b878b0f0e50f43c4879509321e4c3748ec718fe554470e8ad9297e3a1448388f12386274c4bc8cdf137e3284a0790532bae36dc8ee8dbb2bf62c648219057255a54a43a9879906222dfc7a490e71ee6262ca1c8f5d072245ac9a0911b16ce47d47ad8e8f256e40d4a6e95c70e8a1dcca76915d279627fc93b94b109d610e48e8842d1fba359c7f29037153a173c313926f251a4204543907326da396c9d68f55227a421ca5b51f58f3231fc18883910f0e50f43c495510f2a1ba470e878b06ea0dec1c1911b2a6e574c9a0916b21ce3d2424c8ec707c251dc80e821128de37246a891f50ea61e2caa894530c821d2493f92f6a3eb47d49f38d5d25c2479c0ba87491d82021c98f9060a9af535c3c754b7a09a41246ab5035a97e3a14a1e890711e225e43c58f73137e274c3c38789238640d466f8ca1281e1e4ca9487532aa255b48198a87296e27faa5fc795297e1e2ca1e87890f0e1e4c63f95510eb211c43ca86e91a1a12642e88de92416146c70e879906223d248738efb0f26439c63f879906223d24a1e87890f0e55443ac84710f2a1ba468684990f1617446f4920b21d2387488992d91fd21e441c8916b223635da77dc79706fe53346bb8f8b29e61e442218cff0e96451a6afcd5f28a551be1cd81d328dd4b0e8458dc8a0f355b4acb8af69a871e4484093fd1a86262c6d854b18f16110c31d863f29624574a7684eb20f13ca6ac8946127294f8e9f194611d593c8e9e594612b2d3c967339066a657420499551f598fe1e64188878b22d60e443a9943d0f0e0f7c108901d1b9247dc72791db0e924bdea76918525ed439e3c3943d0f1231fcaa887950dd238743cc83110726439aa76c78b22ba53b46914c6da51a352c8398f6918da355a6cfd58d1b3d31b69b68f552721405614c9014aa870c4496b8e951912550c636539f9b4e4e7c89e51b5a36a1e5a819d03323ea2a447924d599ab22dcc7915479973e51e2828cb9d20a147ce5ce91f29eab2e74a3c506996e62e1a844cb71211147f654891fc9ed32e947b4507b974a41ea826cba520994c1e9839068a71f4e3c8344e5d9cba41a2833d38f20cd4f5e9eb8f54a72b4e547944eada72a2b929f1d3e315c93e567ca87869fab3f5475651d5a3aa4b0a969d2d30f31514ea298794a17f32d485f509f9846427a796d0572ba13b269f78fe72ba150f663f8799287a3b229b3c1d9194d49be3c987950ea62e5493795450e1a1ddc9b350e9a1d21e1a8aacb7f16e62e1c5cf91551e593ace68e8eb31c0947de3cc92ef23ed53763c585cb23a2537477d550b810a542c35e8fc8a2271e4c3b1867922253b2663f879907c23b243c781d1221a0224ab190e1245e0c4499794390f1e02240e8959902b2) (ReplayFast.packedGroup 6 0x34bcab189d30f2a1e4437c878d08863dcc33d875915b227fcaad8b191316514c4798f372bf24fbcae8951d1966167c4bc8ddd26665674adb8e8b2b8e3f949468d4b231652fc86f8ca51cb62a1c57b959f28a22bbaa8ed5db2ab627fc8e1898b0f2a1e4c33d8e610f22514c4798f372bf24fbcae8945927662dfc3cc8cc119763a7c66191d908de34bcab189d30df21e347b9875915b22c6481f8a872a3a25e46ee93332b465674ae38e8b1e923f94577928d1a960fa46ef94fd231652fca058d8325163d34acf528b8f320bfc3c6879108864a2c7f78d5123ae312aa8ec79905fe4a3c117951cab5b3dac7ef53b3aac6470c730878d0f22110ca2c90c306fe1e5437c8a9b1ee6576c3c9867b0eb22b644ff955b1632262c3cc8b7f05fe25e46d78d6d2bf24fbcae893b31e9a478c758945311e6411cabf95b72b5a32cc2cf851522ce331465f95a71cca3a7c94695c720da462ca5f8d8b0e0e17d46528e5b1aa2158c3b983ef1ffa3ec48eb834d069e0c9471793392252344432f8a871cf2452c84993cb1ad22bdc2e68e2115dd459e8e1878d22ba400c6a8852322ce348aad6cad913fe470c4c58e610f1a1e4422187950df25164aed879905fe3b844bc8daf1ada57e49f78f730f2619ec1bf87592ac64ecc8f18eb128a623cc823957f2b6e08bc09a8ebb21c637647a6955b2ba22dfca49915d2006354454d91c3131625e46d78d6d2bf24fbc3c68f7311e6411cabf944b15b256dcaed955b2ba21e6417f8b7f13a61e4c3ac8b190f2a0fa404395ad25d63ff4a2b879907d20bfc708817302e20d1c1a481d3033648ac7cf5457a7c2241ca2b8db1150e4f448338f4915de0ad480f5493a386576c3ca87930cf61e44a298a9b0f1a1d6456c8b19198a32fcad38e9f2b8e39949468d4b231652fca4985f51cb62a1c8a593cb15ee2bbc6ef919320d63bcc68f90931a8e46040dd8f949ccb1e4c6628cbf1d3e569c56c91191fca2bbc9e58e652b79459e6968799242e459a7cfcd471e6231246319166a7671e4437c878d0886401466c915d1f321b549b793b31a163f62ab1d1c31cc21e343c8844328b21e5437c95db060e558c7c18ee1026e04d41f18dc9226d558e3cc95631a523e7c09b83e1060e372489b55638f263984a2c87991c6e470c3c687910886430c4e987950df23dccaed867b0eb22b644ff955b1632262c9b5945311e63cdcafc93ef2ba22dfcab18cc1197634bc661846f207e3a7c8ec8a871f3e25e46ee959d2666568c74595c71fca4a346a590731dd23d34acf94011eaa41346ab9049173244f45b49157037646ba774ccc31a5e32ec66083e1060e0dfc3c6879108861e4c9458ee91fae3fbc6a8852723ae365490e8ffd2b0a3af41b48f13006a19b436291d4aac739848e1878d0f22110ca2c879526d64c847a683071e720dfc8f1822f0462477c09a806726bd312e90e8ffd1d7a0da46254ee19e724a3c7a68eb119b1567e56c8e8b15361e4472d9081276a56948e7811322cd3e7e183928f045e5472a2cd4591a4e47843cc82ff1f3d51668e1878d23c243f4695951d0f31495e2fa8d1324ae486a92fd36b0cf6433c8d086450e0a497a77acf391aa244c48ef51578df2110c8ab944d1dea51648bd51959536452c56c95b70f221e4c577938f240239745c98b95251a352c8ca94bf24334864a535493a6d6110c28f87930cf61d64399918d21be42f4a4990972b3d373654d934f15b21e4cadb914b2bc93cf63c987591b4e4fa423786bb29fa00d4138940b1e7955be28f87930eb242ccab755739fca571c6f24e2d9c5a41a483b9479209a355c84390489cc352b43c455db8f36576c1e08e60a46b00fc91a4f718f1625e47b84dd19ba255caaedc78b2bb608ac3cc879b0622379c1c88c89053653aaaedc79b0f320f8418890010f261e54aa48de70f22576c28f8dcd0b8e470c3c6853f0ec63b84644951b0536477c79c8f4d07120e3cab187892a323aac25985db08861be4817838527463be4a9f85f51f3206746c255639dc20744ab18e531eee354463d902f29913aae3c8878d0f124de4a8c902f1d623be40d191aaabb74d243cb55ef85ce0e1caf750cf8f1a15fc86751f99f22457271ed23918ce05c2879c9d321e655f280bc29b202d4fb6a2686dd27d9399673287929f57037c7d5532b993a4caa6d1caef15b21e4c88c8da31c7a47e26e6c79b1b9a0c443cc4fab806a09c47d5559d93fe3fac85692d12b3947ce12c8fae9dab3b546d855c38f2619c4ae14ddd93a63772856c789121245fc816508da8f22dfc89e4ddd9daa43ca7a2c03723a956a66df8e469b9b470c3cd8dcd05360a648ef878d21e206ec9625015845e4052a2ec43128b95796af295a9260d480656c958f2296576656c87932232368caec8e9ea72f50c49cb5493a9261e2a66fcf3713161e346a68cde9acb46343c481bb235d32466488d64a3171e5c5b48e3729e1337e66f918b240151363c486f9289955864ff95609e4b55b49e98f251e8950cea198d1e9e971e641c88f4a9e0f0e447834e7b84223eba969c79925a639ea6d2c47b21f9524e21894929ccb1b947324db7872208446cc5561a1e64ccaaf2d06715de4c1ca7895a52bc93d167a294f0abaf2a6c8a5503f8eb211bc7c19456a79b402487d530795de564498394f1251a509c6d18ad927995676a56959caa3b))) (q (q (ReplayFast.packedGroup 6 0x57bca468d8b0e0e4a5c8848a871aa2158c92b83ef0ee633249688d23269e50b46a6957f232a452c7ad876720ce4f2c6b992771fca3de494686ab2a1e41447178d751e0656e2af7d1c30f1a1e44730879513162c64aed89ff28b21e4c33d945311e63cdcaad95f927de57447d48b7f1dce110c6ae93211e9a0744483879916ce1e5c3ac8ad92bde068487995b7292645748019241205238646f78a87253a464c9d952419aa22a6c8e1898b2bb61e543c9867b0f22514c4798f372bf24fbc0e8890721e6512c56c95b703422dfc3cc955b2ba21e3458c83e922623ff492091df27c2021c8ac82b5203d45663c98a9b13a625e40e889071ee636c49e891592bc957be730879523861e344c58b192bb627fca2c87930cf61e44a2988f31e6e556cafc93ef2ba23ea45bf8ee7088635749908f4d0f323ce4189831525754ece358917b224d3b9eafc93ef0f2e2d9c3c88f730f26150429e90fd2ade464c5438979208e55fc94ecdcd199f45148ca4fa99cc21e443c98fa90f32333c3c995db1cc21e543c886f923861e3422187591aba07449f64fa9abb651643cb87931cc21e543c886f90e92470c3c687590a3e495c221879906223ea494e91c32bb61e543c987910f320c443c687590df21e5c28f874924ae45746b18f4d1e72110c6ae90031aa23b9a94ed29d2471333e91c813507c20c4423787950df2576c33d91c30f1a06ec95091af1f1208bc14c92a522c2056484f81751d9a022ca24529da3861e34aed87590f22110c3ca86f90f2e1d2470c851f24ae45743cc831107c24a7409a81371e9a0c443cb851f2bb64dec7c5946b255e37b46c1909f1d754dee1178dd900ce4d7a94ec7970f223f5c7f794f523ae3504a088ffd1d824a741b2836926f6486a773c135026e1e641f08311226251540b0935e9f531e643cb95db23861e348f0853d21fa3ce491c959523263d348b18d5d03a2389c67c8d231f523b9c667545993a61e54730879123861e347b995db0f2619ec56c89ff2ab62c644c5945927663574af78d270b4235c47c190ed09b213545778907123e4024afc93ef2ba2337c30d8a871e9248e48ef90150f313d263cc8b7f1c6e25e487995b71b9a39745b48f491b6223cc37493d499bf27fc4c590092bf22bbc3ca84ad1a4e274c3c886f90f1a3dcc3c9867b15b22c64a298fbd11e61b9466f8d4d150e568cabf8e5d1dc225e46d88b7f1e9157be8e1878d1cc24ecc6ae89d30f2a1e4437c8f732bb61e4c33d875915b227fcaad8b19131657bc6608cbb198611bc74f91d925f6186c310862326d62a1c96c8d290a2a1e645bf89791b5e35b4afc8ddd27de4cccad195d12b8e3314a569105254a338c8a388f32b3a3d2457786d51bc14beeaf78cc3197647643c98cc11d3e4ecca2c89d30f2a39843c886f923861e342218a9b1ee6576c33d8ad913fe556c58c898b28a623cc79b95f927de574497d903f1966167c3cc8b7f12f23774ace93331d164f44adb944b1fca419c946918b20da52fc6c58ca51cb615ac57b8fef0d5a2bba81fd2fb2bb6556c4ff91c313161e543c9867b1cc21e44a2988f31e6e57e49f795d12bde330c65d91d919823a7c2378d2f0f1a4ecc6ae945906fe274c7b9875915b22c6481f8a87247225e46ee959d2666568c74595c71fca4a34836879916fe3d248c594bf15de464cacf86bb1a3e0da47a291809dc30c1c91c91df263a3b8297dd3b31aba48e409b813525f5331680a92a19d764a8297dc30707c6372489b55efa7663574a2c837f0f2a39843c886f923861e342218a9b2bb61e4c3ac8ad913fe556c58c879916fe0bfc91c813512f257bc6d78eb10c364dac6b691e3150e57e46ee95a327de574497d8135026e1e6480a935f00ce477a97dd2fb198a32fc7cc8e9f2b8e55f43c985f526dd55f68c5928d2afa399297dc79123861e348f187950df2457497d8e8d07de33c494b55efa76635748e19239026a0dfc3c8878d2bde478c1178ebb254157be54d89ff2386262caed87950f2619ec730879128a623cc79b95f927de1e347b993b31aba516491c8979208e55fca258ad92b6e57bcaad95d116fe17644e986f908862c647eb8fef1a0a457474694f51fee148c67892511a463c0c94b8a870cce1dcc8a58e851c42419cace90c89fef51643ca8e610f221be48e1878d0886576c3c9867b1fee39848e1878d0f22110c3ca86f91fde475c9d98d5d0f320bfc91c836907d23ff27fbcff71a5645ec68f90bd23524b248c04ff7a76635743cc92391ac2477a97dc5150f22470c3c691e30f32110c8ae8e8d29ea148ca088d231a5a3af46a091d725f63f647a38cd303ea3fdc75d8deca1932bbc7a452c9806e4b226b0c0871ac157beaed87950f2619ec730879128a6470ca2c93b31aba0dfc37c878d088648e409a95ef23c608bc75d92a0abdf48e409a879907c257bc17f8fd71fde475c68290c922ba53d46a0941102e23ff41a48ebd071e00d49258ee123be3aec62990e324563f02770c29903ea33aa9d9d45906fe1e5473087910df2470c3c684432bb61e4c33d87592766349c7c184690f320bfc77081351bb2478c802915d1f3245d46818ef2a76751641bf8e6123861e343c884432bb61e543c9867b0eb24ecc661846f2ac63ac48f190050ee61ddc36a95acaac7470caed8e6127662dfc3cc8793198232ec74f8cc323b2) (ReplayFast.packedGroup 6 0x1e348f089ff1ee6576c3ca87930cf63984a2988f31e6e262ca0e945912f2411c9eb93ef29e638147d4955b163235f481492991c32349c54392ab1a26167c6c59109252e35446b0878d1ee63cdc4c5941d208e4f5c9f787931c322a1cabf8cab15b2563c1f78d5116ce1e641c884430eb235740e893ed218635c431e85631ae617d490d872d04223ed26b9c9070eee1dcc4e98b7f1ee64b446918db12ada35cc3b395452bc9344ea2c822b0f320e44ae98d7d06263aec85981372532349caed8e0529e61e4c8148e1923861e348f087951cc21be433d87591a261ce439b9595220a1e348f087930cf61d646ae81d127da066c92f8cf90bea43143938d151cf23e6c8bd8de326d23cc2689d1c30f1a576c3ca87931cc2516411587991c0a53cc81490b306260e44ae98ebb23c2147c37c84430eb2344c68491049ae70fbc37c84431ae63de49c0808b0db205cc6ba87a71fb61a9ca5c8d911b0d35c628f86f908861e4c3ac8d131a114da627f938099f31e348ae8d2319f235eaacad21b2b2a360c8bd8d1f23524da48c04d09a7da45746b14d138bea344c90d8d090ca542cea2c822b0722574c79c83131d7606ec9624e05a8b21e5ca7987989f533984a2c822b1f521e641c883111cfa443ca9b95d322d6446c7024ded8f2e147c3cc916b1a1e0e44115911b2ba6576c8e1878d22ba51aca7a8ded29663aea702c7990f2e147c3ca86f923861e3422195db0f261d64a3b901d1aa23e446c58d4d1c0a19049b594f51f064572702c7970a3e08acaed87950cf61d2477b92af1e56360c8bd8e052352445c8e293129f5353cc3cc5459a3861e347b98e612bb61e4c3ac89ff2ab62c643ca898b28b21e5c5b38fa90b4211a487690b3150e35c45bf89791b5e35b4afc8ddd27de574494e957f2666411c4f3900f11e535c63ca8fa91cc21e4caed81bb1ae2022c69383e31c7a576c8e187931f521684a2c8797037646bc730879521da495c75884ad1f0632e46938cb70a3e1e4437c878d088635743cc83110e92536c8ae91311d2e53347138ef719f238046914e3d9f1205d471e80a71b923ae40ac83b29c03362470051318f320c446ae83e31ac6400c7a68d51226253aa92bd4590f2e1e547d490b3150e39843c995db0b4243b45b3879123861e347b9867b13fe556c58c898b28a623cc79b95f927de574492b8979208e55fc5bf929ca4af39843ca87932bb63ea42d0875928b21e5c23481bb1ae2022c2568f831a4e147c3c886f923861e342218749235e0f8c92b915d1dea357477c8f891f0e38f405391e123be4dec6e48eb91d1a4c746758f8b2b0d3bd63cc83111dea1e5c28f91e11e723d348b18e2719ae33dc67c94d50b593bd69c390031e9a3bd2a6ac54f29a93ea6a2c87970a3e2d9c54d879123861e3473095db0f2a1e4c33d875915b227fcaad8b191f52186c310862326d62a1c87e92d9212e4474a198d5116fe25e46d78d6d2bf237749f795a32ba24d3c8ca91c30f1a576c3ca87911f524dac3cc862121fa51643cb851f0c464b6488e8d511a52398437c84430f2619ec3ac8dc30622374c0dd91af224a3574a888f891d760a640ac91609ba71e54aed87931cc2470c3c68791088651647d48eb10f2e188c84b936b0f320c44a6d862121fa147c96c911d1b86354469494330eb245746918d2d1ba61e641888eb11aba071c0e994e91ac6376c0cd81a11e9a3e8c6b38fa11f620d6c1aa8037262648ac9074dd3a47204dca0887991ba6372468e92cb041e34849ae8d40a32b4a5c3b987770dbe1b541f791950f221e346ae81d1224e4e04483916521e61ac46e65195a32a3a149995195a32a452c7ad906724ee414435d8dc4a0a32dfc56c8cc927963f9494690512822369a6e2c46f1fbd4496a2686d72249536e3cb851f0eb217d468994db24363e2c6848dc4a9d33ac43c694e91c62343c8ae92c69f5351645b3879713a62a6c3c891c30f1a3dcc73095db0f2a1e4c33d875915b227fcaad8b191316514c4798f372bf24fbcae88fa91dce330465d8cc321be3a7c8ec8a8716fe25e46ee93332b465674ae38e8b24ee3f9494694bf20a2396caf693bea7db1be422187930eb235740e893ec9dcf3ea4aed955b13fe470c4c587950f2619ec730879128a623cc79b95f927de5744a2c87970a3e2d9c4e986f915361e347b9875915b22c643cc8b7f1dce3c0c8e1878d13161e5458c95db13fe51643c9867b1cc21e44a2988f31e6e556cafc93ef2ba23ea45bf8ee70f322d9c3cb86f908862b646ae81d1120e57bc2cf93210336068487995b707d2524c8ae90031aa23534543929d232645ec96c91a9218e46047ca815702e54c86aed8e610f2a470c3c6898b163227fca2c87930cf61e44a2988f31e6e556cafc93ef2ba23ea45bf8ee7088635749908f4d0f323ce4189831525753c0e4bc8ddd208e55fc78195b72896167ca46870722122a1c92b8cc9232a452c9e58f5b20ce3f9493b928d297e414472d8da721024ebca874f03a7de2d9c3cb8a9b0f222b643c98d4d150e4d3cad1914b253a419c7ad9193234246c4a78928d1fca4f2ca809330aa1f56749da4d4d8f2e4634ab755efa3861e343c88e610f2a262c58c95db13fe51643c9867b28a623cc79b955b2bf24fbcae88fa916fe3b9c2218d5d26421ce40e8890721861e5c28f8b670df22a6c7b9875915b2)) (q (ReplayFast.packedGroup 6 0x1e2437c84430f96029c95280a50f324a6485383e91b4a3aec7c3811723da3574863815302e543463cc94591b4a06ec9624da59c66429c8ef4e1f9d621e343cc87910df2110c1188dd9253234a479c8f4d1c3e45ec9c38da5224d5726ae490d09cc33d349424e698dca39a2a2cd4590f15557e05280a72abd5166a2c822b1eba3984aed87950f2619ec56c89ff2ab62c648e1878d1f522a7482f91150f322dfca798b6712f236bc6b68d6525a22a1c8f08cc1197634bc66191d91d3e57e46ee93ef1b624ccc79e958322962bbc6d195c7290947868e1878d0f2a576c730911528b21e64a7992d1150e35945b38b7f1eba556c7d48a9d20be27fc58c91e1197e46c46ee8db0a3c3470c3c687952bb6398488a94590f3253cc9688a871aca08ac1c895d316ce2dfc7ae955b1f522a7482f89ff163247848b59351062604dc75d8d1d1bba36c45c98b951b4e0cd4199870b00f20194a08817322f2066c6318d9aa3c3470c3c6915d0f2a576c730911528b21e64a7992d1150e35943c9822b23c2262c4bc8daf1ada3fcc5b38b7f0a3e3d74aad8fa9153a417c7b98ad913fe2c646b388f3208e4f5c9f7934f285a274c6ee957f1b62452c8a28da720ce4f2c9d792bf2b3a4ff2968c793231a55ba6b2d5db0f26516411591150f3253cc8f091c312f236bc6b683912ba62d9c5bf851f1eba556c7d48a9d20be1e543ac8ad913fe2c64188910f22d60dec6b28a8725a23e746608cbb29f6476474f89d32bf237749f793332b06452cae393cb24ee3f94946936d20ee3b545bf94590f3253cc5b38b190f26576c3ca867b1cc24454188916b25a23e746608cbb1d3e3d74aad8fa9153a417c56c89ff238608ac4bc8daf1ada262c3c683912bf24fbc8ec8ddd2666560cae392771aca2a1c8a593cb1fca4a349b6907713a63e0ca7d8d2f1ee61c1c8da81bb11e646bc483959d1a864ff472d8e2d227a4214a3c907f209a2bbc6ab8f3d24c93b5677b92af1b063b5472d913d28f241346ab904917322e4c9df835b238a51bc787922b1d76438a76ac78d1ee62b6457b908115de4ff4ae18ed4a5a3147c3ac8f9120393e76a2c8f5d15b23ea454e91150f3253cc6b28a8713fe470c11589791b5e35b4aed87931cc24784188916b2bf24fbc9a7942d2a6e443c1c895d316ce2dfc28f955b20be1e3458c915d1f3a4b443a495daa5a33bdc9578d8325a21e641888b7f228a1cbca628faf040e4f82968d2d1298a369c0368f0f26bd35963c995db0f2a470c3c68d652adf5234ab751e18722574c8f0911b062606eca8b4db1a38625e46d78d6d2bf24fbc9a79307229656ac999530795b250b498387929dab23cc76a54c5953a2a1c4ff91c312f236bc6b695f927de4d3c4e98793254653148d79073120e49dc879914b20cd531654391c30f1a3dcc56c879313fe262c95185d1235e23cc48394c51b624f4c9fe90811b424a349b68f55209a355c96090489dab25e44ff898b1da94afe56c879321023684946906d257e52fa88ad4590f2e53cc3cc5307a0ce4f2c98394f11eb644527d4d4591cc2576c3ca87930cf61d648e1878d08861be47d48e050a3e344c32086210c464b646a68e19070a37bc70c83850f2651647028d131a9a576c3ca86230c82147c73091c30f1a110c3ac9029212e1e647c1839121664ae41f491891e9647e4a7a4def9bde343c36f86d507de1e6485991e106ce34246f6846f19ca3f7ca5694489c331e4ca2c8fa91c0a344c6a695db0f2a190473091c30f1a110c115867b0eb238643b987770daa1e641c890b31afa574c8f081370626456c94c8d2726d64a843c985f51e1a3462950cd09254138668148d7d0f313536a7987989a27381428f8fa90f2a3984a2c95db0f2619ec8e1878d0f3253cc85991e11a260e141b38d4d1c323bdc9578f2b1b06340465d8f83271a0fa4108859f25d13406a2c8e611f52381411587990722574c8598d13070a0d9c8e1878d23c23534aed94f30f26386428f8ef70eb2343c79592af1b06340454387950cf6514c47986f922ba51ac2e685d3223a470c3c687370e721e4c3ca8de31a3637c288ecfbd096212b496c911d194a35441f791889a03470c3c691e10a3e1e5437c84432bb61e4c33d87591a1234046698cbb1f064e346c592971aa20fbca5992a099a7457469194f51f42334c213865325b2475c8c38deea71b1be4115917b1a3e46a48c091c5006e4e348f991fa9a9b0e14a2c879929e62dfcaed87950f2619ec730945311e6147c37c875923861e3438387051a9a45ec5438fbd0ee61ddc3a387431cf63cdc6f8915d0ace52b48ab4f378f2a1e4caed867b1cc21be48bd8fbd0dc61ddc3b989ff23861e347b9945311e63cdc4c5941d12f2411c9eb93ef2ab65164a798d4d150e4aac5b3851f08862b6458c915b2b7246846608cbb23b23a7c4e9957f2b3a563c9e99572a3431e34221915b0dc619ec37c917b23520e148ae8e8d1f4200dc8d083850eb2340467f93031b061a448fd8d391e75468669191a119a643b46c486529be31e543c986e323861e3439b8e852bb61d64a2c851f0f3253cc1c28e7b13fe3dcc79b898b283a25e482393d727de556c9558b6716fe2b6458c8f9d0b9a37c4adc89d32afe0fa47a8958f1e96571c39594f126064a343488fe51e764f4c2d9959c9cf71e647c88e7a9a271e6485981372386) (ReplayFast.packedGroup 6 0x1e3c86e8d6b0f1a56fc86b85990b3a1e5c3c487991a5e3a5286bd5db0f1e43743c68d6b0f121e3c2ed84b321ae1e2aadfd5bf06221e62adfd5db0f1e35ac3c4879122ae56fc3bd90cc9ad7576c3c790dd0f1a35ac29f878aa78b0e3c9e253438f164d0c8478d171f4d35aeaed878f0f321dec72595db22ae35ac7218fff0f321b943cb92d71e5e43ba9cfd57515ee4a349b690771ed2355c9c88f55273e51e27ffd5db0f1e3ffc9a64e43abb61e3c1f18793051e1dec7214f2f8b5216ac7975583ab064dd4a164f7193163dc43c64d6b9aba1e646b580891d863c549068d7f1b913c5678a95590f2e3b5c3cc83e11c293b5e8ab87931aba576c3c790dd0f1a1e646b580891dae0c442ed955125fa3e349088c391876027c1b6836f1eda0df4a4e94caaab355645b38f1528861e641f08e14aab3576c3c790dd22ae2dfc6b58aef1dae3c54a219558a4233574aed878f21ba1e340448ec307c2176c6e491eb013a4842aacc78f0eea2b643c9898b0f1a55644fe85db12124024afc93ef1e5a2a6c30d85dd0bae20843c5915f22da46cc87991a70e6610c4adb93d11d16526474f8e5d2bb22bdc2b3856520de363caa254438f26455c6ae95db0f1e43743c687991ad602247618ed70bb6554475a8d4725fa3e34a218c3b217e30e4a3d50bf8f261e2c85f956ea8870224a214f159e2a1e62aa2d36d20ee3da46ab93911eaa55147498e249ad735aca3493090f2d51a63cc8d6b07220c443cc83e12bb61e3c86e878d0bb635748ab932305e202246bf94690422422c6e48039228237d43c986710ec64dda6b5d5db0f1e1e648ab879128423c543c95157abb6455c3ca878f0ef61e6a8abc7952bb61e3c3bd91572bb61e3c3ca877b2692576c3c7878b0b8e43743c68d6b0f2a57ac78c8599263634bc044931b05e235ac14787930ec61e2c28f87f92bb61e3c2e390dd0f1a14fc1158799203a51dc188910f22d6044c6bb910b293254fc7c885831bbe348c7d58c931e21455e9a487969a5f0a3c3c987630f16147c2ed879524b214fc1158799203a51dc188916b1cfa08447c88117022652648ae8dc91a5e455c61c95a8abd735ac98d87892bd60bc414c822b0f324074a3b910f022e0e0c6e4922d1ece397a6efcddf0f320f841888d6b0cee576c3c790dd0f1a1e543bc91ff242a360c2fa8d231a5e11bc6df940b23f54c6e98d8794a61b1e343c5853f12f2262ca189047121223cc98694df256632b26d1cf3906e208c475c546596324a3298dd5db0f1e1e6498d87970ef6392a98dc79907c20c4454d8a872bb627f43c790dd131625e46d7878d0f163dcc98d95f927de4d3ca3292ab0a7e368c56c89d3197a35ac3c895c315de546c58c877b10361dd43bc911311e6411cac0914b2b6e4804833928d1a9645542ed84432a4a2c0c77582a9285646fa8aacb7f150e576c3c790dd13161e348d3915524422c0c582914328021b4483b8da7271d50aea1590fea227147c3b1878f0b8e11c4889935927164d2c6e855c38f320f841888b7f150e576c3c7946513fa43744c589791b5e1e343c58f73263657e49f792ab0b8e14fc6d18ad913a632f46b5925915361e443798f5b0ef6206c3ba87791632570c47990ad208e176c2218f19213256042cc914b2b6e40049b595c71d3a1b8c15582b5243a0c8c5b3927726f21e44aed878f21ba1e342218fe50f1a176c29f954522ca56e471c8d7525c646fa7f2d0731ed2355c9c88f5526da4a347f293cb15622acc96e8dd51de14de648393792b623d347f28ffd25de4a346a8932b237e40b42bd9416a15b23cc54395db0f1e51944fe90dd131625e46d7878d0f163dcc98d95f927de4aac56c89d315362424879914b2b6e571c8d390ad2b2e3f949468d4b26564d245b35525950e2a6c8a58b7f15b21e4488c928d1a9654945bf879926da392c5b35525a0ee3da46ab93911eaa2e4ca9294a6a6572dfc3cc8a9b0f222a1c9b690771ed2355c9c88f55265651e2ae1c7630f1e1e2c29f84712b86444c9ac93710e6231749c55155abb61e3c86e878d0f163dcc4bc898b13fa23cc8d390ad22a9529e5bf879922324a349b690771ed2355c9c88f5528f22e548a2913d06be529a8ffc78b0a3e1d8c2e3853f070a0dfc8ff8d77221652646ef906b1fc611bc668515596fe1e6456c8a9b0f222a1c910940120ee3da48aa8d57210a4e4483f8c9d1ea9368e1478d6a997b35ac1478792a09341cc9b6938f9ed24e3a826d04d2092355a6b5cd6b0f294e3e7aa93911aad35ae3cc8d6b1bcd48665438a9b22962bbc3c88b7f0f322b648ee93ef1d9256dc72e920124ee4a349b690771ed2355c9c88f5528f22e4c5ca9145227a0d7c90c4d6babb61dec3c75201a2962bbc90052118f1202246ae92111ad5333e577879115b22a1c667938e9aff576c3c790dd0f1a00fc04f8d7ea73706e49cd4f2b8f2e1c1479555b1920e1e244e993cb2b62565a868c37b07120dd2aedd5db0f2a1dec8685201a40232f46d150d1a1a21e641c8822b28b2472c6d29350a3971e2c8e585d123861e34aed90d10f320e4411595d3218e0c4c75d902929e61e5c28f945905c24abc7118d8325020d9c0dd92c4a39743443cc90c7072208acae983131d76516471991cb1a39431e8688799072251646d28f38a3db1e248b294ef23614346a2c91c30f1a434405087950f22)))) (q (q (q (ReplayFast.packedGroup 6 0x110c3ca86f92bb60f8485c91210f261d4caa885db13fe178c6ae89791ee626fc77688f30dd212fc25d84bd0ee63f7c6868f6b23a53bb63c98ad91d160f8474289d315362c6478f90811dda56949d6903d29862dfc71655618f1a389c8018f8b24e34a6c8ae50e383763e2487181d324564cfc9384dab920e555c63f95db137e41c48219549201247744e990fb1d0a36ec796879907c21e243c6898b062206ec9e68a9b16321e5495284b3093212c42568dab1ce6438cab089ff11e6074c3c589791ee204d409b91df28963dcca9e8dc11a560a649e8943d0f262b6468f956524f236d48338e8b16ce52341dc92772aea2dfc5438dd924e64a3486893b5202242049d6903d298638b2aa4cf530f3147963c486f9193e33849528e72a62335742ed9238a67b06ec99e9310a79b4f347a98798a79b1e2c63f879907c20c44800934d28fa1e343c493cd29c2176c87853cda79a14fc8f28135026e372a8f2c78d0f2a1e44a8c808b0f121be48f284b30f2631fc1dc8ee5062255241f081bb088647c49cd8f3903a63d341c493a321aa4cfc91585f51f3205547f653cd98fe06ec3c693cd026a04dc6e553cda1e239ca7f6d1771fd953866ae85db1bed415e77294dca5bb0f8496e53759e9a0db275fc3e125963a8a9ddcf71281d36ae95284b31f1130a658c879518522b6caed89bf1d0a274c6d5954f00e606ec98a8b67026a1e6c69493bb0f12241caab90712a5a3afc9ba905729c227fc739923926224f349528d5d0f1a4ab4a2691270f322dfc08b878b1ee215047f591fd27263c8423d8d1f246642547924f219e42509aa70c13527761e240dd94e121821e3429f878aa79b27fc98893cd26654dd6aed89bf2776241caab90712a5a1e2474289d303764fbc6dd89ff21f653848609008a72750b49c9937528c1509e57794271cce528c6f24ebf8f1604d43ca879b0376434c75f8cc9026a4eec3ca87890df247949529239262235749c38f4d1e714e1e758822b270d3afe18a87989e4b2a1c7924cc98f2a04d40dd879b21a61e6caa78cc90f2a576c09a93bb0f121be40dd80731d7e3b1401b8d6b23ca4a9491c93111aba074c0e3878d240e110c71884bd06da0dbc64c91831f8e548407c8d2119ea5012664c135299e576c4df93bb120e555c838952d1d0a274c6d589791b6643ec6dd90570f2a1e2437c8b1918522b6c0dd80731d7e4c545b391e5254a27fc91c9311266635743c6898b1ee24ab49038443289a3dcc718912d1fd633348d88e27282e33248fe8d51285a3f4ca9584bf11e640cc5bf95f29ad71e540dd90d2985306ec09a879b0f2a30a43cd9087026a35ac11595050f3130a63c480a121a554161c895049ad71e6c09a95db1ad62a1caaa89ff137e52b4483955720e254b49f792ab0f16553c17087950cf62c643a981bb00e63a144e9931516ce30846128a9b269e30a4a9d8c850be218847fa879916fe486ca2991d721360fa494c811711e635043c6898b1b72377485a89791ee6566ca079313287a4f4462495e5254a48caa9dc7951a5245ec5bf879b026a52b43ca81bb2a761e3491c8d5d224e48cc86987990f3604d4aed8d6b150e2a6c4ff8e85137e274ca568907201243ec999914b24723574614955720e254b49f7934f2aaa4aac3c587950cf62c64aa7807303764c545b38c21184a34a494c92cd1c123dc47f58f291c3e11eca67936b24ce491a614c9ff2bb626fca5689072aae41c4a9693ef0f3604d46b58a8715364d3caaa92ab0f161e5437c8b191d0a274caa7807303764c545b38c291a5240a43828b7f22f625e46d990fb2666452c86b923324723ce43c68f711aba3d347f5944d224e3ca423d909721fa4a12764d1dd1d91553eaa78791026a576c86e8b1913fe1e4c3cd8c21184a26fca5689071ad6555c543907118ca0dfc4bc8b671b664774764879916fe4a649018f412b5645149c04f41abb604d46128c210f324a649018b7f2a9e2a6c3cd87910f264374a5687891ad62a1c4ff89bf120e555c8388c6523ba4fbc9a78ec906fe2d9c1c2878b0f2a2c6469481bb239e3d048a59307259a3824795917b24654e0654d93ef269e274c08b90fb2666452c9839217266948ce3c481bb0eee1dcca9d923922ca48cc3c64f4192f21e544df953b272d3196aed81350f36553c3c8879321ba52b43c48d6b0f1626fc483955720e22a1c3ca86f9163227fc61281bb21a61ddc3b99239254a35746328f4d23ba3b249f7879916fe46ac7a08eb10f1a387c9c384432702207c7b191651aa2540cad58b671bba4ccc6e64c658f2a1e6c6148c2518d2319479c554faa9e1e646128c212532422aaa7c3910f3143763cd877b0f2951fe09a8c21184a51fa783d2991e0d316e0368c5b02cd417e5438f5d2aaa417a9cbcdb30f1a262c7b9939698cb31fc3cc831506d64aea62dcc5b18c94be64df8aef25f135ae3ca81bb21a63a4630d867b0dca491a86bcc7f025e1e643bd8f412575421e3bd87949e533ca4af2545d8e66196ca2e4d9f937e555c838900923ba262c3c6878b12f23dcca188d9ea0d341a4a3c9087209956fe03981c3079a059a824c79716ce45148244ea9a2ae3aa437295bf060e576c3c790d70b32166c74888230b3a35ac3c484b321ba1e34aa795490eea1de41f18ed11b9e3ef43c5915f231a548c9a14ea9ab7e3aa43c955bfabb6) (ReplayFast.packedGroup 6 0x1dcc3ca500b9eee1dec3bb8fb9201638e469a8e171ff1513618883df256a44dc3cb8c7f014a34a411583910f2a393c95295d3014e45a43a4878b1c82360c90d94eb1a560284aa8944d274e3ef437186e72bb606eca63901d2a023a9c39587251d823964a394fd19fa21c9480e52b598fe06ec3ca82990536477c3bd92b521a648e47a993a6a2a71e44115915307be08441c895db03760c4463794c7074e316c8d24e4f8f2a1bd472786f90f2208ac1c8821107be0c44a9b95d31b9247da616c1bb185a4e9c73981371a4a4d7c75c4d2583764e9c6168e73026a04dc9af8d250f2e0ef4a2a535f985a4e9c0dd8e73026a04dc613806726bd4e9e3c687890f1630b46ae81a1014e029475c93a7034208ac73e8798a74f1e4469284430f2e4d847138d51274e557a9b0cf4d1e7130b63bd8794a4733e2491c81351d7530c66188c2d0f2e07d49b04c7198e21e32641cc8319154bfe3c781bb25fd31be3c88799203a51dc8a983df042231ba8a9c7910722454a615cc2b186230cc62f541983760ca419581f528323472858cee5078242c46749376a8b7516c3c94e13933a384c3ca90e50f2e541c3c5877b1ee64a243c68f6f1c2643943cb878b1ee61e343ca95070ef608c47df4f6f9ede3ce494881391cd94396872879b18fe06ec3ca877b23721e347b9878aa51331fc6128e52a1cb31fc87280a500ce0a6c80c50e598fe34a48728eb925121e347b9878aa1cb08ac872946c9c2704bca36d46d0f193efe63f899d014e3efc09d8e129963434c3cd52b78f261d4c95b4cb587720ed470bc2e91c2d3dde62b853f1ce5394e61392ba9bc74a942598e72a89b08ac9448eb921c93a9ea1d87950f121be43a4921b0f3240748b5872b0e4a3a9c7048517233e45ec7608fbd289a1ddc2ec8de29a5331fc3ca8d291a4a06ec0508e531eee50946338137063a1dec8124d25a95a34a63ca87911a52188c6928cb5196232cc3c495490f1a110c37c8c7f2bb61e641f08dab2172241caab89bf20e2410c80491dd13a643ec7428dbb1e5a262c18893cd15362c649808d450bb2176c98885e313fe04d462b91df26661e2c4bc8f711b82376485e8f0105324b2ca258f731fd61e4c56c8a87201a23ccab2927922424f4474592b12aa2419c5b3957521023ef43b99277251a1b8cadc922925f246447aa904d173242249d6925d290d351698087950f22188c69283e10f121e3422183110df233847bf8d450f1a1e546ec87ef026a1e2c6d185411cc13516868878b1a8a150494291811e9a4dd439c94eb2682574c14c92cb1b8255946da87931dca55448438fbd21c633440d09560a5f3396c7ad92f89a531e64188924318fe576c4df89072aae41c4aa4900923ba274c87d8e851b762a6c3c88789279a1e646948f71281e512c3c6878b1ee61e544bc8e0f1b56410c79683e10886262c18881bb0df22c643c98ad92b6e39a454393012296419c9738135288e4b3408b931123ca3ce45b38e091a9e3dfc1c7838924ee022c0b98181030652046d39011279655d49469229299e3ac470f90871abe2bbc5bf89ff11e64fd457b902725f23562a67cf3907120e3c5b394cf237611ec57793f515ee396c8c88f55209a2e645bf913ca5cf1e4c483955718fe576c4df90712086552480491dd13a643ec7428dbb1e5a1e443c493cd0f3234a47b8940f15b256dc54d944b1b561e547078e69150e452c83393010f1a1e2c7b9897908861be41f090b913160c4458c8dd921a24b9c84986e911e64cfc09b8c5723be34ac14c92cb1a3e559493c912116ce408493b8e8b2aea4a348f585db13fe45248408ebf01163bb47244ebf8f12176c4ff8d5d2bb60f8485c831105324b2c89088f31ee63a144e989bf120e2c6475f95a5275a40f4a618b7f1c5947ae14c878907c21e3422187950df233847bf808b08f6336c8f5820f213e42a47668c950d96382c8ae9560a67f0c44868930107c21e243c6844303761e5437c931106da4dd47bf838f1c4e022c6a8817303064cfc9c48ebb1fbe3472973cdab279a1e546948e0f0f221e2437c8dd92a921e34221879918fe3ef43bd936b25ce1e4c483955718fe576c4df90712086552480491dd13a643ec7428dbb1e5a1e443c493cd0f3234a47b8940f15b256dc54d944b1b561e547078e69150e452c833877b13fe3fac745957516324a346a586f91f7a4dac3c5898b0f1a0c4462b91df05324b2c64091271dda3922973d311257632047bf55619df235ea7efc03323454e261f0831105324b2c6da8ea102aa4e22640ccdb1902427a734ce690f2934a63c595490f1a14f49e687910f2a34a43c486f918fe576c3cc83e11b56241caab89bf20e2410c80491dd13a643ec7428dbb1e5a262c1888a9b16323dc4a07944b1fbe53842ed80a71d7627fc6e082991fd61e4c56c927927a250f47458dd91d222d9c833957525962a1c93b928d2ac2357429e8ef90e964b9aab0ceed1c913f7e28b95490f1a14f49e687910f2a1c1c694878908861be463f879907c236ac85c831119c23dec7ef8f7b1efe338428b878d0a7a1c1c69483e106221e5409b91df1b820a643c9956524f236d4aa887531bb20ee496590d12ac21e4c3c484eb0dd212fc25d84bd1c763e02ab0d5611df206840d190e29fbf3f7c1888dd92356533c9ba837f1dee4a6c6668cf89fbf490c3c94eed8f22)) (q (ReplayFast.packedGroup 6 0x55d4a32936d20ee413c7aa947917262e5489e835f2426508a829c9fd1d5226fc82990710f322c641ef83111e72319c4bc8edd1ffa411c15a9581243137261f19255219a372409581152a2a3f4aa6bd07329ae413a612cc251ca5413e8278f6920f5455e8ab9332a487490ca9c5419abb6506291cd2390f1d4c56aed9314aa8f576caa34ca39fce328a6abc979272d413e8278d56abb7576c63f5157a2ae31fa827d04f24864e427dccfb90f3541269219048a433490c90c539fa4864e7a7b4d2431ed1392e9218e4aa69b490c9a6549ba486526aa1bd4370f355576921955ca693490c9a44ee3a4863b8a912d2250f3532269218c88a1e3490c878505da486417274ad2431d29506e9219348a91b52343cd4e07a486381aa3ed24328f94ede92193b69b97490c6e54e63a486398a9e0d3c10f3549569219254a2fb45f43cd50cda48643326add2431ab54ff69218dcaa003490c80053cf8e0a1e6a812d24320495376383879a9f171ddc3cd539d8ee61e6a6f3d2431bcd537e3c986e929be4e72986c98b0f1a1e4c4bc930d208e3e2c47986e929b94f6e93993db26694cce3c88f5d153a2a1c742933322964f2c4df93ff279e4ff47ad941a9883310476c5243a4861e62744cdbf1d11405e05290169d533aa463f4c5998b24bb468f52438f2a0c4492187931ff21dec3c753058f1a4c148174ff986221e547fc8eb128de1e4430d90f90f161e3463f81bb28c63d341c78e2728de0c447fc8eb126d61e5c1de928f026a04dcab44e278f12110c1f08e271aa20f8418890d121f231fc3c687910f2a37dc63f9301288a30b40bb4df78f2e34a40528c2d1bee3be4a8c4e279c4e35742ed94e12472029414c8d2921495116a2290b6a6d71e543c88c7f0f1634a4693936b03a252b47388dd6a8c751bc1888ff91d6231fc1b695d328c604dc3cb8d29184e321aa37c78b28de4cbca378ff91d6254dc1c895d31b9255943c48c7f1c9e0c44868910f22364d54aed89071b3e25e49808deb295e1e340dd82112a5e2d9c7098b7f28ee40749918d51222e365c95a864127ce454c74482ef1c2e3c3c58c8ad9150e31fcaaa92ab15de3d7454e934f285a397493b878d0f2a32348018d5d1dde4b846228c431f49400e801857f0af63a7c900877b13fd480656c8a87153a4d3ca16898b120e50c44df8aef272e452c90093cb251a2bdc9b696051cb641a4842907f27fe4ff2787cf0f22d23aec80f806729c2022c7158f7901f6366a95ad46f04224d543c68ff91d621e241c895372ba6443c1889323222e365ca3b8d5116fe31fc88d8deb295e2a1caaa95db120e367c9558979131650c44df952f15b206ec5778b67256a1d4c58c87951c265544746857f0af63a7ca0b94a324ee44643bd8794a23327fc9cb958f22324a349b696051c4e357491c89d327fe3c3c74293d31b062bdc72d913d1b8251e478f904d11e62e6437491332361445e63f8dbf0476445c8b453559ff23ac418890f89b832c64a9b90691b824d52a37c311256a1d4c1c88ff91d621e54aa8952f28de31fc35d81bb212e1e34a9b95d3221e321c63f8f0f1b063b34120824322664cec8bb8ce70dae3d3ca77546f9ff23ac418890f9256a51bc78790611ea6354c1c88ff91d6208449f3952f062245ac73e95372236574c88790d129d637241c180870f1a1e543c486f507be554476f92a5014a06843c38ca7256e53b4b0391da9dbf407c63f54ef8f121bd4a774c87990e53aa84bceb121f13d4e6f58311256a45ac1c88ff90f2a3d4c3c6936b0a7a190c311936b0c82425c76f851724e23fea6a9c2112a5e0e447fc8eb10f2a0c44aa88ed92ba653ac6e48d532a1551be830821107be37ac18892b522d61d4c1c88ff91d621e546c1911b221e08eca378d990c464dac84b851719de4ba2a37cff91d620c4495a87531b060e44a37821106224ad48b58ff90ea637ac6c18f531d62443c1c887892a6e574c6e4956504860e0c868911b1cfa54bcaa892cb230a06840cd923f1d62357470590cf0c824f9a91fcd850e9248faa37d4eb2a6e574c6e49565221e090c1c190d11cfa0f7ca979551010e51bc6e381c70342066c70b91411b09371e8c28dc726c6320a8c2d2b50ea637ac6c18eef1a5a40748c2874924354186693952f1bd64ad43a983911ff23ac4a9b95d320c2360c3a4921b25ea53f47fc8eb12a6e0e44ae98dc92aca443c6939061048609046c183831ea61e3418890d11bd64ad48b587530f2a33f490d8d231d661b5c37386e30dd21b4c3c381bb279202849b38fc2a7931e249e4847b09f23e142f18fd09d6737ac6938ff91d620e44ae9953720c2360c95a87532436443c12182411ea61e34a9783110f2a55447598e79286e351c66e86a50d6a1e1c93d81bb0ee61ddc7a78fd10f1213fc9e454fd88c653f297ac72d203952be7588795295e187430f948d048a54dcae992f51a3d37ae1de8deb05360a648c752b59ff21e5c75883bd072254dcae995689ff331fc7fc87890f2a1deca564fc3a40a3f0a7fccff918fe0c441ef92b5226e1e5ca2690190f160e4469a83111dba40746a88311256a08ac1c88c7f289a39046c193c32a9a53aa720c31107be4ad489b87970456084463f944d29c21d247209565260206ec3ca921b0e561c941aa877b20163e2469b8e0aa03334a403390189ff31e340978f3e9a6b) (ReplayFast.packedGroup 6 0x327c35786a90f324d34188878b0a7e4e5ca1d8fd91fde50d4685936eab7f56fc3c7555daaba1e627e7cfcf18fe427498c8eb903b602246e44fcf98fe52b47e79495150e517c73e8d2913fa1e5475489bf131631d43c592610f2214fc9cf897923ba4fbc6558ec924b20aac3cc92431ee62dfc188867126922c647258dd5287650f49ff9047261a3a3c4794e7d8f3208ac73e83910622379c96192610f321e2c6f3822b1cfa0e44188908aa5874b0c1088c40a1173224845922d18a14986930925913fa549c91a8798a4c33f3ca4a8a8728be49843c58f730f2a3aa44c58979295655b44df8c75121247749f78cab272a5554955906711e645fc58c879916fe398c9468d4b28023a149a68ad927a6508c4e98f1e9cc70c44a2f9495150e55d49e983df1cc62b62833d0671ccd4986484898b0f2a3aa44df8c7523ba4fbc4bc943124c23d6c05092350f313d6e7ad87990622526c3c792590f2a1e4c338916a9eb71e543c78ea926925254543945f2aaa4aac9809259137e2c6454d914b0f323d6c188949a9eb71e4c56c8f5b0ce2563cae394df28fa4ffc96e83e11c96565c5b3928d1a964f8c9e293daa4c33dcc3c5545fa8be4984a2f89090f2a3aa44df89d31d0a36cca2f890924b21e5475486f3267a31fa6d9c79112f236cc92490fb13fe503c8e68f70a2d71e4c3ca86e90f1614fc92c934906220f848b59056a8bf49643ca86f51d5231fca2f9425120e4cf291acd29246a4c6475c9255076a08ac92c8e9519124d9c1c893fd0556477ca3f93f92445509663f945f284a1e6299ec9791b6626fc4e98e85267a43ec9dd545fa8be1e3c4fe8c7f24b21e5475489bf0f1625e46d792491ada406c3cc831107c20e4c70e501b9b66241c80d8f64a8bf1e5475489bf13fa23cca2f92489f9f1e4c039828f1f9d549e4ff952713f93f3e92c87931f9e0f041578ee2a1eb1e248f6916521e95256a4a878f21e231fc09b8c2318424aea878cc7f0f320c44a4a878f037643c4739813527f943c68789495a92a4d343c95495a69a1e5492c9349292a50843c8822b0bee1b94338878b0a7e1ccc40d87750ef230d47de86270c3e18ac30e879918fe0e448878249047e091c8e9879506221e2c29f9349225a49643388ea90b0215f46fc8e391d36516c7578d371dca351c9518e23200238249678ecaa3a7474c7d085b90a2e36dc10887891b2e3162951c4bb1a8e4a8c7a78fc70a021e2261ac79924b250843c887950dea1e24115910f047e36da930c9fd12f224246d987951d5226fc9245425a6323224a12525d80e649749308c352b4a3a82a00d40120ee4e848274d29a69231fc98c8d28a85f2a1ca1752598f321e2c1ef87951d520c446ad828f0f264d2463f92590f124c64a3b8d29053227f44df89092aae41c458c905d16ce57046ab921913fa1e449a487951d5226fc4bc8d571d1551de92c878905e2084463f931907be0c44a3b92f11ab60a646338dcb245a3dd401f8e811b7e3a0a633c3110722319c79c525987be1e541888d5b05320a6c147925918fe4174a3e925516ce0ee4ae0878b28e208441c8901d28ee08aca638f3918ce4ff461e8c3918a235e47448e4698a351dc6a88c510c821e641ef83111ab60a643c693610536477c3c7879509660a3c3c99259270a1be49cb89791b5e35b48588c7f26023d344c59453235223cc9db941b16ce414c8d18d1ca8e31e5475489bf18ea1e4c9a48b190f2234a43c789fd270a25e46d78d6d24924862744ce8928e20bbc1588c4f00da4d1c8035191a3225814846904ea98f1e641ef94c69b6f36dc3c85349a6921e5aabad5752ad61e4a9b9c9bf2b224dcc9ca4fb39f664bbc6488f969aaf355c3c555c7ab1e571a72ece5d262e571a914cf1f28453d3e6a384c31e9d3d9684e8eb91ec94f8e54d8791276a4f8caba928d2452413c7aa94d723213d967b29024aabb0c441c9955ca87b2a6c8a58b670f2250f4acb9067251a49dc9b69077209e3d54a3c93e9227a56949da93e329af535ca115597aaea565ca6bd34d15b141b6946906d29ad316662c8788a9af2da43cb879916fe38dca6b4e6795b61e4c73395c6a493274c924519faa8e467c6158e091da556fe80b8d289d433a84adf9482a9234c243cb4e898f2208ac7444e1d8f16387482e87969c3b1e4c37486710a7e3874a489057a0ae40028d1cdd9006643448d180cb019a34fc90253978f320f7c1888d5b05321e349b0829b23be27f44bc87951d5226fc4839397131650c4147879324b21e3c3c493851b5e35b463a90b116323d347b9941b16ce5194a298f5111e630f482993fca8cb2d9c8ee93ef15b22a1cac78cab1fce4ab43c98b7f0c7219045598a9b2296419c9e593ff24ee55d4a32904924253d463cc83df0622356c14c878d26c20a6c8ef89fd0f2a3aa44df898b18ea25e46d78d6d23ba4fbc1478ad9120e4e5c3c992590f1e1e249c28a872b1e3f9c95684b30df237fca1890b116321ce439b8f4d1ee631fc5bf945323521dd4479916520a6347401991a309fe3d44ae3927720e6413c7aa936d251a55d49ff93d2a73f1e641ef83111ab542c6a0d87969d17262c3cc83df0622356c14787930f2a49643c79385121250c4a108aef1d5226fc63a89fd1fce47749f792ad15b22c643c68f7316fe56dc72e927727fe3a2c92a90b1273d484e5bf879927a6))) (q (q (ReplayFast.packedGroup 6 0x1e5c3c6878908861be470992071aba42e49ff92392a024cd4ab690a71b4e4c1a614cc7f0f2e32bc3c78e33214e4bfc6148ebaa0f331fc657878f2bb6356c48381bb2372262c4bc9431137e27fc6ab924915de31d48ee93ef1fce4a9430d8a8725562c645b38ad913a641e2924c7990f1631fc5bf92a50c362a1c65789ff0f1e576c4df81bb2372262c63a8d5b120e51048ee93ef0dbe492465587971852274c7f392ab16322d9c3c486f91d0a43d44bc8f7128623facab6937320ce53c49468f2315b238cc85391df257543d663f8caf0f1e356c3c481bb23721e349ce8f8b17262e548b290f523da3e3c7248d5d1a5a534a952cc7f195e1e3c0dd879718524a94658813723fa38cc68e90a70f3147f663f8caf0f1e06ec9528f891aba27fcaed89bf2372262c63a8d5b120e47749f78d5712f250c470993ff23fa3f9c956878b18ae2d9c3cb878d0f12110c37c8fcf0f264a54a03879916fe430c6388d51242e369c67e8c7f0f2e3f3c657878f03764a947c48d5d2bb6356c3c486f923721e342218793252a501c62b878b0f32430c6388d51242e369c1f48b7f13fe26fc4c58c75120e47749f78d5712f250c470993ff23fa3f9c9568b67205253749e7918922f62a6c85c93d1163254b267eccfd18fe1e5c7e78caf0f1e06ec9528f891aba576c6ad87890df246e43c684430f264a54a038c570f161e648618c711aa2485c6d38b7f13fe26fc4c58c75120e47749f78d5712f250c470993ff23fa3f9c9568b670bee2a1c998956d16324c1a67eccfd150e4cc4ab68b19260d430e63f8caf0f1e06ec8dc878d1ab61e242218c570f164a947c48d5d0f261be43cb92950f320fa486185f52b061b2468386c31a2234547178fb9243635ec8148cf2ab0731fc3c98fcf195e1e3c0dd92a52bb6356c8dc8797252a17d44ff89bf131631d448391dd27de3f9c6ab92ad15b225e4a188e1327fe47f4ac18e5d13a62d9c9bb8d8522ee2a1c01a8b192aad4a9663f8caf13fe1e3caed89bf037646e44c58c751ab6241c8ee93ef1aae25e4a188e1327fe47f43cb8c2913a63f9c9568b670f1a1e2422186f91f9e3a1495280a5248e3aec58c90931d921e4c56c8dd91d22514cac18a8711e63974ab693d324ee3c8c94687992322508c1f48f1f2172247c48e9263256202cc07c9383153535ee63f8caf0f1e356c3c481bb23721e342ec857d1af53b263cb8c7f195e1e3c6148ebb214e1e62739cc7f195e356c3c492a522f634ac97f4c5798fe32bc3c781bb18ae39cc7e792471d923a4454391b90f1a576c6ad878926221be46f19207098223cc7c389ff137e262c63a890723ba4fbc70989791aae411c65595c52b062b649fb959127fe55b2ae2cc7f195e1e3c0dd8c571ce63b247488a8713fe576c4df91b918ea356c48391dd27de355c6558fe7255657149ce8f8b0f2e1e243c693110df2378c9039165014e2c646128b670f322dfc94c95e525a6575a764cc7f16ce315c657878f037646e43c68d5b0f124c4437c8de3240e4e747c5879722ca571463f8adb0f2632bc3c781bb1ce6029caed8b19184a27fc4df91b918ea356c48391dd27de1e645bf929925a6355c76495b71d29571663f8caf0f1e06ec8dc878d1ab61e2462b93111bc61e5c73984432b8a30a475d8d2b21fa1e2aaabd27713fe1e3caed89bf2aae41c48ee93ef131623cc56c87931d0a384cacd93d32ada3c8c94693e92322498c91454d9a9b2524275ecc7f0f3206ecaed95471ec23af417f816d02de57247d84fb582da3ed2618cc7f0f2e2da461895471c6e54b699a9306a6ff074c9bf54ad98fe2a7456c879113fe1e3caed89bf295a241caab90712a5a4fbca179249229a55d43c9905f1cba4a346a589d321f6384c611934516ce46448ab897928614d161bf9344a7ef31fc0dd95db27ee074c0e3925d079a49caa45cc7f0f1e06ec0628f8903a6522a9f4cb7f251a4fa4a784c69872231a418983749a7b31fc1738d3ca8bb31fc0dd81351ce533f63cb87330f264a543728cfd28ba4f046914eb78f220e441088eb6a413482463f4d3d879634f2626cc7f030630bc07b8c4d1f5a522a6adcc7f195e52b2791cf2323fa560caba5427ab22419a74ace95284d3ee674a8fb898533a54614554f9d2a553a667ce95199e1e4a748ce951d221e6a95fce95257d4c1e74a9306a9e33a54a7850799d2a41e2af2ce952bc950de74a9436a44b3a54912548d9d2a52329e0ce95278132c674a8cb0a2fb3a548be54d99d2a536275ace951d6a1e6a9e7ce95279d537674a94dca52b3a5494a4c699d2a31a43cd4f8b9d2a3e2a9cece9527393f3e74a882f0f3532be6578e958f323a547e7878d06220f7c6ad829928ce3cfa74ac29b1d2a1e627e7cfcf269a1e4a7e7cfcf0f1255749a490170f320c441c892591dba354498293970f1549667e7879526921e6410883df07220c443c490170966176c11592590dea31fca6394bd1efe3deca4b92590f320c4415990cca92f525c7d9911f00da491415590cca97b31fc3cc934904563f3c3c494bd05de4c049a4879904220f7c1c8831104563f3c3c492591e8652f46cb9475055a0ae4135826f04e24fcc7038ea302e632d40898c79291d405e63f878f269208ac80b879906220e4464494eaa6934d2463f95bf0f223f3c3c484432aba49643ca86f52692176c25995191bfe) (ReplayFast.packedGroup 5 0x3ddc97f8d6300ce160c7b0818327ba4e7430d87991d7a38d461780352456522a9cecc7f195e1e3caed89bf13fe356c48381bb2372262c9ab89792862384c956923918524bfc0338f6127fe0dfc69e81d327ba4e740e38f8b0f121e342218eb123c61e2c7bb915b1a76358c2c18d57196204dca2e8e9918ea47749f78fe7150e4aac65594451e0a38d47a3956d16fa506458c8b69260d4d5e63f92ad1d6230a4657878f014e02949ab52ad98fe3ac474c8ad90f2632bc3c78c292a8e06ec8dc95db1ab627fc4df898b18ea241c8ee93ef1fce384c6138c2312f2355ca1892ad26123a4458c8a8706fe07d49a28d3d2b1e3d1c9d893df1cba326c7b08a9b02fe51148a59335071e4f2c5be960b257d4c26614930918fe32bc3c795db1ab6241c0dd91b9137e27fc7588c291aae31d48ee93ef1536512c5bf87991f12074c6ae878d0f163ddc7f392ad06123a643c9878908861be47e78b19186231fc58c8e990f2632bc4ff878f2bb626fc0dd91b918ea356c48391dd27de3f9c7588c291aae4ab456c95b71cba2a6c7c48d5d0f1a1e2c7bb878908861be47e7861b0dca4f4463f8caf0f1e06ec8dc95db1ab6241c4c58979286226fc70989ff27fd4f469e88f2320da4f041bf91e319b130c6543837f21a2452c69e91e3288a30c46b18f61252a351ca038cd922ba1b54686544796324afa758cc7f185232bc3c7822f1d623aeca2387989d6331fc657878f037608bc91c81d3038e3f3c74c87931d62576c6ad878928a630a41bf8d3d23721e3422186f919624bfc1b480671ec2366c3cc8ebd27ba492c6264e9998fe3a646148caf0f1e06ec039931518fe32bc3c78e331bb13a6663f8caf0f1e06ecaed8c291d32551c8dc878d1ab61e2422186f903fa0dfc17091e31faa31fc1708c2906fe07f4657878f0376576c0398e99262a551c30d9209247609546908c8f265a52ea7eacfd526b619746df8fd6a6b74d6c12b80332a6238cc851553198fe32bc3c781bb00e630a48dc878d1ab61e2422186f91f9e54c49238ebd1f113f5663f82e106fe07f4657878f0376576c0398f611d32551c6ad878923721e347ea925304a930a63cc8b7f18521e5c6ad8789273a3e2c903916520f1481e63f920718fe4a9430d8a87195e27fc3c795db137e06ec8dc898b18ea356c48391dd27de355c6558979286249241f48fe725562c6436f86d516ce1e5c3c6878908861be49ce8f8b1c2633046708d5d0bb248e475293ff214e473cab68793199e4c1c31d9165202656e2903d2a50c362a1c65789ff0f1e576c4df81bb2372262c63a8d5b120e47749f78d57195625e4a1883e91fce4aac58c86df16ce)) (q (ReplayFast.packedGroup 4 0x3aeaaa7cb1918fe309c657878f2a9e3aec60f81bb2bb6356c48391b9137e27fc6ab92ad153a3f3c543914b131625e4a1887911eba53cc5be95469ebb31fc657878f2bb64ab43c88f5d153a27fc4df81bb2372262c63a8d5b120e51048ee93ef1aae512c7e78a872296564456c914d2aea328ca13928d1a961e4c7098979286256345b391572321309e61390a70f31309e63f8caf0f1e4ab43c8822b184e1e641c88fcf1ab6241c0dd91b91316510458c94ac9f9f31fc7e795d30f261b949e085f7252a3ad4657878f2a9e1e2c39995db1ab61e240dd91b90f1a463491292ad0f221e64a79839107d20844a46923918fe4ab43c8821107d20e443c986e5045632bc3c78d5b0f1206ec8dc878d184e34ac611831318d239cc68f8f0721a2091c1228383049208fc979943719b64dfc91b927b1d6e365c15891c929c548e691c8ebb1a4e5364a99917d233e3b047da91c0aba71e6463f8caf0f1e38cc956879104560e44ae990a71d7731fc657878f1d764bfaaa3cc7f195e1e3caa389ff2bb626fc0dd8c7523ba4fbc9568a9d269e328c7098d1d00ce3d840bf933527fe509cac893b51d5a38cca23537f995e1e3c956879126fe527a956cc7f195e1e3c0dd92ad2472074c0e38eb1185246e43c695db1ab61e2422186f90f160dfc69e91e326ae) (ReplayFast.packedGroup 1 0x1e549568791195e1e5ca798798995f4ab43c8822b195e1e3c63f81352a0a1e6263fcc7f195e1e3caa78c271c66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000440000000000040000000000000040008000480200000a4100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000440000000000040000000000000040008000480200000a4100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000440000000000040000000000000040008000480200000a4100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 55, 77, 87, 90, 107, 122, 182, 230, 234, 251] 0x8000440000000000040000000000000040008000480200000a4100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
