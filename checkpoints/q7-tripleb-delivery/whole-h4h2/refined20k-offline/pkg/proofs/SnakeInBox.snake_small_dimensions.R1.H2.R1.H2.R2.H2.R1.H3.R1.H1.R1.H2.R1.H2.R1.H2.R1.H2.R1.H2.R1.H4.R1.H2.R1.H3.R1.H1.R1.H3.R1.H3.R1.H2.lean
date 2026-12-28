import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x10ae0e264)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd8daa248)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13ee76282)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xbbd702de)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a8c4)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf15db256)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15d6b3294)) (leaf 0x1ea3cc72875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec5b8b3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xd216424809) (leaf 0x11562326a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xe45c1380)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14c69128a)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xcad8e240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13365f4bc)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xff5f73ec)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14f86e)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 37 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023c440871)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x109145) (leaf 0x110619268)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xdf5b736c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x145683504)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc357f2fc)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13c8c8)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf95eb25a)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x164ec2298)) (leaf 0x1fe3ec798eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xb2d5e2ba)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xda1342580d) (leaf 0x11c63126e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea5cd252)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x153ea028e)) (leaf 0x1ea3cc698b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xd259d338)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1386694d0)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x105603262)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1528f4)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 20 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 30 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 16 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 9 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xbe15c27847)) (.fork (leaf 0x1021fc3d83f) (leaf 0x2b3))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10d613424)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xdc5b1360)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x141e7c4f6)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xbfd782ee)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xe214427811) (leaf 0x13b846)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf55e3258)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x160eba296)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3cc6a8d3)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11862926c)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe75c7250)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x14f69728c)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xced96242)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13666527e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x102dfe260)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1736df2a0)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 4 4 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 38 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 23 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc4f897)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1358ba)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12789e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x148e8a288)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc758723e)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12f65727a)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xfc5f13e0)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x168eca29a)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb6d66234)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x139842)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xeddd4254)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x149862)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd55a3344)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x13b66f4dc)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1328b4)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1548f8)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 43 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 6 5 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 36 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 21 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 1 7 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 10 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x10c611266)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdb5af24a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x142854)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xbdd742e6)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe214427849) (leaf 0x125e44274)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x12c8a8)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15e6b5568)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c678c7)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xb613425843) (leaf 0x116e2626c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xe65c5250)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14d69328a)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x121892)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1346614c0)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1308b0)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1706d929e)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 3 7 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 33 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 37 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 54 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3344e88d)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11161b268)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe05b9370)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x146685508)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11f80e)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xb615429813) (leaf 0x12d653278)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xfb5ef3dc)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x165ec4298)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xb4d62234)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11e635270)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12a8a4)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1566a5290)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd45a1246)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x13a66d4d8)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x106e06262)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1538f6)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 42 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 21 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 51 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 31 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1a233c2884f)) (.fork (leaf 0x14624c41803) (leaf 0x2bb))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10e615428)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12681c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x142e7e4fa)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11e80c)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xe214426849) (leaf 0x12964b276)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf75e725a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1626bd296)) (leaf 0x2023e47a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xb0d5a2b2)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11a62d26e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x129822)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x14785e)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xd0d9a244)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1376674cc)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x103e00260)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x176ee65ca)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 26 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 34 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 50 7 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 0 2 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 30 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 9 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 23 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1622bc568ab)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xd212423809) (leaf 0x11462126a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xe35bf24e)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x149e8c288)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x120810)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xb215422815) (leaf 0x13165b27a)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xfe5f525e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14e8ec)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xb8d6a236)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12263d272)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x12b826)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xd219422825) (leaf 0x15aeae292)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x124818)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1418d2)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x109e0c264)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x184f022aa)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 28 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 36 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 22 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 2 4 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 32 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x720dc1a833)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x133836)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd9dac248)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13f677282)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xbcd722e2)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x125643274)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf25dd256)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x15deb4566)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba354668c5)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13683c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1288a0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x14ce9228a)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xcbd9031e)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x133e604be)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1005f93f0)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x16f6d729e)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 11 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 33 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 7 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 37 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 54 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023f44087d)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x110e1a268)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xdfdb836e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x145e84506)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc4581300)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xae15429813) (leaf 0x12c651278)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xfadee25c)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1656c3298)) (leaf 0x1f63cc7587b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11a804)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1388c0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xeb5cf252)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x148860)) (leaf 0x1f63cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x123816)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1408d0)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x105e04406)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x17aeee2a4)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 13 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xee19c2b847)) (.fork (leaf 0x14622c41803) (leaf 0x2b7))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10de14426)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdcdb2362)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14267d4f8)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0xc0d7a2f2)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x128649276)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12d82a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x161ebc296)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc728e3)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13783e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe7dc8250)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x10aa13) (leaf 0x15069928c)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x122814)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x136e664ca)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1035ff260)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x151872)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 26 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 4 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 34 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 15 7 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 38 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 23 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14227c4e89b)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x113e2026a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xe2dbe24e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14968b288)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc7d8830e)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13065927a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12f82e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1696cb594)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb7d68236)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x12163b272)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee5d53a8)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x159eac292)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd5da4346)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13be704de)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x10960b264)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x181efc2a8)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 43 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 36 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 32 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xda19426845)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10ce12422)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdbdb035e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14167b284)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x11d88a)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x126e46274)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf45e1258)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x15eeb656a)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac668cb)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11762744c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe6dc6250)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x14685c)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xcdd94242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x134e624c2)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1025fd260)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x1508f0)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 37 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be33c4f88f)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x111e1c268)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe0dba372)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1448d8)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc658523e)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13d84a)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xfbdf03de)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14d86a)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb5d64234)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11f637270)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xed5d3254)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1576a7290)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xd4da2342)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13ae6e4da)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x107607262)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1ea1d42a835) (leaf 0x17e6f52a6)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 27 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 6 3 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 21 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 17 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 10 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 58 [42, 26, 122] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x20238440861)) (.fork (leaf 0x18628c41803) (leaf 0x2bf))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1348b8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdedb624c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x144e82286)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc2d7e23c)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x12a64d276)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xf85e925a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14c868)) (leaf 0x1fa3ec798eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xb1d5c2b6)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11b62f26e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe95cb252)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x152e9e28e)) (leaf 0x1ea3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd1d9c244)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x137e684ce)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x131832)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1776e75cc)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 0 4 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 30 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 16 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 9 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3ac578ab)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xd212422809) (leaf 0x114e2226a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xe3dc037e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1458da)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xc9d8c240)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x132e5e27c)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xfedf63ea)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x10a16d) (leaf 0x16c6d129c)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xb9d6c236)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12363f272)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xf05d9256)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x14a864)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd7da8248)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13e675282)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10a60d264)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x185703604)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 37 3 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 53 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1622bc1882f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10ae0e41a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xd95ab248)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13ee764ea)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xbc5712e0)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x124e42274)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xf1ddc256)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15deb4294)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x115623444)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x128820)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14c691520)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xcb58f240)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x133e6027c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xffdf83ee)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14f8ee)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 40 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 33 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 37 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023e440879)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x110619430)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xdfdb824c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x145e84286)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xc3d802fe)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12be50278)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12e82c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x164ec2582)) (leaf 0x1f63cc758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb355f2bc)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x138840)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xeadce252)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1546a128e)) (leaf 0x1ee3cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xd2d9e33a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x140850)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x105e04262)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x17a6ed2a4)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 35 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 51 5 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 0 7 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xde19c27847)) (.fork (leaf 0x12622c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10de14266)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xdcdb224a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14267d284)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc05792f0)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13b8c6)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf5de4258)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1616bb296)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3cc6b8d3)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x118e2a26c)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe75c738c)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x14fe9828c)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xcf597242)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x136e6627e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x102dfe3fa)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x173ee02a0)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 4 5 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 15 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 38 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 23 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee35c5b897)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11361f26a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe25bd24e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x148e8a512)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc758730c)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12fe5827a)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xfcdf225c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1696cb29a)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x11b806)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1398c2)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xeddd43a6)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1498e2)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd5da4246)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13be70280)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x108e0a264)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1816fb2a8)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 28 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 14 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 43 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 36 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 17 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x20230440841)) (.fork (leaf 0xf61ac2d83b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ce12266)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xdbdb024a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1428d4)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11d80a)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x126645274)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf3de0258)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x15eeb6294)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668cb)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11762726c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xe65c5388)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14d693524)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xcd593242)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x134e6227c)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x101dfc260)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x150870)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 37 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3345688d)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11161b434)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe0dba24c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x144858)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11f88e)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12de54278)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xfbdf025c)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x165ec4586)) (leaf 0x2023fc60881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb5563234)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11ee36270)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xecdd2254)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x156ea6290)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd4da2246)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13ae6e280)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x106e0640a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x17def42a6)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 35 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 21 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 51 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 31 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 24 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb215c2a853)) (.fork (leaf 0x18624c41803) (leaf 0x2bd))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x134838)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x12689c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1438d6)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11e88c)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x129e4c276)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf7de825a)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1626bd578)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xb155b2b4)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x11ae2e26e)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1298a2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1478de)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd159b244)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x137e6827e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x103e003fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1776e72a2)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 34 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 50 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 0 3 (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 9 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 23 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3ac568ab)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xb212422809) (leaf 0x114621440)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xe35bf37c)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x149e8c516)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x120890)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e84c)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xfedf625e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x16bed029c)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xb956b236)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x122e3e272)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12b8a6)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x15b6af292)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x124898)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13de74282)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x109e0c416)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1857032aa)) (leaf 0xea1941a825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 28 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 14 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 32 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xf61cc1d833)) (.fork (leaf 0xf61cc2d83b) (leaf 0x15787e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1338b6)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12581a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13f6774ec)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xbd5732e4)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xc214427849) (leaf 0x125643484)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x12c828)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15e6b5294)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da394668c5)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1368bc)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xe5dc4250)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x14ce92522)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x121812)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13466127c)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x130830)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x16fed829e)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 40 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 33 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 37 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 54 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023fc4087f)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x110e1a432)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe05b924c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x146685286)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xc4d82302)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xb615429843) (leaf 0x12ce52278)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xfb5ef25c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1656c3584)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb4561234)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11de34270)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12a824)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1488e0)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x123896)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x13a66d280)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x106605262)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x153876)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 13 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 21 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 51 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 31 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x18622c41803) (leaf 0x2b9))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10e615266)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdd5b324a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x142e7e284)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xc157b2f4)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xc214426849) (leaf 0x128e4a276)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12d8aa)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x161ebc576)) (leaf 0x2023e47b8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63cc758e3)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1378be)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe7dc838e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x150e9a28c)) (leaf 0x1de3ac6786f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x122894)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x13766727e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1035ff3fc)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x176ee62a2)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 26 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 50 6 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 15 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [117, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 23 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2d4568a5)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xb212423809) (leaf 0x113e2043e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xe2dbe37a)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14968b514)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc8589310)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x130e5a27a)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x12f8ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14e86c)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb8569236)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x121e3c272)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xeedd63aa)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x15a6ad292)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd65a5348)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x141852)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x10960b414)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1558fa)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 36 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 32 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 25 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xea1942a845)) (.fork (leaf 0x1021fc3d85f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x10d613266)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xdc5b124a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x141e7c284)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xbf57723a)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x126e4648a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf4de2258)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x14b8e6)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de3ac678cb)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x117e2826c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe6dc638a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1468dc)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xce595242)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13f84e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1025fd3f8)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x172ede2a0)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 33 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 23 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 55 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3544e895)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x111e1c436)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x12781e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x148689288)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc6d8623e)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13d8ca)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xfc5f125c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1686c929a)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xb6565234)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x11fe38270)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xed5d33a4)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda19431825) (leaf 0x157ea8290)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd55a3246)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x13b66f280)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10760740c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x154878)) (leaf 0xea1541a815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 27 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 43 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 6 4 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 21 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 17 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 24 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xd219c32863)) (.fork (leaf 0x13224444809) (leaf 0x63e))) (.fork (.fork (leaf 0x102145) (leaf 0x10fe18268)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdf5b724c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x145683286)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc357f23c)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13c848)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xf8dea25a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14c8e8)) (leaf 0x1fa3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xb255d2b8)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11be3026e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe9dcc252)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x15369f28e)) (leaf 0x1ea3cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xd1d9c336)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13866927e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1318b2)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x152874)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(finish h)⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 0 5 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 30 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 16 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 9 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc5a8b3)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0xb214424809) (leaf 0x114e22442)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xe45c124e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14be9028a)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xca58d240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13365f27c)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xff5f725e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x16ced229c)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0xba56d236)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a844)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xf0dda256)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14a8e4)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xd85a9248)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13e6754e8)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x10a60d418)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x15687c)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 37 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 40 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x377e2cb87c29bbb349c2004ddb81fe14643df4dd983e607726ebc5e50a8637426eac6451ba7188c3304dd1887a1d142ac4dcf8f7204441e08d549b9b1eec3ca85b09b9734542c7850b0a0d372608883909b8f1f0c2c787830ed537163da81e100d602ca6e1cd150a1614fc2834dc182c607726dfc307060634326dec1490f7136ee2f485f10f9d36e63c18787057936de3da807703c202ca6dac6910d16343a6d9c43b0d2219926d8c4c10f6936be36986d71a1d36b626287b49b5702240d04da981a2034c6864da78d3a1a846854da5856a0acc6844cfd8f7a1b0467e86c49b470aa41538d089b431ed419f8d9f80da02ba6cec27d050634326cdcc0f183d355e6ab8a7c9b33355c53d4d979aae29e26cacd5714ed364e6ab8a74996b32d44c94d91996a26426c7ccb5131d363665a898c9b1732d44c54d359a6a26126c4cd351305361e69a89809b0b34d44bf4d839a6a25f269ccd3912c9360669c89629aff34e44b04d7d9a72257a6bdcd3912b935e66a589549a7734ec4814d779a7624026bacd3b11fd35ce69d88fc9ae3352447a4d479a8e237a6b7cd4711b935066a088cc9adb35044654d439a8622fa69bcd43117934ce4578d331a6e22826b5cd33113935a63d6821a9acf1ec404a4d658f5a01f26b1c78308ee169a6b0c7b7011e357e1a880c49abb0abc6844d5b89e613d43e74d59818e1eda6abca711a2e29ca6aac1450f71354e3db80c5188203226a8c70b0e1a342a6a7c8d511ae34b623c807b0f7934be47288e71a7b122c04987ba9a73256468a895a9a6b25e44bd8d319a6214743dd81150f8134c63dc81130f8134fe4ca89971a8b04c429d87b8996b261c68e89889a9b25144a189190fee246a6a5c9071a96352469d893f1a9a23cc48189131a9634ec6a3893f1a9a250449389291232246c4878901196a23ba6a6c931125e23943f988e69a97352c6a68d3b120a352447b8d4511c635044698d3f1a6234d469c8d3d1a5e34b460e8c1b10c534b669688709a5f34bc43f4d3d9a7a222269ccd39112d34d669a88a69a6334c445b4d3f9a7e23126a6c907122d352e69d8d491a8e24ac49689191236241c489890311ea32d646e88d50fda235a699cd33111634444464d339a66223a69dc8f91a3623ea6a4cd471a8a23826a3cd471a9234ec69b8d33116222cc455889f1142226c4478cb5111935266a188c09a8f35044674d459a8a350c69f88c29a8b35044684d439172346445d4d41918e344c4644d3f9a6234ec45a4d319a6a34c44524d359a7234d444a4d399a7a34e44434d3d9a7a34fc60d8c1910c134fe696886e9a7b34bc43e4d3b9a6234dc4514d319a6a34c44494d359a7234d44424d399a7234ec60c8c1710bd34ee696886c9a7334bc43d4d379a6234cc4484d319a6a34c44414d359a6a34dc60b8c1510b934de696886a9a6b34bc43c4d339a6222046998d351826304442c4d359a5a219a699cd2f10e934c66988d33182a304c42d4d339a5a21a2698c8771a5f1ec44394d2d8f5a2192695c009104e002a694c009104a002a693c0091046002a692c0091042002a691c009103a002a690c0091016002a68fc0050fbe001a68ec0050fba001a68dc0050fb6001a68cc0050fb2001a68bc0010fae000a68ac0010faa000a689c0010fa6000a688c0010fa2000a687c7b30f5e1f2a686c7b10f5a1f22685c7af0f661f1a684c7ad0f621f12683c00b0f560022682c7990015340e3cb800a9a031d6c0054cff8c86001a67ec641000d33ee31f800699f318f40034cf78c36000a67ac619000533ce30b800299e314c40034cef8a5e001a676c52d000d33ae295800699d314a40034ce78a4e001a672c525000d338e291800699c314840034cdf8a3e001a66ec5050005336e24a800699b3124c0034cd78922001a66ac48f000d334e246800699a3118c0014ccf88c2000a666c45f0005332e22e80029993116c0014cc788b2000a662c457000d330e22a80069983114c0034cbf88a2001a65ec44f000d32ee2168002997310ac0014cb78852000a65ac427000532ce0038425000932c60038423000932be0038421000932b6003841f000932ae001841d000132a6001841b0001329e00184190001329600184170001328e00184150001328600184130001327e2088008993b103c0044c9b87fe002264cc3cd0011325e1e58008992b0d6c0044c9386b20022648c3570011323e1208004991b08fc0024c8b847a0012644c23b0009321e11c8004990b08dc0024c83846a0012640c205000131fe101800898fb08040044c7b83fe002263cc1fd001131de092800498eb048c0024c7382420012638c11f000931be08e800498db046c0024c6b82320012634c1170009319e079800098cb02ac0024c6381520012630c0a70009317e052800498bb028c0024c5b8142001262cc09f0009315e04e800498ab026c0024c5381320012628c0610001313e02f8004989b01740024c4b80b60012624c0590009311e02b8004988b01540024c4380a60012620c051000930fe0278004987b00ac0004c3b8052000261cc027000130de0028025000d30d60028023000d30ce0028021000d30c6002801f000d30be002801d000d30b6002801b000d30ae0008017000530a600080150005309e00080130005309600080110005308e000800f00053086000800d0005) (q (ReplayFast.packedGroup 6 0x189431387bf1cdf0f9c15e4cf98cda33cc3324cd38a261c6a735c02f0f6a00c437e87b9188e00cc68c8c3b187234447358e4b0f76102c70e840d03ee030c73a8e451c2a383a735c7b50dfa0ca43dc8c9d1cd60d2c1a6834519a61ed437e8e6b069a1eec3dc86e50dda33e43da86ed0dca39ac3dd87b919521914715847d0f8238c40fb840b081a354439987570ea61d440a58d311cde37f267cce090f8238c40fb840b081a191c73884990906137427384e31a1e36d43328cf90d121d5c3a8814b1a62340a669cdf91c3a079c20181f70c8e1f043318cd31b6939d6323847d090638ac7384e7383a63872738cd0b1aa214fc3954e6f8b9239b62e887ce9cd71ee4734c1ed1c39399e1a687b69ccb19343304e639b6a198a730c9cd13c5397e50d81b51439391625884a71c8a397641684e09cb7032c3db4cf799ea33dc3304e0b8f1e382a72cc4e70aea1852718c7b91bfe1ff46de4cd99bf6198a669ccd308e61ef466c8d2d0f7237f4698814b07820efc3e683051c61395e3dd8cdf1c7216e272ac4c9099a36b2729cbcb1a4a2f32728c7b703de0332727cb2b06122cb2726c7b9022207b46ff4e4b8bca07b46fb4e498f1e1e4c6fd4d3d812234f43db4e47960a2c5a71bc5390eaa191c7134cc996ca348c5b34d6597d638ba702ce05080e1f0a710c7b703e6031a6f8c5bb0f75336e331868b19b637c2702cd111a3230e461d802f0066311c62280311c661ee47028e211a7a1ed42058e030e8a1e9432380bf03ee07b40e881c91aca1eec3318e0f19d220b433787330e0235443df8cc908d611b423384e10f7a36d42588e3699d31eec32387451c1a391433887330e0235443df846b08da119c3de8db51c6f0f9c66f81970b9e37f2710c7b90f6e07cc0634e339bca1d147194e1f9c3e2fd2717ce1f17e538b671687bc9c6738cc3dc8c47187630e471781f71c3538ce20387c29c5f1ee471786fd1c66030469e8e21006200bc3da8c47006630ec61c8d111c6e391416882d90816386c71886470cc636d466f81ed19d1390e2f28e429c8308647204ce99bfa33a46f84e318e8a191c33187b908ce35447188d0b0a7e1cbc3ab86711b7a07dc7064e45894e12c426e4e438a8638fa720c6350f7d38fe2ad8ce70ab138f65ef83ed17c138ee29f85090ab138e66768ce90aad38de25484b309b938d62f2849d0c1a150c3d1872b0bb6167c6a84e339bca38ca6b4c6fd089238326b3c49908c938ce71982d905a21ee471780c11a7a3884018802f0f6a311c0198c3b187234646188c2d184a30841918e1b03da383c6b386e9012e1ef416080190586087c6b44e33880e1f0a675c3d707a933be6778ceb0aad35a640787bf0c6a35a2718cce11baa189431387bd0f7e0f9c15f4e2f8fe21eda716c2c1101e0b0a6f4ce1f148228f45298a5114c2297c5378a6d1aae36645468a8b153a2a6c5558aa9157228e455b8acb149e2b1c51a8adf14ba2b6c5258af314d62bbc52d8d97160e29a45448b171b2a2a645938a85154e2ce454b8ab516922a945618b5715662b5c5b18abf15d62dbc5698b0316f62b9c5898b8b15fe2c8c5cc8b0f166a2ea458f8b4517662cc45aa8bbf16822d845e48b5316da2f4c5af8b7916d62e1c5bb8b9517062e945c98bb117422ef45d78bc717762f445e28bdd179e2f945ec8de89c57343c6da86450c3e1992714c7550e59389e39788570e5938965ce83a5173d388e5ef83e917c13386330884b0cbd387e5f78d2717e138167108d19005e00cc01887b51a5a38143db8d3d1c3e3594707c7b50f6e37e42fa85ed081637943dc87450f4a191c0fb81ed1c221984331868d19f6383c39986710cde3832707c7bb0f6a3444610870b1aa2382424c8d030986119427187631c1d359601787b5187a37ba70fcc391876311c70e4e219c4200bc3da8d2d1c0a1edc70f840b1a7a30b46108de50f7207dc0f68d67012e006403f8d650fde00bc3da87b71a7a1bf470680310c8e1e943a2803306460ca467086610cc619c439987bb0f6e34f46888c210e021c2c6a887bf1c12126423282190d4a0b441624e21880e1f0a706ce0d0f6d33863dd87b90062191c3db86fd0e8a34f401787b5188e00cc68c8c3b1872344437286e90dda385467087bb0c8e34f43da8d1118421c2c6a88e09093211946d6876309c616c42db82d119c60b146da8d0f0c5e1992670c72b0e6614fc3ab8751029634c416882c519c21edc41a849909b2342c33886270cc933866d684d709ce19c468186650c4e382266fccdf19c2155a70fcc391876311c70ecde51c371ee46ff8dbd0ffa1f0270cc7450c8e150c3964e178b3e16746854e018d52380270ac7b7095612d426e4e138f421ea2708c68f0e92198a707c5b719c6343a706c4d7106a1362681c7bb1bfa16c46818e0b8f261f3a704c59b0b32342a6f4cbed17c637a2703cbb70e9e2ee26fccdf90f6938166238c3b187237943dc81f31c071ee46de8dff0ffa1f02700c6a71a1537fe0a787b89bfb1eec2dd88430b65336e66d8ce91a1d37ee346868f0f9d37e625e8835097537de2fb8dc09beb156441c85569be70e1440783869be3155c3318ced1b6937be37486ef0f7a37b614f832e9bd718c43be87129bd32fd45f58bfb17e630145fc8c0d1806302c6cd4de7872e20541cc4de5881610346f1c7450a721d546f0c6470e59) (ReplayFast.packedGroup 6 0x26ca6a1cd3f133d36066c08d431a8224f47498d3b1251350e4a98d41127224bc4988951128a1fe44a14d419d2624944838e959aea242a749cd751aee24426bacd751d263a546a08d431d2234ca74acd4f11b53a4e74088ea9d233a443db88a9089622aa748c8a9199622aa747ca631a422992746ca9f1a3e2a82745caad0c962aba6b7cd6f0f6e2d6c1a98b589adf2d6437e8b5a993b2edc3a38bb89c47388c5f08cf717bd388e3df8e2317c232745ef4e239c461f0a744cbff1a5230026a4cc071a56302269dcd77122a34ec7408d4911e535de6bb8e891a9e35ba744ce8111dd353e46a8d4f0f6a01e446b4e8795261f041198a909d0b06843dd4e839436071c50e4e8191ca34f44734e7f9286251427f84fd1a1d39f603780629cf71ef4150820b058931ae3dc814518d6052273cc7c30efe16243b84cd38c5619a2681c6e70dc61f3a72ac5c10b7e36d26f4cd17049208341034e3d8e62213c3954e5788e2169a67cc49b086610ba707c6a508da119271dc4990936342a72ccb9d074e2e7a697c7bb07ee34bc6b8c7bb1ae2021c6864d2f8f7604246974e6996562cb472786df0f7939ce3e1876910a21dc26aec2ab1ab934160d487ba9c2b1cac41e8732993b0f6c70eccf70f7d32161798c8505f138be118839099e71c0c3828d0a99ef1e041ef87c299ab1edc26d8cd51c6713946874e399b5200dc0584cc79b52343401b80b899d3043c0d04cdf82ca018a66dc6510ca6342a665c44d009a1ee2703c3a107463432726c6990d36343a66ac7b709b6335426b4e358d821ef264fc7130f7d34be0d781a69ae306840d28c6d1ce306c46864e779b5e0bd473ac6dd0dc2343a722c1950fd20662701c7c104520e846a3c39b0ffa0e52675c2a319d5381658486b31615399e28085030f9d312623684bc987b15f42bc87ce987315ec2c087ce987730ec20387c29877379461d802f0f6a1ee46888c39187a34640198c47189231140188c31153e399c702840b1a8e392c3dd85f50bda1e943a28c2f1c06191c0fb81f31bde101c7228e75090639dc7384e459c8a1ed26a3ca470f4a1d144e389a3132a250c6bc8d39120e22a46998d431a82351c6b88d3b1226246449387b51a9e236c4788d77121e248c49e89511b0225dc69a8cb5134226cc44d8d6b115a34dc6b688d911da35d4485891f127625346bf89751b1236444cf89af138a276469788e91ae6242448e8937129235f44b98d871b1e26744d589c313aa27bc4db89bf13a227ac50187b916b22b8c5568e030c8e327c0fb87c1171e38d46038a571c9a28c43dd8a0503e607240e881e7142e24bc4ee8a631266279c4a389ff1af6284c4b78a2f1b0a29046c68a53133629844d38a6f1376355c4e689e313f6283c5158a3d14a2297c5368d99151e37bc6fc8663080e100c5ea8bff1c0e19bc3998d510932120c6658467097e36d466d8cdf0b75381e7298cc91a5a191c3a2866319c22d3c3dd8a57148e2fdc5d68e07157633a42448cc71cea2c6c7388d5119de38e47198cf71baa33cc313862516e61ccc5cf8a1d15f22c2c5498a7f0f7e2dfc3ab8673144a2a745458e2317822b3c51c8aab1536293c55c8aa914ba2b2c55b8a6b15be2b1c6cb8af315b62a245828aef15322c5c5808aa7164e2c4c55a8b2315862cec56b8aeb15fa2c3c58f8b3716962d5c5b18b6f16f62e2c5cc8ba917662efc5e48bd317b62f945f68e1f17f630146068d9b1816300c5fc8e2f17d62f8c5eb8bd1178e2ef45d88ba5172a2e1c5bc8b6d16c22d5459e8b449c0b1d142058e049c472f7c5f08e230f0a1ef2719cbe707f22fa2702cc39188a399c72d8e371c09399e3a284071bca399a735c64d0e161caa733c7b91cce1bf4018802f0f6a311c0198d19185e30ec61c8d111cd638cc2f685f51c961eec2058e1d081a07dc0618647193a191c2fa85ed0f721b9470a84ab096a120c26d8d511ce21ccc39587570ea61d4433885530aaa052c3e78e0b0cca34c42e68cf50a6634143b94c9d9cee39c42418e449c67399c735802f0f6a00c437e8b3d06520c8c62389c7134630ec4ca8c45128635e469c8907187222a46998d431a82351c6b88d3b122624644938d4f11b623c46bb890f124624f44a88d8112ee34d465a89a1136600cc44d8d6b115a34dc6b688d911da35d4485891f127625346bf89751b1236444cf89af138a276471988e511d235cc484891d126e25246be89731b0e363c4ce89ab138627544f789b7137e27444f58a030f7232746038c4915c630c454f8c3d155a34446128cdf1c7228747398e690f7139ce3dd8a051ce6285c5188a2d081638740f3840d080607445d681f70186298c72c8bf717fe27743238e3b171e37f449789e7090624cc4ff8d0b1aa2251c5098733069635ec51487570ea61d444b78bc11b0a36344cd89a7137627344f189fb141e28947078cf90f7638e466f8dfd09122c6c52b8a05143a33bc5238b4d15761ed437286e90dda382c3de8b0b0f9e395c2c489f11c7a27d45058a211bd239543388d2d1a0619926f4ce531992349c5f48acf16e62e7c5ad8e0715261a1c32b8a810c3a1d843cd8309165637a46698b7e9c1f33846fc8dd50c4a189c69687bd0f7e0f9c15e4e459c8a383a73bc6471c22198c3468e0b0f721c2c67b87330e561dcc3ab87530aa615540a58dfb1a62173468285329a07))) (q (ReplayFast.packedGroup 6 0x3e765708af49f3735f45654d579482355a7ccca431aad3e5e50c8a2c9b03285c5164d7f943228ba6c4c9ed14013a4e74989da9aeb24d46c54d919b2235d44864d91921224826cdcbf71b35350e5fb8bfa9f2b3e544e14e939f2a3a4c4e24d8d9b1a26aa7cacf951a8636446c48d7f1b0225d27cacd8d13613e4e6c689ac9b372fe46cd4e1f97da387a711cbdd1c453e465ed8e229dbf2f6476f4f8f97ae3b7a729cbb51ca535be5d98e529d232ec47484d6b975e35aa69bcb571a6d35b65aa8d6c99932d4c6648d6f16bd33266648b6a9d972b44743ce8b157935f65468d7c9b0b2a2c6c24d879512361a746ca851b1d3a2e6c98e8b1d1a2a0c7438a949d1b3a345514e8b9d162ac26abca531aad36665288d989b2f293c6cb4e8f949636526c9cf8d1b263a3c5248ecb14b13a3e7478a669f1b28cc7c5ca1f1f1328247c3c9f31f0b27847c1c9cb1af726e46c1cd3f1349362e4a48e809a7f327469f8d8b1b0625ac4a38d7a9a7f34fc4cc4c9d92663a26484891c9ae7226c6b94d49913235ca6cdcd9b1a923a246024d499a9230326cdcd9b193a3a246014c9d9a92302a729ce53179232745df4e539ca62f4a748ce91178e32745de4e919ca62f426b5cd6b178a32745dd4d6b9ca62f3a69bcd371ade2d8a69bccc916dd35b66b68d6f16c135b66648b6c9a9f353c6b78b5c9a9f33245b44d7d9afa353c7438a9c9a9f3a345554d7d9d162ae26c2cd851afa3a1c54d4d7d9d1a2aa26c2ce8b156d361e6c38d851d0e2a626c2ce8d154d361e7458ab49b1f363c6c38e87152d361e7468aa49b1f3a2c5594d579aae363c7658a609b1f3a3c5374d999b32363c7658a5e9b1f3a3c5364d979b2e363c7658a5c9b1f3a3c5354d959b2a363c7658a5a9b1f3a3c5344d8d9b1a363c6bf89711b0d363669f899c9d033a046c68d851afa25b2740cd3f133535ce6b98e811a9e35b469b8d6b1d213e0637e83530f6d33e674c8cdb1a16111467c4cdf9a26022466f4ec596562cb47348ec49eff344c23484649efb34a43ce87a69ef7344c03580629bc31d146f04ead8efe3ab2707cd131c1d3de668984991c1d33ae3e1880719d53dde6888cf89eeb344c04680629ee7344c66f4e139a2601b415280629a2b3454094810d01e934ae6958e1298931ed424f8c489ee3344c6b34d699ad21eda6fbc5e51bed37060f08dc09edf0be440a82fa9cfb344c04582a502d239f27b6c2fd0fe20bda7b5c7b5097e20bc6d64df39be61efa7b4cd1b01593d9e1c887c09ecb16e43dd4f638b6a1eea7b0c5b70f753d7e2d987ba9ebb0af43de4f5b9a2e18727acc7150f7d3d5e05987b49eab12f43da4f5389761ed27a8c4bf0f693d3e68d84969e9b1b0c3de4f4b9a2e081a7a4c6c50f793d1e69186fe9e8b345407a4f4385761ef27a0c2bf0f793cfe16087bc9e7b0b143de4f3b9a460d7279cc2c30f793cde68980629e6b02dc3da4f33815e1ed2798c0b10f693cbe05a87b49e5b34440164f2b82961ee2794cd1f04853c9e1c487be9e4b0dfc3df4f23870a1efa790c3830f7d3c7e1c387be9e3b0e4c3e04f1b87361f0278cc3990f813c5e1cb87c09e2b34740934d259a4a0f3a789c1470f713c4668a85069e1f068c3dd4f0d834e1eea785c7170f7d3c2638c87be9e0f34a43d34f058eda1f0a781c7710f853c0669587a89dff1da43e14efd8ee61f0a77dc76f0f853be63b587c29def03143db4ef589ba1eda779cd1308c93bc626b87b69ddf137c3db4e9589b21eda776c4db0f6d35060d781c11be135fe6bf8d41129a253c4a289431a9a3bb46a0894d1a9a250c4a2894f09d624c449a891f120e3a52776c7b501b224bc49a891f120e3a526a0cd411dda3bbc6a089071d2a24844848d731d02353c6b68d371d2235ac44c87e311353bbe6a0891b123e241c74a4eed9232247c4838e949dd71f041fb87c1022238ba774c7b703f601140624ee7938e15cc4e44ee5853e36fc1634deb9bd61efa771c0c90f6d3b86398884d0e513a4674888ac9c47388c5f24edf9c462f8a6a0cd411275353e6a788d89d033a044744edd8496093c3aa87289db71eec04781fb1d093b560b48ed49db3065c3fd819a9daf2b8c1428ae49dab344c1548e7c9da7286c2e28a1c9da32cac36c8b2c9d9f286c2e58a1c9d9b354c6864ecb94ae3a5c52a4ec9945228ac50d8a1d141e20245034ec795c61a4c5724ec58db61f3a761c5b10f753b063dd83f7010e3a1275fc7bb034e3a141cc8c571c0d332e665844b0f6d3af639f8e3c9d771ef46df8eb98f7a0a7c19982c49d6f0e6440a839699a736d46698d0e9d6b05343dc4eb39d2e180430187b90f6e0f1c0258d549d63043c08687bb0c021ee2757c77b0eee1f3a756c7bf0f061e1c3de821707013aae3e18e0b0f9e1ddc3b74ea98eaa336c3944ea78f7e085c1f383809d4b1b5436887ce9d471efc10983a107093a863da80b70fc202ca74fc3f71d093a763dd81ad034d37363dd84891b993a6e32784370cc13a6629f85451a153a5e0f881f90f76184c3db4d4b82ea05cc6844d798a9a153c6854d77872a1f02717c3c71c5d34ee688842e9a73191c39e86689a6b1edc6ac87f1019932d618283010f9934ce571829515c93a4e7498d33196a34d46c089771a7234ec4838d77121e35e46a689229a7735e46a68d3b124e24f46a589569a6734fc4d04e939346) (q (ReplayFast.packedGroup 6 0x38b2882c94509d6250a849c7bd1616393c84951038f760fdc0888f0ea20310cc87fc5ef0ab143f65ce90e1173d43ee6b990c11b0639846bd8ee7136d43e613f82810f9943de03881b1033543d63dc81ed02223ad2879ced715ae2aec5614ded866a37b26a6c6030b2a3532878c6450c92342a877c745207143b620684071ce5328e6558ca31c12101c3e1505f875a1f02749c73d0e65439e86089a321ce3a4a6a4cb711ff62dca860c9671bb625a281ac7c1178640d48604d739ae610fc6a45059a0b2417c3de505b969e2d3482d90eb8dde1ed2874cbfd1b35439e6c68f94a1cb33446668ef0a1c700f461d8f2c9c5f38bc3e050e18e461c8468750df87920f0439650dd8aca057c0218e30a1b70cf41a087cca1b304bc098872aa1af420c8038d0ca1ab0f241e087329edb08a41818f6ca1a7251406c8942a1a308c41a582fca19f1f0c3ca9054a19b1e541fc82fca197139c27487cea1931ef431984771c6933563db8d0f08823352863c7b709c611f477a50c5987600ec7964f7189063dc2861c7b50bde10f46fc50c18eaa1ee285fc74b0a2e37d285ec5eb0be637ea85dcf17033e3c6a85ac20f216942e63aa84490d0133ee3318cfb0cc142de3dc80490f720f1c088812d1aa942d61168f4aa1671edc2448e0ca07f020c81f50b189de13b43e750af87de377281ecdb5207a343a856cf671e3208a463b8d0ca0a736d482950ab9b6a343c3168668a0a3414433450a985163432853c7911a5542962b78d0ea1470b3c1668d46a14309341249066a13f0b9c6a3509d8c423d6a84dc9c702be272284cc7c1020e0e8c6f350979436173c50e50959dce26dc6ca5093961e3a0658f8b309a9b120c7614d919b2235347405091887e10f4799508f849a0924832508d95862b5a845c9c70aee2722844c4451eed421e2f78d62a10b2e743918b9e988b3d5c6228f32a1071ef403983071c5942065958319165935de3e08d7710263c6283fcb83172541f63db808f1ded41ee3de86330f5a087281bd0370ab941e61fc83f120a941de507907593e227e2815c691205541ce385906ca0e3286c2e98a1c9ceb2cac73a8b2c99c73d846718ec29a571d4c6954f478e8a1caa79ac6b71e6a13ec7a3506f845e3d9a836c6231eb541ae1e487b8a0d309541288d08a0cf05bc0b88d08a0cb059c0b48d08a0c71a0c42486849c6f1d1471b5061807e3c4a82fca7f1c822a0282ec3fb0f81416e5a68fd7169d416653f8633150140ce1cf9032a0af1efc380873d0a2a37aa82acefb10ae3c12821c5bd2085412e82587c0a0a7343c669862b20a320ac3334d398c6234e2827cda9019d41364a2894301d603c4686504b845e351a822d0450f6d41266878daf208f18e4367504583e63bda821c5c30f9d41065918b34a07f019479b503d8c5a199281dc73b0e861f3a81cce990e5540de41b855aa06b2f041e48bc2a0670e743e650318b82343a811d0230f8140be0fa87cca05b27e4507502b887640a63a290278cc62114332502588de3bca811c39d077e3c62810c46b1de5331621d8663198a156a80fc7bd0c621e2c71a501d887a1d2c330501b8f6a1ba421e87b508ee17bc7aa50198bca402270ec3eb1c39405e3dd83f702223b6a80ac7b703de3bda809c7510e6e1cca808c3f107f23bfa780c7531e01403e3858d511af234ea806cd3d01163bc2805c7510e721cca804c5350bb5401e3de821506063cf27e8cdb50b9a3f42802c4351a75400e3dd81af020a3412800c5410a7a342a7ffc4371a753ff61b283631a113fee38787c306da1f027b9c2af1ee53fe62a48ff78eaa1ca27fac7c102220fdc77586870d0608cc1e48f669fe71efc7848f0b0c5a14546874cff9e1633fc64f4ff18bc23fbe2a185da9fdb054c0ac8dbe9eff11ec7bf4feb8efe3be2696cd2d0f693fa63f78f389a0b1eec78687f51a0933de1ee8cf71df13f9e1178f4a9fcb042c7a24fe380ee3d727f0c5431fbf1d1471e4fdd8cb6197464f4d479a8e1f027b9c08d00d63dca67bccf707d21efa75ec5431d793f6e3e1877d0e023be27ecc4a31de53f5e1a186eb0f793f5612b82591a113f4e38387091a153f466fd85c71b693f3e3838fcd8c763d6a7e5cb35166e393c58f8fc996122c3a7e3c7c1073e0fbc78d4f318f6a3cd43f58f309f8b2e045c84d4f96ea2d446a74fc3965e2cfa7e0cb0d16413efe5868b1c9f7b2b9c57d4fbb9d162b4a7c8cabf15a53a3655f8ad89d1f3a3c7464e23944228d2744ca2114753e167c18a0a9f1b27d45054d9393ea28426bdcd7b13c5363e4d389c09a7f34fc4dd4d95934e26ea765ce871d962ba2743ce8b1d0e2b52745ce8b1b2a363c6c98a869d173a2c5604d959f1636547c68a4c9f173e247c58a369f133e1c7c48a229f0f3e0c7c38a0c9f073e0c7c289f69f0735ec7c189e49af7360c6bd89ce9b0734fc6c189bc9a7f362c69f89a89c7330c46178e390f693276689806d02e2018a6b3c6a908d6344c2c884851acd34a62f88d290dce1d343c487a69aeb0d541104d919b2235d2740cd91126a3a0464e894a9b1736446c58e89126d394e7298e229adf35bc7c84fb997322eaa7dbcb9b17513ed65cc8ba89f672dec5c64fb196f62e2a7d7cb491a6d3eb65948b3a9f572c9c59d4fa996522ce27d3cb2716713e965828b189f472b7c5794fa195c22bca7cfcadf15e9) (ReplayFast.packedGroup 6 0x2752905c9c7139226dc40189b4a4132be41588af6a0d741ac3e05207894240127b4ce1d0efa3cfa66ec4f109ee343a667cccf19ba342a67bccf707ce1c043df4c8f991e322c79c4d9f8f6a367c6844f598f7e3d644238f0a98a7128c2528d0a98b7316c62f8c531ed14816399883b0e51480e3db834d1aa548063e08e2f078e08c48ffc81f1e3946ee6208c4b1e25352e6a591bb1e893fbe3d18603093a3fba8fec49d0bb547ee5988b331da22c6c7df51f7994a47da859c7b70df242ca8fcc15502ba36fa8fbce991eed47d650d81c1143947ce3de8f390fde3cf26bfc77d1af940e639f90389f2f3e5c6bf8a1b143a284c5038809140947c63df877f193d335e7a88cd71ea947be20487c29afb1f0c77c88431df9361e25184a51aa1345607d8d14a28b24bc4838d909d9b1edc6ae834d190a3b3275fcebf0f8134de69b91449f6334dc7d84d979b2e361a7d9cf9513ad45168a28fb2a0b345145c44cc999922cbc5a14d859b0a41646be8acca3db361456451479b0a2b1a664ccc9228d35b65a38d6ca0d71d64835512d83ca17dc3da4e1b9c6e386a856d0ad0f8133ce6548cf29b4f329c6d34faf99561c2c7d75123893a448a85ac251054e42d27f1c7bd07ce3f8a7a1c40d1e8541763ca87bb20ba44b28f5c34b048a0cba839c64d20e547a61da87470a8638f27e7c6a71f9d479e2c5846f1fb147963da83351b6d44a63279128a31f2e745cf8e59231d3d367a687bc9a9b35343dd50a78dee429a6f4c363055608bc6f44d8fa182363a82ad0550f85478e14f90d099f71d1467d51e18c621cf433051df87720edc3e651dd8f063bea8edc7951df547662c68ef8a3af1df43e151d5968a35b26e3c7c30e1a371a8e9c12d23a3012479651cf83c6077c3e651cd9aa23bfa8e2d1c50f85472e3a291c9887a19828e3c7010efa3bf28e2c69f0f06470e2c490cea29b10cc8a65129888644a28e0d0550f8546fe7908f271bb61d1c2ac51bd83c2065a8ddc36706d234228dcc4311a754076318901ca36f1edc77187e51cb5416e82d8fb098a7314c62b8196a36b1ed40388ea0a3672cc48d8d147168233228d7c71d173d46b64e38c39139146ae4e38161139146a63db804b1c41317e62f8c65032d316e62d8c61032d42962b890a4a34f180c2ed51a58b2a164c68551a3986a30cc4a28943209a037c3da91050f6d3d6e571869315c933ce67986291eb54686571881915c9352614782930f993f0e7e18d48a3131ee40979188a33f161c2439020a04b1edc0f78ee29b4f369c812519da06603a40778e06991b32346864c5d832631740cc519b8f7628147699199941e289287fc43d21fd3a2e3da891b1d15321e3ca87ba9ce306bc7384f679ece321c78c4eb39d623aca764ca2b1d92465e5028a0ea32b111c29b9193886634ea8c8d09720e2343a8c7c3a90f9933a63dd83f719d146360458f36a31745145c35189878635528c3c7c107823d9a8c2c7c107823c628c1c3ab0f81460617c881105ed45fe3de8f3d0fd63d028bec2151a1945ee3018ec2a2f3023c17c51778bc611dc7aa4d2d80f234b28bad0e11a3234328b3d1670f7145ce68c83131a1945c607d8192a2df1ee479587e51d6945b63a28734a2d71d143305169988e30fc7955167807e45960fd8d54a2c701d479f51619ab2315477b515fa2b2354c6428d0ca2bb3b1c575515b87e60ff478151598f6e03440428ee29cf7023c1794fe98542082c7f48e7a9c67138c71951578f6e3bb44188eeea2ab064c6398196a2a7035406b87cca2a3040c7a2514f991e34328a6c5170e7e1562753c7bf076a3a9a874cb8f1f6a35bc70f8b95174a3a447c78d650f4a43a28a5cc6118b60642745cd911b16434c4974f93894a15042228ffe9e87101c7ed4c798f7a31e47a1510d8f7a01dc88683e718f3206c7ae4c7b98f631e46de4d6b902e37b26a7c6e50dda1f3a864c7bd0f0643227d7ce4121e23d6a82dd05b1f5d35266a4905b1a9d40d681a8d6a9993416c66450c1a1823e4a747d0591d1d35ce86090591ae63a2c56c4d87a0b2361a7c4d0c11ae63e2451d4d85a0b236127cdd0591f3536368608d8c9f2b43047ca4e87a18241646b98e869f7735cc86090591f753e168608d731f093e1e8608d731f0d3b2e6b990c120b23b2c57d4d3f9ae6430469f4f8ba18235cc7c551499ae643047c48a349af743046b98d7a9b0743046b98d829b1743046b98d8a9b2343046b98d909f0743046b98f83142136268738d889adf40d46b74e53a06a394a748d0351d213ece6a48fb29f6335247d84d6da0b635b269bd05b169634da8a3cd4916ed45166a48b78a287127c2508d0aa2831bb47834e418c6639043de513f893e12846a8513d821e3d1289dc1ef1b8144e66848d5d226f08bc17951238bc6448a89ac7bf1a1a381c10a8f20a26704a40968d08a2631ed419b8c44a25f1efc6868e0704263c82896c7c102223c32895c7bd1a16447c3118e34a253126c2a59004a24f397c5145125808e3422891c6070a92176a890c2330f813d367a688451e91447e35186a51a1544766448d0ca2371ef414f8dbf1c5944663da8337222f00d479951159436071450e5113861a0c543e651118f6a0784750510f84920934684510d8f7a01dc1f38f42a2171f0c2cb87951dfd404680883f72213165c3dd4ff98f463fe2883c7bd066a)))) (q (q (ReplayFast.packedGroup 6 0x28947445303a60642a2972d2e51ce1365e6ed81929f133e246cb5177a2ee1ed298fc7bf0e7a18c464f531d9cc2364a98dc79d0ef23bf298cc0d91a694c5e0e981d91d093a067408d6ca5332bb494c53159b5246da989c7c31aa24762988cffb06c24762981d30314494c3e3e18c8d1af9313e62782fca61b0a7c199832ea2831e743a085f322814c2e045910e9ad31edc3078d68a6133e047064e938e023a4a983c3450f9947663e187a323b14c1620684071df21e0c3e14d619ac21eda981ced3140d4c0668f8cdca57f4afc3db52ff869a0cba8bcc34d22f14bf60fd8ef6a5f7023c0fd8ef6a5f341645ca515da2ba4a6297bcad725cd4bd69438e5f14494bce5958b2d25e30c3c18b87cca5df0a7c65a82fca5db03b48ce4c8d8e1638249548d509d3b1eec0f48e9ca26f28f46cc4e5d973a417c5cf50c7a18e38cc72e4da587e234246d29136989f48e46278c8ca5d7274494a4fe7a21e3f9a6bfc7c30e0235fa974c08703554b9e57592989ac307ec6b052e5852e485a971c0771dc9334e3748cd29e1f201478752c7a58e2e7a970ce6113f535967308f8c9dbf3b7c6b252df958a2b5a96ec29f065d4b6e5759299161d3c263188f08a5b34a9468f9190a50f27ec94352d79a3e39fa943ca052336283c94352d5963e46ca969ca391b2d4b460338f36a29f0bf491c914ea59f24643da87b7125e44147c252cd811e3ba2965c22b1e953e2e7c58e8ea593022c77b52c7875e0ec46864cd39b6a334a962c4390cc53ef65888b1f23f63ef459852c3810a46da69dcc531a16111469d4f7f89463dfa960c1eb1ab14afe0478ef69e5b00d479652bd890a479a904c7bf0c621cf43c58c9e9f773eec74392091daf3b5c55d52bb9f22482295cc6d71e9947663e1878323b14ade6a88e729ee338247b84d71a00635c295ac7752381427631b909ca5674ac4685516d8c8e45b27f7c5971fdd4ac66888cf89e23146c78852af887a1d1471f4f279e4e1efa956ce331ed53f363148fcca03f11dc80f52aba102343466acb2b06262cb2863d0c719a945ce5958b2d210245cc73a52a988da3dc2953c3fd07e63bf2952ca1b24de28728dccd792372342a669d0270872334a951cd1b1a1d4a860848f14a2571ba4895529f9a7a3de2765cc3b1d954a767dd9208a5372cac1878b2ca00b11148024d738b0e3dc27dece4f16113e3e7c78d64a1f7336c7e750e987ee1f028fcd1f921d149b6936890721f548269048fbc9f2b49b44838f951ae53e26483926d1f113e969048fa49c8f48247234fbb920e49b47dd4f85920e49b47c24f87920e49b47c34d3f920e34fa7c5c90724da3e2a8a4c90724da45226bdc90724da35ea6c1c9071b0536464838d909cc349b47304f83a4da241c7c14d89a4da3622873d26d21ce27b45014e1fa3f2387a6b2d1f91ac94a669048afca52f49b44f45295a4da279a949d20916014a4604180671e6d4a3e70e83d91df1407e374901e9deb397477a528d8df211143404ecb80723cb2818c5bf206142e637c90b89d0f49b490489071d0e3ef48d08ecaa517397c50252899c3a4a0c63c5287944e27c47c65225a5064892942c73f0a861caa941c77d00ee1ef2940d05f1e39461e1fb9186a4ff49b448389a31af549f60de87cc9d133a246cb527b81f6489a93cc73d0e021caa93bc6030b063fc2620cc41189638c293acc63189a3232939c7bb02223412938c7011d2544261f883f722121f0a8d0d1a1159d47e63e08be707f22fa2764ca151d913fb67f691f9196936c66d888291b5949be0e281c11a1949b64ee816d13bd449e3dd8a071426449a793cf270ff63c8a935c40d080e3bf2934d18b1729388e7118e8e993b02341528c9ca4cf0bec3fa82fca4cb085c7925263902e0cba92ac33f24a949864a2894309f613e43e7525f869e0cba92ed11f0f793a2e48387b7125e44146c14d8b920e362c74550a993f6283c854525ba28e2b6a92cc64d0c9e342a784c7bf0e7a3c2292bcd9d037643e26c5cd8b1b22441449852558f7a085c8864ea38f7e084c75187fb1e4d49461fb90791c121eea6a9c7b703de354a73dc3f71cf545f68be8dbf24a23432929c307010a3dba928ce071e51493e6cb8a251471493663a8d0ca4970a8c922524985e6206c17a5243a4863bfa923d093236149166df8f6d05f202146864e358f7a11dc71a4d979f2a365a747cf951d1d36667ca8d989f333e547cc4d579f2a355a743cf951d0d3eee7ca8fba9d973e547654d538f6e0d3414f808f1ede354c6df4e358f7a1e0c71a5243907e3bf2920cce902de1eea91fc3f7010e0bda91ec0451e5948ee3db9025811e409291cc2fd18b20bca91bc3f107f23c0a91ac7b50dd210f47aa52338f6e012c8225231893a178c2ed522f8f7e03f41d18f1ea45b3b4458d507594523b247699074a4571edc0258d34a45336d4669843b204d489e1f38192a44b38743bf8192a0bf460c82f8d0ca447271c2bf89c8a4432b8c34b8ae4a153397c5125175a0be45d2699cae315ca34cc854521f8ac220ac2af521d8bbe179c3e7521b9a3e343a8bad18322e9486603880b8a30f1f040889186a42f06cc0d687cca42b34c46e152138b1e16446854e4d95c6393457252118f6a07848dac7b501a246d2907c2b11dfd48363dc81ed025e373a7caca47225a29127d9cfb31f2a482c4df4f959f2a) (q (ReplayFast.packedGroup 6 0x458e3de83e30642458a903c64f1af2481a946c65325194f461078f209e9f11c47a753cf869e0cba62ccc6518b206aa621ceb5188635529e6c075060e3cfa92fc33524bd476e8ed87c2a79701b48c653c9a2323422942c70125094f1e3df85170efe33fa8edd1db10aa442a9e2d23d1a114f0e28b877f1e153d1e2a18f469f5b2c947d6905b1f6a35bc70f8f8f1d222e945ca918b23aa393c59a4f519c3a0f747814dad9ed636b47a88d2d21d63d729e0c163025203ec7f253bf8e7a38529dec66d0cd54eee0b583dd22a94bd63db80d706923b8a6e7cdcf1d6a310c85653898f824e246865303a6064bd27c1cf8325a54ee688a909aa30b1f046868e0723094ede59991b0a6cb06bc9b253b39b524eca9dacc451b7d4ece3db8d09008a34d290bc1af0362485c14c829d1a194ec666b8db4a75f04440fd81aaa3e3145c8f853ad98d6343272dc7b701a2396a9d5c08b1e6d31566318c5505f13c462c28f10a3a344cc8e853a993f2449c50a9074a74f30cc61680851b7e0be29d2c57302ae1ee29d1c217058d4e861fb82fea543343473892a0a4730d2c11892389e133c243df4f839b1643044df92eb13f63e0c9818f88a30f1f04117836b230d4e7e1178e7aa73b1cfc3954d218f6e0d3c91952f18db64bc436f8d20a5871edc06892c2a293281c8a4539b8df211fc36752fd8f6e022497e53998f6e24c48698d3e98931ed43748c48a72f17247e8534795764d1a641c2911a4943ae19d90eaa137271c4e48ee70f72426c64153959a7a134c77b53938b2e3bfa9c8cdbf22fd4e3e0af855aa71b100c20287cc9d131edc7039033007e07ac0708d58a517246c3da87b71262434c9724f899b1643044df92eb1b2a398497a89f11f0e3e249458e8899e749646798d0aa71747d498053899c0e089c78d4f538f6a1ba421e8f52a29f0d2c02080491aba453a9c3c0fd07463c827e9c7c30efa3f4a9c2ce071e4d3a7e3dd81111d3d39167228c5aa70710f42ad4fd39fa63be266cc64719b14da674b9368a703180c2cb91fca01b4034709537f9c8e3e9a9b3c27d05064d9a9bec22704fa09ea92bc2271e393c1e2f38f06a05f079c8175367a6ce495a828c6af0d6a414280ec6e920394ab63da849d0bca38fc3da85e52559316e7388c5b1a194dee374843d19c14de63499026a6ef04346ae51fd8bca47f29bacfef0f6937ae3df874b0a1a1c246f5537383f61eea8edc7c30b2e476a9b8cd111aa1320e0ab8d0c9917322c6414dab83f636aa9b7c7bf26db1cfc3808c9e9e0f1b9c7834c8399063c728eec7c30b1a4772783c79f0ef23c1a8e3d1c70f85309e07c8101184d4dae6868d9d008209ea9afc13326bd31be6378c7722dd4da669885671aa94d9e0e181bf1a194d9608281aaa12b268c84a5185820e46127afcf5f1ec621043dd51afa35e2e7262dc07118b54d8e0888e84a33327e48cc92d2a12b363c975909525294d863e08107074635da722c1af1c894d7e0958d089c8b03f4722535d80960d3c349827aa6b7054c0ac8d0ca44310243d187c2a2bf1edc0fd808f069a457a7cfcacf1f463e7c5718ae524422b6c34a914723224d665128d98a4df173c90d926e9fcf3f9c68453579ff61ca29aaccd312353a3e3d1870b0e1a3a3a7e2d1471f894d4e0dc8f14a6a31edc0f992c8a2ef1ed42509176a69f317c686534d87ce4b8a9a5caef25254b3e48c87b50f6e24bc967910526913a4e3238e92a693388c76992e49f0b4b947c28ed31c454d1e5678ec72575393668f90309a6734cc68d8e4ca68b0cc481953438dd210d46705341866e47aa669c64719a54cfe2a487a31ff2178c89f93229ad70d346b552d1a5a2342299ec7331c4e152c6a85263869a498a99dd1911a324a926cdc08b1edd38d63748e349c3f387c6cd4e5b810a396a778c4831de14ce62239206a57311d495c5337966235b299ace331b614cce7de8d6ca66347b456d532f906637c2690cd210f9d4cb64a28e6712854cae8cd92d2a653251466e8942a2ef1ed4374843522ed3f363818fcca64f36446ca4fc595b640d657792969dbf160c91850b38f6e112430790b29ca72e145c98ba71d22394c70f8d9b1dbe40d45d08ba31c4a2df47e2527d957649f2765cecb1a114bd64f889f91b264bd2992c63b20e53e965928b349b0b00fc703527d9d1a3b1c97352e593e23e1c711928b2291485e90b829b25c9495e92b81b921f13a0e50d8a1d1d0649f26a5cb9d22ea2e7a613cc2b184e352a7b8cca919423dc27f7c5e51fdd4016324849b200934561b281671a293e667cc8d849aaf355c6c24f9b9f323e6a6a1cd571f35387e70f8d42a5274a4c7d252c1a5262c5294bd29316253ece7d992969b3328fc6cc529593a64a52943c3f90f814b8e19a92e2a18f431c3db531ba6361f0a964d2c90f6d3f3634e8fcca30f461c3e051f7994247da679cca519e5369e6508da69f5f32a47d74fe99fd21ef26b9c46b1ae5407e80f87bc9b6336c43da50b586c642d26f3cde70f813e4e3248f92a0e71a8c8395303a6064a1a7decfbd212542a68549286999f32ec66751538f6e454c96087cc9d1f35e492c872ca3731edc8a98ee2a60325144a19301209945ee3dd848922f53d2e1118f4a997f450c65f91b899bf01bc66f52d181024b428a4d1491d1d4b1e9638b9ca64718042c185da98af3a1462b8f0ca643) (ReplayFast.packedGroup 6 0x4d240f78dc0a2934e5c4f890e713fa3e5a9a4ca050f76439c6c08f971da627c44fe4f879f0e4d2266fc2a919bd4bf63db834f25f946fe21e91bea6934d248a452fd8f6e012c97e53d1a7a21efa6b0c7b7009635826f8c7bd053e4992616cc35185a0784738807102c63b62678c7b902be1ee40fd906099cb33946788df0a8cb10fc2ac54418b061774a2054638f6a10f466b5183973a2e7c3909183254551860b68163219e1eeaa2fd28707e23c12a2ec077244d4b466ae92d099d305bc6744f918e1638f294cd2e7253246847c8545b9c4651669f8922325b14f6e3de833f27b5515e3dc804b078e4592954c59b255139be3de806f1cdd445e3da8077067e078488b54558f2a382477f4c87990e39ca6e5c51b1b95514e0c181aaa8a3173c0da87baa89f2cac36d8b2ca3131ee40259188a89b1f0c34f91dca897021488980cf05ea03741f787cc99f71ba467d53bf8c964efa7b8c6a51ee14ac63858d510e1a4ac2855d0651ef545ae9ed910d1c8245aa95ac78f256941c63808e3ca58b35fc3de521981a248627e8c7b9136a3b9c7784fa1a75244da732c73d0c4a39926c2c7bb02c606d478651598f6e0e841d18da9069a34d48ac8d84a7c71f0411383a127c53e767ce8fa123422b6a925c3f1249539b66c58d949a0f1a3c3468d071cda3f4272ac5bf1caa4b1284bd09720e242aaa24c28704f5511e1148d46a15736d4962d2c5215545963dc811122c94e4661b8c3127221ef2778c9bf25d5314e3db8c531de2342a8bfc7bd196a45fa8a8c36522a140263009008a4bf41a492f50ad988642b475a544584521f029a2c339268940963db834d20494e4e3e187a3272533ee21e8cfa99d71f0c1f8836119d5510e5098a28a7071d149c152f7959e3b1c97b52898efa4a22a20c5f90bb54a8e91192a29f1727c472f8f8aa7bb36549ee543f88ee131a777ce1d25063d72784c7bf0efa3c22776c7b71dda3bbc69e93eca86f50dc3dc543d8f461f0aa1dc7b9009650e63dc810d286f0f1c6aa5435887a155aa19cccb20d615b46aa5411a8221f0aa18c37106ee064a682d24d1a0950be2a191fc9ba71ba46e950ff8e96145c87f4cc5998a343a8a8c0f922a150b68d192d7a1164b5c84d542b9c3a0f5c77c4fad97aa3eb28bdc7bb0b2e45ea956c2171d71401e3de829f200d400621e85589e9708247a54dd58f6a179421e8c490dd24dec6ea862b20024ab2a14c43523c1373e70e907899db1eec0888ebe99cf339c67685a6a0df41bc3e0535f8f721f0408883c1230e021c9af8dcea84f0fdc89c5255a4aa1ef282fc7c11a1a380c11487bf1e361df4380905f1e114c7e3aa87c10f7208bc6e44df59bb637d2a12c77f0a2e507c31887010e3650942c8858f0b121eec98f92590816103493c4cf3811a3a7a98fd2590e024c7c2a2853919e61ee4890840b081a49ac902928720d61f041d281111e395096a0f8f42a8470cd48485421821a379aa0fc40b0d461a943808647081a40e2a0ec40b0e021e8c75e541b8f6a406c2f78477106a3d4a85fc43d217d506624086d70d9d474601a91d09bff1ee475a87e71bfd4a8e84592a321354976696807724ba3bca8d3c597234d40de29c8d450a861ee40f681dca8231c04a0850a58a72429481b5417869a4c32a0ad24d020e3432a09c7bd066a446a95fc1ef257d3f4e3e186a31fa5480e3db808b240550463bf8ef8a81f35443e14f65a04e39547b2540d807e34d28f8c74b23e14ed69da8f3ea81738741e88f02a0db1efc28b873f19fd43c6878906ca8131ef414f93cc9e1f3c3c742540582da50128f8d1f10f7d501e0f0906503b93eb65878faca80b0f4c77f540380ee064c91283dd1df950063e187011cf13f363288fcc9d8734c40888ec2a7ff18ac33553fd8f4635447a353fb8e1635442229206a7a74f4c33453f9a18a3422697c7bb186a30b40b18d2ea1ef058c0f090f6a7ab0f9c9ea522f8f7e48bc4069386a65332cc65890d326521eda9fbce5f20e21eea9fac49d08e61ba427193f3887a179426353b186664ec29cbcfb3134636327c1c747077542ee06890ba9b2f0ae46cb4fe79aba3f9a8e8cc2523a135ee6bd8f82a247163489153d999564f62903cca1240d4f369e687bca7874f0c3df4d079a0e4e5a9c3d3870f7d309e6118c26a673151c99c52b9a5721ef271ace350f79394e72987c09dbf180c76f4ef98f863c0c4298ef8a65f1eec9978f64a72b3a5c9ca4f078e9a3c1a937c5d324dd45063bd9140a57b1a8495e5307a60e4bba9f8cc31185a426a9f7cc371866426a9f6ce970c063a12932c7bd04220c0c8f94ead9c3a1e0c75687bd103e4992966d2cd0f6d372683587c107ee37229f5c43f1e654fa63db81fb1ad94f9e3e083f71c054e8611493a0a1771f0470390bb1bce08a40848da8a7cb1c049df4d6d8f6e023c9015393a7261f0a8fdd1fb1ad9493675a8c432499365e72082b71b2e327a722c7b5188a39128b6c75522d9448e3d19122a7c71f0478d87ff1e2d4f8630490a6a7bf1ef403b8fe31eba3d463df87011ea1390e3a2843d1c854f6674c874527b14ec62f090eb066a1ed49ec843d22864ec433153dd92361ed449787b71cc249b44e389c921164e9498053db8f7a085c7f152ed808236f28ced19d25da039c70353d98a1643fa9ebc7b7069e012c8b053d580ea06529e9c8290cc9))) (q (q (ReplayFast.packedGroup 6 0x1eec1e3823100960d44928810d1aba07cc14f804b20d208c41a88e1d080a100c9758d9d050209fc9b38085019e49d406d938d206642ba928cd7d1ff63544385859b24a24e24867808505ea49d406752eb8f7a474c1e3935d0c8e10fc8144d8b9b164bac94a920b1cd94a160c5818f1e6545163db8f33017212742758ef4a84701dca1151fd9b7e3cfa7b8ce232136359283ad31d249e4b4c9a4ce5f24313fd63dc804b03e631aa7f1c3351fc539864d18d8c9b2b268c73652118f6e24bc8828d3ea277268c6c850e98c960cba981c34b048a4c32854c9a31f19466e3de829f21ad46d63dc8fed22dd46263dc81f3231142fe2f790be9abf012c6af4dbd9b7a1ee2a32cfed1b7b3ad46de8107007e36fa90cca051ac9454e19891529c733c7c4068f20a84f1eec5038e5f141e4d62a37d46f0f8144ae89587bc9b233644975929524164c9a7e8d2bf1fa149fe4d18d8e9f4336247d051019b2649747cb946d220139562e08e5499db33b43e0529795e24a5a960caf125814a4e57892929f3b2bbc96051eda3da3e729eed1ed15b9451e8a38f9ca273451c56e4d99944e3662969ca2725a54e5e9cb89fca8d34e5c4ff50e7a72e439a7d9cfb313f949767d989fe9b273ecc873526da4da364a7c6d26d1f19363e93689fa9b17362c6c750c19b1643026c8cd911b1d42ee06990ba9943328492e535f811a4d7aa0ad4150f715156a2a87c2a1e332ac8784ead9d5a1efa9dfc253277d51860b59460a56b4ad43e14eef8efa3bba8f8d1f10f7d3f4e6548fd2a3a3091c8e853cb854a4f2a77acef50f6d490e92187c2a12b0abc8c652a98d4a4aa27ecc4830b2a3f62a02cffb2809481e6529206a7b3329c9ec4c278252309a99cc64926713a867649136a6cb13ac05c546b881651ac3d19365272e3a8448d8d8b212a51a42f0913928d61d142a185e126ca26dc750891b27ba434c93f8931284e3fec38087c103c20cdc71c92190f7e09ac13894651bb63c8c8da8e06a4331ee43d18d8724ee1eec3e081110a861d1419b864721be1f0438087bf1ff648646f354278f4616347a3864b066e509a9eecea126ca26dc4d193dca27344e44fd8f991b32466c8549303140e364c7f085430f72469c87487b6a6e3447c98251a78f46361c8d3546ba6ca26dc9cb8ea11236362c84a94691462355c89b913928d64d94750891b1b1642544db939713fe28c4a348d57226e0784a36816322724dc42c487b92276484481b812d13463654730909b081a0cdc7fa87bf0f823dcc7fe93e6a8d7268c9eec91b1b164f72750d365272e1ee475085890b1a51ac5188d57226e4dc484a85ef1b2224bc9a481310b4237429a4c58d0b1244ec3dd4ff5a4f21c0432594269d434d949cb87b91d4235142a18a311fea3a849b28d450a8628c49cb87b903e64d246ab9137278241d42a18d45227541d63dd8a0520ea4254a038d1704923dc474c4ff5925e364484a946913fe355c89b946d03da3702750d365136e4e5c3dc8ea114623fd4323840d23fa1d147508e6b24f21cac3df870d0f8238ec9588a3126ca4e5c3dc8d7308d63bcc3dd946b1a7a07b41fb81111aae37a4742913720ce4dc49e091449feb1edc4988d91212a51a44ff8d57226e51b489c913b1346365473089c7026e1edc97dc34d25f545168a29094a3fb10343a292790e561efc38682b1200a447c9ed4ea1a6ca3a843dc87a323fa1d1474b87c10c8e3fd494287bf1e8e3fec86f8fef0f76044424e833719d20ac49fd8d131c1e420c1fb8de9226642b29fdc7a327f63d1a674c7b90f4647f43238ff51e8e127481093fa9d431d143d193650f721edc0f98ea11ff61c043df87c10c8e378486f8ce90f6e1d441a687c10f461ee43a2843d0f6e3fec380864721be1efca0e87a3227e3fc430294410f821ee421e85ef0f6e07cc7fd87010c8e1efc10983a1237e3564665900f08d63c9c1db826304da326c06c80d701aa4fcc6a78d272719326e7718d3d20420ac41974d598f821edc3dc8d5901ae035411487bf0f820e846a38c9b1d460fd48ef541da83a42646d44ce98f761f043db931f011e405c84c93e719d205c49d94ff589a2132c2678fef0f7612743d1843d1e8e403c7fd846b27e619647fa5219a432381a8cfc6a9233d507632387010f7e44fc3db81f31c423b8c6658d3d201e408470782b127b53a863d18fe09f433e5c7d05365881638da7fcc6471ff1440689b8d569f433e846ab5427a82e0d343de832f05624c127b8cd8b12363644498846b1ee2505c3de537193fe449a6e5c6531b954f0601a812d28e3093491e52bf9b22430289cc9ff13f63b22874c4070f4607bc0b189f103c243a43d1854313e2160c7f791391fde1cfc3df92bf0f4627c42c191c528e21ef49ed8ffb227e0ac49e0919f26e2368a95fc08f257e01143e08f73069a3454a1351399c7a1c0489f87c10f7e44e48e293db0562433c8cf85a52202354289ccd15011e4afc1fb80451ee60d3489c50e9a36a023c3e090e902224d940d581850302060c75080d31b5250743df912f1c0e084c7fd91e91e493af63d187011d794afe1a692bea8e327c43ca91c5241e4f6a6e5c44523ed40263d185e10b0640242a1913f093e372c754546f82224802a36c7bb140a3b4ca21546b940e1eec8738e5f1b0151a687389ff1f2d519e700910aa0eb27fc5099074a693) (ReplayFast.packedGroup 6 0x464a66cc7b7007e310469a4f658f761e8c7b285e10a86469c7f04cc1855a0ac46be4f659eca1ef47278b1b159e1eec7698a05123643046c98d810f6a24c489d925d28da330455d8f9b1d8e3e8c5858e471f4e191c3db90d30f821e8c5d685431d7a07cc3a28fe10f7e2dfc86f8ffb1c4a426466c8a0f26b2496c81a8b23166a3ec4a06834d24962f548fc918b167a47527b2c7831982191c3db87b50f821eec6e7858d0f460d349618ebd0f7e07cca0691590a861d147f090df1ff61c3484c8de720be34c49439079223e3ffc21b85d91ec933060ed87b51d7a1efc92a87b70f6a0d349618ebd03e61f043df9159281a0cdc2c6878319823fec75187b70f6a3af49e087bf0f8237a40ec91511a1201ac84a4ea39a1a084c701907905620cbc1318f269c9b2b1456b915c99831e8c7f0529d9d8e4a7294fc7830b1a1e8c0e9840703b24c4c987929f1d3d373e6e78ccb0b1a1e8c3e085e10a861d14323872b21be50fc7fd8d87234e15b42ed87bb1d2e04441fb8d5520de44cc0eb8cf29cb71f0411483a11e394da61b1931e9b9f16343d185431b9e4da47f8913f0e8a38f26e7c7a319961f042a193910f7e17843db834d1b9e16343da92fb0f76396c82281f31a7a50348ac87450c8e3d1c86f8cc11ff61d8c6f390991a6234347268f62a7231cfc3808e3c9b9f16343d185431b9e4da47f8913f0e8a38f26e7c5430f821edc665858d0f461ed41a681f31a6a3af43df8dcf0f6e332c3da81f30b1a150c3e087a31d7a1efc69a878320f24c447018da9213241ac6f04dcf8f7a0a7c19a8dcf1b520cbc32587451e8e437c7fd90989b9f1ef410a8f6d1b9e4e42a28ca1d28a2286a693cec7206935663e1858d1ab1486e90d909a9f7b3ef48d853f3973a2e7c8d790fd0e3e42c2980d3ef2601326e33a867f0e653fce69e8ef4996f32e465b85daa1c343847f94c7f9346422c63f52fba5f61eda79ec6ef1e79403e3db834d20f9318e3db87bd010201a46318e2ca5334a645874d598f46504283ec7b703f641f2857ca07215e1eea66cc9a31b1d40c68188cd89a3f175c9b44ced957632f2758ce41042e4f4a66cce571a1d339e2888ce70ac1437697392c09e8b1b943468662a87f150c3a287a30e594e26691938ca8cf3544a335361a6c24e22a0ec6710cfe507298cd395204143ce99890f2a41b422c73f5221a5c24caa65ecac3192d50b6970942d1b1d33066608cbd0ab542be97090aea63b4b8498e5369a6d2101c3e192210c061efc2b58e971996178c21e920ca443488420387c2a443178c3e086470f6e0d349108e97199610f42a18745263250fc80a90df0f7617e43028f4521ba1d1421e91410dd2336480d50dd8f7a0a7c2ad81db21b951be3e083f728dd3a263db8e0701c63a227a2cccb1e8a1efc6f48ccb1d2e1edc1a692c90f7e488466593950bb2101c70781d903b63ac468893131aa2447c94b85a91b853d163df87bd1d2e1edc1a692c9282e34548874eb19ffa342475880fb1e89483632387450a861eec3d187c121be04441fb920d1aaa3c4c71e81d7271e3fec67653698a2e375a80ac7b7069a023c80a50dd998215ac74b8ccb21ba45949b48c6b1b7e34343dd8d1f045240c48668f5ea87f0d349ca53198f6e0d348b04cd9a27e4a5c3c78cd8992f4f7464b501b887a1edc374901b263250fa8dfc7510e761cb29b3c51726cd50765728acf1f894fee3009395008a1ee27e7c6451f9d33a61da87470a861caa9d1c3e727454d8e3dd81fb26c54a5e2038e72a0ef1eec502858920ed43ce81a90f3252d42be50793759cbe493a6cec9f120e9413e7688b1b163d36ae6d587baa36f36fc14f82fea39351b44f893a8998b33ec6625139958644e2a1fc5e3287d48ae3db81f324554c563db834d262943ae716910721d647243da4fe39fc61ef2631cc63236d398e31d8faea8c7518c731545f958a3a32884c3c71fe93fae7f587c2a6fb0f1c025834f26f93f3e3128fce9db72e7438f8b9e9f7b2c6c7de510b8f861a9c885544ba6964bac9494c4b8f820e8c0848f1c98ff4c9c6b24c97a06a4a5c975d1a115ad311e6238c3f1e25473e58486bb161532568e88d08a25710d489553678e964002a06c7b701a65032881c7bb011e405c4029102a02340443e052518c963d1a808c29f0f7a40443df82b1055a1f0c380877d24a205b47a1525185620ab480b840d1af9404680883c704620abc0258351065a09ec900810724a1404680882ab055e4d9c89981f3078e08c414f87bd00960d4494383f507de0b8406790ed065a05b413d8dd9192a34548e78d5d05024baa808c3c71ff642648089201009607cc1a882e1019e0b8c1fa8ffb078e0aac15791330462054478b8c9718fe312c7038403289540461e38231055e012c1a8810d24a241a413d5367878e08c414f87bd055a0ac4025835126ce07cc80887c30f461c0476d83f12212475ca2f4edb9afe3f6c0b68edaa0231efc808904f26ce0ab41589011055a1f0c14f87bd05620abc1558ffb1c5e3bac17087bb1a4232346888d151a11413e7fd87b521323c5c90083a105c2413a808c7c30f4640449005367855e0434834823100960f1c1a8827b021a357408887bb020e0ab43e181f323a64d9c6ce803526ea45829b3c10d1aba08c414f92eaa4a310340868d5d20d2474c61d81f31a220ab43e182b10222)) (q (ReplayFast.packedGroup 6 0x40cc65a8347051a3cea64ecc9d263e44ca707c10702ae3ad26adcd5b1a1d4c464d18d8aa4eb2eb474850158bfe18443e74eb79a623ada815c6472055457e9c78e309f3b3b1c7ce52fb9d8e4d2a9cfc31b063e1f32623d05b188d435e84c90d6a10f393c6c2cfa91f4a4c4e7d89312a57b3ed495e52639ade498a9f9cfb71c3d461689b8fc49e5f268c6c84fd3a4d23f4a623d041262546ee5678ec71f45403e55d900e9e633eac58f905b1b024c4e7da91d5257b35bc93492639c3e3f4e5d28fb79d223e3a664cb3119914a564df9294a0b341647db526da0b22e5a8c5d18b1f6d32865928b369f572c8c7d54d8196462cda6c9cd931b0136266c48d809f2f364c7cb50e7a1ce3e5a6b7cbd51add3e3e5ea8f8ea3df378c71b91ee9de734b477953b5a76a1ef2870d0e10f7d4a069439280994f329c650535f8fea4d7a6d3c58b1b4d45be8b787b8a55b4ab43de542d9b2250b28b6c53922d9442688487b8a6fb09149be54258e7e5092878cca921e13ab63bf8eaca32712848c94f0f9e1e1eea71cce390f7d363e6c7926c994b32947e951d198424742879d0f31a4d363e6c58d8e996f32dc20387c31eca498c34f92bd1f264c4a931d263196e101c3e187a303da150c3e081111eca1ef419a840b1e62191c6f18de11f264ff48358d6700ee46ec6238f2e9e63101c3e187a31e62498c20387c30f8204448c293f29e633fec7f053f38f7a0cd42a187c10f461efc6f0906b00ee379c1d1911aa30f0784a114cb7996e461a8b3c6910d0d461e3e093730f6d32de8c287bf080e1f0c2c687a324c6191c65b87c106be461a65bccb70a86101c3e187a324c63d948e287bd0c8e1f043a290df02221edc0fd8e3722ce191c7b28407238a4fcc3e15167988e034c8b381cd1e61498e20584070f86498c3dd87a30bc2150c8d38fe0a4c71edc7b284070f7647143de829f0c8e0cd493187c303e650349f9d1850f7e1ef43e087a30a861d147a390df1ff6426403b94129db7503497153618f820f1c9b053e9a81a417a65bcf651e8e32dc9f450939c8e3ea28c2cf65080e3562881cabb2205403e56192f7161d45be083815722dd4fa689f919f1aa132de2f192071a3e32da6d3c49f1b4d3d962058f64a30f1f041fb93e7230e1edc9f49025201e023c8c2804518c2419c9d74f219c823c828c9c5412325357e0458d5e9dc71edc04280df1dc546c68d88e4d212546be8d78edb1ab64fca7e2cabb159e3b1c7e2529f8f7a4b849f88d2f80ee504a9f6c10d1c5d4da63db90d3126242a2881cac325ed4dce9b99102a437357c3db508ba116488c90d4fcb96363f2c9758b22a5832c6c7d58fa71646393c5848cbca5d73e7497592c09dd31edc047834d1dd138a62a48e289ecb3d9420387c2a62b00fc7184d27959e4cc46935181810e0c1c8c04f659eca16343d187c102220fdc98a86470bc2150c75e87451fc2378ca1f91a70f7e07b486f8ffb1b0e4da47f893ed1a5e42b26e7cffd20954fb60eb9133011a4fb2837c7c1025a44cc7fe906e98a7180c6295315a62a3d943e083f702221e8c3db81fb0a863af43df829f069a494c6b686471c0e1d147f090df1ff63c6298acf650f820fdc088858d0f7a4c546e78fef03da372c94f911f0a16361484353158f7a4c54352939f0c8e3e4c9fe539f8f6e1ed498a8f65011e0ac41a687c1273e4bec02283f722be06bc83393aea53f372c94f87c09b9f373c3d190150d4a49d47f050158f6e150c3d18f650bc2405401f834d011e07ec75e87bf0f820fdc0888dcf262210f43a28fe10c8e406c62490df1c1e3b8c85d8ebea4eb150c89f91f8a3cf419c80b53158a8617843de8f650f820fdc08887a3262a07b47f086471f26469c9fe91e71a7a3c3a98acf651d7a1efc3de87c126224f9c3da85430f461edc04787450c8e437c84c93149ecb3d943dd92752462494493a87c10a8617847b287bb1b9e16343d187b700960d4477b9011216a4d4491991331a7a10f43a292071cd638f489f8d511fe211ac8108eb30eba41a49e78ce70c8e4ec277bcf6524ea1edc0f9835100961f041e387b51dee022c80891592842497a928cebd0f7d48c62a185e10b1a1e8c3019231234e1ed49289441869637b280dd20727f94e467f68e1aa8431f041b29420a4eb3d943dd8dcf0b1a1ef43c192751fde1edc02581f32722406a93ac7bd24ea1ef43c187c10a8617843dd858d0f46510493b91a7094a48dc900921526e151063da87bd0f061f0411883c70a8616343d187b700960d440f98ef71a7a0214a068e070e8a38f47fd870d1a8e379c94390791d86447c2ec86471ffd49d63df873f28494e463d187c10a863fbc3db804b27221efc808834b04620f1c89f9251252e48dc8d4827b219a48040839274a3bb41a49fc53238a924c8a804c1071e393d963dd8dcf0b1a1e8c3e08f650bc6150c7f78ebd20121edc3df81f323ba3fec89f8ff1288218148fc8e0f08d61ef432391bf1d56344c3db858d0ece076c1a6902119b234f49fd924b184e3692755c34d053e494c75587c10f6e0a7c1a692531a261efc6f48217226633647038f270e8e437c6f3810d221e4c32755c43d22821d147a290df2086382c7558eaf2132169c66683e71bb63d8c89a8d31271e41828eec7a31fc1383e2a1913f23f21e8c2c68ff1080e383c35285ab23b947e63868d5119b6) (ReplayFast.packedGroup 6 0x41a28b5d16b196e419c0f68dc0a44307cca06516ba2d61ef419a9083219a101c65b8a31167a102c5858ec7159e2aec4d18d8d140a1eec7698d931a863e8c72387c30f8238943808b7f171e215c3de8e4f175a38dc4db910d042a426c778925d28da44dc7e28fa920b63ed46b78e1f1f1e3a445d2926923aa41047d28b1b161e37cc9109102a2d732dc833916b03da370286bc40b081a48128b5c7c10f76433432387bd053e0cd43a28cb720ce078468a910d07ce01dca118e41041e45ac332840d21aa426486b93b5095e12dc7f98c211876431405c8fd501a64814338866f22ad3fcea0390651a123a5c0f98ff31ef5433620387c3066e49543c190cd069647441228eeb0f7616249f6832ea19b433465b906703da37029f6c7c10562357483c93eca5871edc1a692c2a19b49543dd90cd207e101c92a87c3196e4334380870d0e16419c99482b1223e344467c5329880e1f0c86687c10f76162492a878320f2380c59e840b1bd21c043858857066e419c9949285167a4ca465b84070f8643343e0840b1c6e26dc567946b1d8e3e8c3dd858924aa1e0c83c8e03213647043c98bad1c4a0cdc8338a3120d61c943a8909920be4134a2790c51f0a07cc97f937721594a166f085451d32344c68a8d09006a4f0486287b71a1a3234942922ea07f101c3e187c11bd2078468a8071207e34449e091191aa24aa43db503fa0ca34246ae903ea52b1c3438589a31b1a4a546b98d111fa533e63e08de9066e345467c940720ca0cbc68484050806079c1a28f7b20660ba484f4cf99a2a078419b824d211e443c6ec8d1300d61edc67c8f332262098412e9384a653101c3e190cd0f82102c3858857265232dc20387c3219a1f042058e37136e2b3ca358ec71f461eec2c492550f0641e4701909b23821e4c5d68e2520ce28c483587250ea2426482f904d289e3e140f9834d1b5200fc85680cf021a4c2a994cde11d32344c68a910e9fa74c9c7368931191a246a7c2c9a31b1a3bc492e946d226e1eec8e28b1b140a2b3c3e1870116fe2e3c42b87b7125e4c9c970932b26624bec7d3905b1f6a35bc70f8f8f1d222e9493491d520823e747268f8512364bc695492b0a51b3804365928ca0974c9c73689311b96246a6b9c9a31b16364448d89311ae633e29b8c22922f9433683390cd03da191c3a28337080e1f0c2058e37081a1f04395920521aa0fdc08885450a7e37248569121210641cc9099370a19b102c20387c30c8e1d14206872b0a8a14fc866911f24a943363e187bb1afa1e0c92a50838f7a0a7c8414d2983e650ea7b3ccdb240a41ac3aa8f6724994f2e35486a724b243ba9b6ce41042e1efc28b877f26d932767d38c46a387470c3e150678c8e04bc09884070f86419c3a28131025e101c3e18e2720d604a40968d5d193a4d042028403081a07540e590d9279634a43e187831dd61eec2c4870d0f8208c41a58745026204bc7138129025a35743a887530ce6409c21b8d51223e344c23791c120f244cc866904b216a0e749788f4ca7971f0484c84070f861ef419a90b52266344c9e5806d1aa21edca098dcb1889419e3df840d24f132763a28cb7026204bc20387c31c4e41ac094812d1aba2cf45d689a31b1a28c45678e371d8e1d443a989b70f822e3c84c8e25193a419c3dd8a051da64714a27840d03aa072c6c98b1b21b239ac93c870d16fe3f4c3a28cb7026204bc20387c31cd61f047128b8f1c6e26dc7638129025a35745d689a31b1a28c4a358de91f4644cc68993291aba40fc68987c11bd20cdc9e5806d0f6e33e46cf8c4504ce3434a22917ca6532c247238fa720b63ed46b78e1f1f1e3a445d2926923aa410481a932924ba4634a36932b1ee93f4e55d8d431f46514c92e946d226e496c989934b26563e9c7e98335025204b46ae8801080e1f0c8c69133041e0f9c03b934d1db631149548cf89fa7416c5848fb51f8a35bc8208e1f23aa3f4a989cabb1636440c5618f9d28963f2c7d59312a43f3ec495e53f39ade4fca6ddcf8f1c3d514e89d9311265224c4954891a9eeb44dc9985329a2764c444988cf91235463681f8d13134601ac8c687b7125e33e4993891b25c249fc994908aa0cf1f040968801263e0fdc088913320ce3dd40469452a89f16243c18745165a39a4a2791731b7614442df921f0b4e15d43588f7d1d8932763a28cb7026204bc20387c31c4e1f04712906b21322e3c71b89b71d8e2b3c094812d1aba2cf45d689a31b1a28c43de8b0b1c9e0cd464e87bb140a3b4c6c9840d21b249e45bf8ebf16fe32dc0e581d5081a1ef419a8e4f1616389409784070f8638dc4db8ec7159e04a40968d5d167a2eb44d18d8d146237cc94a929f24ba4404764932b1f4644dc99892fb21e63ea482d8fb51ade387c7c78e91174a49a48ea8fa5161e440c10b8fe71b42384c176832e9d7f2c6c75f81cb03aa1ef419a8129025a357410b8fe71b42384c628832f05a2441a75fcabb1a863e8c7238fa720b63ed46b78e1f1f1e3a445d2926923aa41047e2913728da497477893f107ce435a6f9c9a3264e39b44988dd11235318e4e389c92356426c0ad939e9ba3359c9584da1880e1f0c3e08403080a04a409687bd1b460cdc0988265221e098c1958d131b4201b42f78dd1256202e46ed8c631d1237ca976cfed25da36fa86dc7bd196a436c79c50bb873a))))) (q (q (q (ReplayFast.packedGroup 6 0x45ca7a4c7751e91343e68784070f8543c634e90f0a6934d649a48d98a76f2c6c5878b1f23664edc8408cd51f7e426c94e50f18c7643c2642ce4d161d385e6f48d08a32b1e8c3858727227e465470b523b8f6e07bc0b183f7069a48ec6b6808f1aba31546428e71035604247664d0f8f72102c71b4d6d8f6e07bc6b653ff9b6a4ffc68750cf9c12433a9eac1b127a9394e318874b26f540663a2937a9c2f385c80c4fc3a082475469b8fbf1f862c7c8d98b8524da2e3c8cd8e52a1fb27c48c190fd1aca4fdc7115059a0b2498a90fc73f0a721cc294ecacf2539466e5c78fb89cff39fc7c650cd89c636c2719ce250f81370e96c8e22a52f2dfc3df87c1171e389494b4e6f8f7a0aa47375297a10e1ef28adcb0b0f7a46ec8ad5371a6e23432633c7c30f2a319a95ec7c1171e463c95e5127a8d2449a8c0d06906960cba8adcd271c8e3272633c69f1df53ede5c98e1f174e3eda641c3c703ea079c81790331905511e3db81f327ad4ed69da8e1ea2eb1f046568d1922ea511c686531583e64c52785c7450f861cac921853f2795385614b8f28a30b461464ecb1b1c9e327265bc7c30f2a380492153b59f1e2e0c7488b93174d419e8338ffb276a1efc28b92090f7a32dc70a864b288138569da84070f861efc3bf851726de18943e08e15022207b43de90671ff61cfc7858cb7078e103486c8c671df23fac781915b056208c48c0928122da310a633cffb0b220ecc81c4e158f7a32dc70a864b288138563dd87bd276a1efc39f90671ff6103486c8cb70f82101c3e1877f0b123be41188e79250e145c9b78d7d19ea0ac478583c70816434491c834b21de38546f68d13080a100c8348fed18ce3cac0209280a76b32dc9da946f0f754ed620387c3276a1e0c83387c106be32dc2068ffb0b1235f494b86a50d464a1c9008d3121de370c92c53b58c8e1ef483387c1081a0d7c14f8cb706963fec902875506ca0f1c6f68405080609e4834874500da43649da9107020e3fb47954cb78e8a419c7fd840d196e38cc0f683b3219a38f297dd33125f543366a28dc0a78f435478e4e33881a1f048338ffb080e1f0c3dd86471c661e0ca128d7d0f7e1a94351835f21dd38ce4d18cb7146238cc20390670f8210345c793c70f7a2b3c6c68a050f763b4c6c98abb1a863b1c7d18b0b1c8e191c8668b1b1c9e3e9c7fd916d136e0d7c7128bad233651b489b8fc520822cf490f87bd053e0dd47f1521fa3aa2dfc90f53c78816419c7fd84070f861eec2c4840d0f7e3fac8f88cf51c821d149e393c30f7a0cd465b864721b243bc6668cd103c23d9c6ec81dd0f6e3a5c6728ef5218e33748f2519b8f7a0cd492e8ef127e24fbc1f3919aa19b1f0c2c48ffb28221e543df924306be1aa435390ee9c67101c3e187bb081a419c7fd8e330f0635f435286a308163a643a28e3ca2233b1c81a4e33a0ce0ecc3de833f080e1f0c9b687bb0b1210347fd8cb71c661ef4203833f0f864db48864e338f7e145c3bf873f1fd63c2c67f936f1c7a33d46a28e99199a33440f080771ece07746ec8e970f6e3bd46728e3319ba4442804c2cd2011419e65b9067219a1eec0f68dc0a19b32dc83390cd03da3702866d0cd03e61edc74b90e9080e1f0c3df87010e7e1dfc28b8f0b0b123c34a0f87bd066a33fc83c8ccd19a2339477a90c719ba36da83cd0e90f7e103420387c30e02191c3bf8f0d0a2e4dbc67a840b207150e674c8e3ca19b101c3e190e90f7e1dfc28b8f0d283e1ef419a8cb726de390483381e103ba3d9e3de807702f631e2786c40d21d21efc83384070f861c047f5816d24864a1c3bf8d7d0f7607b43e0811118ae3c342c7859108163d9a9cec701273945ae0b685891d3d43a6206840b080e43a48b58eeb0f7647143e185890f820f1c84c82311f8e38945c78783219a1d148338647260a1c2c386943920f238bc78d810d229e0e7459e8abb196e28c44d18d8d140a1eec7698d931a86101c3e18de5136e1d142c48647260a4a5492e946d226e451c978840b175a100c202840d238a2c6ca128b7f189e079c09d92f3260e271c58492e11c8e311a627c4070f861eec65b87450c8e102c8e2834b1c3607840ee816902f241a413d8693189e409c1929090988f4cac7d38cbd188d50e632387450d4a447c74c84371bc2420e3399026a60b10342059305269a1caa8b5ccb720ce45ac0f68dc0a69b151429f911ea2d745ac6f289b6a2d7101c3e1916b10ae2cf43e08e25171e43347638acf157632dc51889a31b1a28143dd8ed31b26350c7d190e9238a2c6c323942516fe1d142058bad252a4974a36913724b64d2c989932b25e24d349708b0927e24fbc7e292ab1939514e3a286ab0d5a3a6a978c9a31cda4c9c48d92f112614a56386870b252a514c688911ea2d7101c3e187bb0c8e43a43c1840d1afa1a94351840b21dd4d3697093f127de07849a69423042a409c34592a2a1d3101c3e190e922d61f041e390990e16215c83387bd066a100c202834b1bda1f041e382310816420c3a284070f8638dc13c8275276a50e48be8de103ce3a6468990692842467485d4e2d8bde4e0a874c7bd22d6102c19a829f069643a43a290671bda103486b8e150f8241ac84c93b5a0d6100c20287bd066a0a7c1a590e904f219cca1c81c9221a0f9c03b8eb1276950e63de829f066a4bb4a1c8e2d00da) (q (ReplayFast.packedGroup 6 0x4fd49ff4c5d8dd210f495893c4a47b1ef495682d325b94e469c887b71e621ed421e85e5247a102c7f08e191c6e191c6eb8e430a861d149c18ffb0e1a1c2c89f906b1bb631743748c4919ae3daa62ec7c10e8a150c2f2843d18ba1ef266bccd7197e4ffa91ec7a327233cc43e08ed50f6a10f49c886e90816191c3a2840d247a344c9e28ffb0e163a6486f904582d230a461087b70f7e34540f9834d24064b2484a92d11c0e3dc46ec81411bcd4f163a28647240a43bc9ded3bd20e548f67988ed50f82102c71b840d0e8a191c3df8d15221e1edc0f98de9069a3424899923d008a43149e2826704de09c482291611c0e0cbc79382cb05ba3fec79490d527593dc60c381891c714ef631193bca78b083413593c4a7231efc79887c11a2a1edc0f98ed50f7a0f9c10b840b066639bc6f48eb92266342420284032721468e48c91a29dab3b547b84cdd8f1a3bea76aced519ba509c3a28dd4a84f2c2c3de87b519ba3b5488287bf0f82389455d8f3116fe246486089f11d9a3ecc4d185e51b1627e49d48f9b0c8e3fbc3d185431bae1d143dd8a07284e437c9c18b3d1bb62e3c72f8163228e4f547238cf10f6a3b5466e8fef0f7e1eec0b18f3103da1f041af919527c533c65d68fe11bc63fec4db8cf1125e101c6c78ac3197a4bdc7d653e3a6be3a7a97bd2f724fa4f8c84d8f8aa32b1e8c303919522d93b563da8ed50dd2103448c90c113e23b3455d8a311a8633743df87c11c4a3cc45bf8fb3134610f46c589f9275244dc8a38df70816101c5d68b8f0c8e43a480c90291b961d1459e8e110c461a346fc85f50bda4adc3dd8a071cbe058c7258a0f249e40dc86c8ac30e5a1c3495893dd0ea619cc88f846d26261f3c7528f48a56f382472492b69bef1ed420584070c8e43a480c8dcb0e8a188c35686bd1bf24c3c3dd81ed02c637dc81b90d90e5a3fec9588d13263e44ca8c2ce4723093b5620587bf0f823b542038b0b123243044f88ecd157628c46a18fb31346362c9d49137228e391c4fc87bd081a38947988b7f175a378c4db8e6d171e2cf464e8cbd1f8a3394a3791969dab28c42068b3d0816101c20284031bca2eb44db86470e8a268c48c8e6d171e2c2c86089f11d9a2aec6a18fb31b164ea489b91471c8e27e43de87b519ba44143df87c11c4a3cc45bf9263053e3b54967946f1f8a421c58791031b0636744978c6321360d3404793a0a59f268c48c8e6d161643044f88ecd1576350c7d98d8b275244dc8a38e4713f21ed421e87bd0f7e1f047988d1519ba44147128b7f0f7628145078ce5158632f48438b0f25ee49f485a8def259e431c49792231f1a370a76ac7bd053e0f9c0378ed505ae43ac7a04cdd99ba101c3e14cdd881633743d186470f6e1f0479887b51bae390c21e85e51c6e50fc2a187451fc2376c9c1906b1ff644fca3186e90f7a31763df83e703b6073c0ec916f18ba4e3c89a4cf18f7e0f9c088816319e24f5470393a52269468e6c191a313e224644d18d8b13f241d49068cb32115337666e8f310f821edc7ce93731636102c3238bad25ae246486089f11d9a2aec5188d430f7e34544988e251d8e2dfc7d987b5134610f471b902b19f61d146c589b723224ea47369137241a451c56193dd28964b042038ceb159e440c7e58fb1081a2e3c7da8d6f1c3e3e3c7488ba524d24ccc95d8e231cfe2814774923a9cff268c48c87b518fe39fa690c7b7069a07cc690823127ae46a41788e891a8d3e763da840b25ae191c48c90c113e23b3455d8a311a863cc449887bf0f822dfc7d989a31c6e33ec6c589b7275239b489b9147241a38dc4db87450c8e33ec8149019205610f43db93251da21a7c5d681f31a2a28c44988e251d8e2aec4f89373080e1e548c88b8f081a33ac567925b2696440c7ce8b3d1b0a2c3c5888b09257639f435e8e23219e49ac95785451ff644cc713931f0cda19bc502941918fe36d2957c7950e8a191c81493250d3e1ba486794610a8a0774713912d0cda19bca0c92aea41b27c448c89a31b1627e43da8d83241a41d2675c7b71abe37ba96bc7bf0f821ef496b8ceaa6bb01147185391808a4e4296bc7b70f7a39f43da840b080e191c5d6840d171e2c2c48c90c113e23b3455d8a311a861efc3e08f311a2a24c47128b7f1f66268c21e8e370e8a498c6c589b713f24ea47369137228e391c59e8def1f8a421c58791031b064b5c83a4def869a41a41e382311bde4d7433150e98c8e1ed48968df90c46406266ec4070f854c562069204a65f440c92350c7a266431a6c7c9a312321ed48828d8f249e4c845188f8d1fde281a8d2c7bb1a16469428d932ea05310f4814538fa71e4c52863cd1523b94e9661b93a525414ba61fb816303da04440d892e8a5bb0ccc96e4d8393e2268c6c589f91b1e360c672d24f222a27c483a924f1ecf4fdc84553cd8f7a0a7c1f393cd200e34326fcc7b50dd210f46fc846d08e63a649574ccd963e3b1c96d52638f7a331403a8307053e43ae72090eaa55f1d149574cc58f7a0f9c03a8307053e3d02957d2af19893a0e4f88d9113f2360c6c79075249e46ac7414d5f8f6e07cc6af4ecd9f663e5a7b8c4070f853cc63dc840b23dd3f269758c9d1f923cc269ac0e51a6933561998e6e9a5b390469686bf1e81484648c92110f6942064f8908119aa36647b852b7a5524ada6ccd45123ea) (ReplayFast.packedGroup 6 0x1d143e08b8f078e49fc91594471d1250843238ceaa58f2b3c763864724b64d2c73c932b1b2a4b849f88745260a498c5c787bd16164b1c8888c9c9cf32aec567925b08162eb42068b3d26271f045c78e25262549fe71287450f6a10f45188abb123243043dc931124ba3e5c6a1946d226e451c59e910528361ef45858e47193a32f4995927f125e39f468a8f058c8e37ba87fc7c1171e389464e50bf8f6a42fc3da87b921fe3c140f681dd225a39e420387c3081a102c3bf8ef90b22163c92c927120d61cf48a087b921fe4d9c28b8f0b0dca50d43e087910f1a30e487a4f058f6a101c3e18e790f7616243bf87951e0a1aa43538e649cf31ed485f840b0e7a101c3e1840d247e1ed43dc90ff1cf207b40ee912d1d2641ac3e083f70222396c62194331d8234347078517286939e6205873d080e1f0c3da9141081a1dfc3dd85891cf21e3c3c985ef087a145ca1a864720163d148218e0b187a395c2ba903c9d830fdc3e1877f1d8231640438cc11cf245e47b785ad0b5e4c226fec7b90f821ed487f83c721a2480491c90b5060a0c041818fed021a041c6868dfd25da477464186ef1cdd37f63e087b90f6a43fc3e1834b078e08c4868920105e634c40838d3d0f761ee439e8e930c8e39543398dfd1a723a5c97687bc9b370a946cd523f8f6a1efc85f87bf080e1f0c380840d247e4f943da901f282216448f8501f8f6a1efc3dc90ff03da1f0c2058701203e1cf42028403081a1dfc6b0829f0c8e3a4c3e0906b1b9204441fb90f522423c6485694331fda346c04382f921c23e048b3523fa47e1ed485f87bea47f101c3e187bf0e0248fc3dd84070f8616243ca87bf0efe3c1435491f10f6948fe3df84070f861c0491f87b50f7e1ee487f89192622101c3e187bb0b124f9459e877f1462450439e901f0c8e0a7c206840b28023a4c8058bad250e1e3c3c987c1171e41ac9969209069a07cc6ec9253225a42b4083843d0a2e41b49e191751eb240c2904cb7d16363b1c55d87bb1da624648608a051b26350c92e946d226e451c567925b26961ed43e1901f1c9e3e9c82d87b7125e482493f8b0b26563f148819041248e47545c192f91726466c5d393f2a4131f0c3df877f2412143c895523f88161efc20387c30e0210342018405249143fe09890fea7cb1efc9f290bf0f694f9620393e5247e1ed43e18ffb081a1efc3bf8ef90b2247c291fca311576246486087b9136e4c4492e8f971a8607b43da87c31ff6102c80f87bf0e7a2eb42028403081a2cf45be829f1ac2191c74990d90f822e3c835811107ee43d46218fed247e45e43db892f266a441493f90570aee3b244e491371e62456a99ac7c3266a1eda91fcb9d1cba0e2c91f4d618f721efc39e87c30efe35846578cb121c21f0408883f71ee135863dc8d61266a1f0a9f2c7b5080e1f0c7fd840b203e2eb42028403081a2cf43df877f16fa28c455d891921821eec5028ed30b12364c77c8d43171e4f94924921126222b3c842905724ba3b1c585946d1f464612908c4070f861eec3df840d1ff61dfc2c48d7d0f6a1cf43dc864721b248446ec91f1225a330a908cffb0f864cd43db53e58f861efc32393e4a4931ee43e187bb0f7e50043e0877f0b123be49438d7d05621ed480f873d175a2cf451891e324720d2c11883c718c60c247f692491a7a48440f98e3d1a8a36f2908cabb0f763b4c48c90c1140a364c6a189b726224974a369137228e1f0c3df9401171e1e4c3da914116fa1edc90892e126562b0c9ee944b284a32746a591af1e9d5096860931124ba51b489b8abb197a50945854f319462268c6bd4ed58f823dc611883c71e394cd63df877f0f6a47c42f7906d08d6126499a50cda19a1ed2861c1ed24e547863df92090a1e447a661c43d0a2e41b42358cd10aae40c46618db0a2571ba43e18d7d255250a6a14911ea03f1efc3bf87bd203e11dc37492090d4a143c92c912b23c13d663df8f590e9633ba8f8c7bf23e2189473250cd88e24332696c7b5239634b48615045a7b24aca740cb1b1c9e3a02964c7b5259243fa732ce9921fd4d9e21e85ef26ce399474c4f4f8b823d3a964c7b5087a430c732846b1d31353e7198b7ca12f286c50e8ecf212e17546a752039c9e3e92629cc530f6d50a692c94289ecf44547b3527d9576360c561927d1c6e26dca2d4deba03a37ac9549258a8b727c44d18a051f1a1eeca2d92e49cdf0dec7375391a722101c3e14f25923224bc85453f99a2a44cc88793f8a18b1ef43df821707ce3ae41828301198a37a466a8d152266443c68490c51c0e3aec08380fd1e4a0edc1dc8405271a3fb49a950038f7607b40b19002a5a31efc6f487b7069a34540f9906525a2342490192c902864112901c1dd0f6e1efc84a92031c0e3dc2643c16d02c605ac6435391881a1ed49c88ed51e623a0c6eb8e431fde376c3dd81ed0f76058c3e081110c8e1d142a190df087a1efc1fb8e9f1cb635c468c93f50f7e1ef41f38ea7255a3f8470c82d51ff6372262ed0ef0d525152741c7b5272210342058bad080610143df87c11e6234542038a311c4a2e3c4d191051daa2dfc48c8de91d0631746898499255211b489987bb1c9648d2741cb3d218227c47d98d8b275244dc7d087bd19aa0f9c981910f255a48f4a0b830122b624bc7414cd58f7a085c66a4ea78f7e0d7c75353f58dd2))) (q (q (ReplayFast.packedGroup 6 0x176c68f92071aa2359c80b87b6a287101c20590bf0f861e8c7f05177880e42fc2058e3322ee35643df87c30f6a16342f187a32286152489187c11c5a1804991849f094244fc65b8ef922163b8478885a320d6312c8d24e2d8f6a42fc719840b080e1f0c8a191230f6e0d3c8bb8d590f7e1f0485a87bb1c5a42fc20584070f861e8c71991430f6a1524770906b0f7635643df87c12246312c8bb4e2d8a9216343d185e3227e176c7fd91230f6e1f046eb8e2d0e8a376c2b18e8f1a261aa481081db272a44f48925143880e42fc2058e330f6a450c3dd87b91c66101c85f8d5928de1efa8bbc7c30b1a1e8c3da87bd0f0611dc8bb944d0d3e3be47a68d51227e1b1c81051438f723b7c3db834f00961f0c3dc8edf22861edaa33d13f0e1a1c2c8cf8d0b1af2481c68f85da9dbf1f0c3d18edf1ace15342a79466a28716343d193d90a861d14735914320363fc43549318a03716343d193d91fe2496468f901a9c67102c20387c327221c0485f87a31fc148fe8ea923f1a6e38cc5be926c995b33249364d4b9a9632b487e526d970649b48cd8d6f171e3eda745c8551df542fe20590bf1d161eec9c8874b0f6a101c3e187011ca638dc32387b9081a101420190d71c7a436483590370f761f0487a87b9022207b43de829f07ee49cc9748d051fda05fc0be8c8b1e813a2e20584070f8642fc9c88e8b1f9e1d2c3808647081a38f42a28c5ca3ef193c8fb4e8b88163a2c1a68b1b167a28c455d8919218242fc4f88ecd1a863ecc4d18d8b275244dc8a389f927221d2c20387c30f6a2eb438093151d1642fc9c8874b0f6a10f420387c30f82394c71b86470f7a1ee473e81f31bde04a4a1d5315959e343c7638e531c6e191c92d93150f7a2c2c3e08b8f136e4d2c81a906b0ea21d4c14f8e4f24a636547d39041212e475469b8c9d16fa38cc82c92472206493c6ce8a0f213628141148e7a993b394c3de8b3d053e0d343e09253171e07cc3a5840d080a100c64e90d9173a396472e8dd91886077c1c6838f25dd3a2e20590bf146224bc3da89a312323a2c8d18deb22064e447298b0b161e2c6c59e924715762b0c86089f11f66362c9d4913727ba4bac7e58ecd1a86451ca2592c10f6e441420387c3175a38dc4db91d51a6e1ef47278b0b16362e3c82c918325ca4d1c2068fc29bd728c485f840708161ed49c88e53167a1f0c71b87b9136e2eb458d87bd1c9e24bc3da89a312323a2c8d18abb218227c47d98d8b275244dc5858cbd20822b0c9ee8ecd1a86451ca2592c123aa34dc3db910527222e3c6f58b8f175a2c6c3e18e3328de416493e92469bd72df42068deb193a3a348c192e49bd72e3c3e08bad15764b0458d87c316fa37ac82d87bd1616393c65e9041193a47545ce8b9f210a49a41d68d331f724b9c6b79247276948fe8ea8d3720b34be42069058a17f379485f50ff8f7a2c2c81a90fea17f1ee485f8ffb247e101c3e187b51c7641146e887b70f820fdc9f38d6d011e39c49d750459c7648fc20387c3217e1f0471288570e0228c455d8919218226dc988925d1f2e350c8228acf1d8e3e8c59e87b50f7651b48e291371616391c7e28e791262268c6f9942d2656440c5878d8508162eb273cc4071c761eec8e291c29c7742fc3e087b91ff648fc71d87b7069a39e408883f71ada41f49f39025011e4b3481193af18c231f47038d0d1bce31cc0db81431fca4e346ae8c9322f139e620387c3217e38ec498870116fe28c455d8919218226dc988925d1f2e350c8228acf1d8e3e8c91f87b528da44dc4d18e6d285a4cac73c4e3ba17e101c3e1870116fe4114323870b0e1a215c5188abb123243044db931124ba3e5c6a18acf1d8e3e8c59e923f0f6a38ec4d185ef0e8a506c73690cd0f7a2c2c723840b175a43fc7e291371d924b84931908aa08b41143dc91a9217e48fc3e08ffb080610146905045880e1f0c85f87b52352359c3859044a3531ee485f923f0f820f1c7fd834b046242647e38403080a46a485f84070f8648fc3dc87011ff63bac2058bad171e1f045bf885724fd46a63db91a9288e357c02590111d125084834832f04f632446268d0d1e960a2489987cd18f6376285fcde5217d312e3db834f04620fdc6b6808f189646da85fd0bf167a28c420387c31576246486087b5136e4c4492e8f971a864b1c206840b175a45049e58acf1d8e191c7d189a3087a1d149e290d71e1639b47a28b0b0ea61e543c691ad1c8e449c8579137220632f458792969b0b2e3c5bf92971da236129e5c40b080e1f0c20692c70f7248fc3da93d90e8a4f2c3e09243250e1e543dd81ed0222417462b9257026238f292bc7b90f820f1c621924d1c0e495a8e1c7b527b2191c3de87c30f2a359c24486f91b964114700863b23860a7c3678faf1c3a0c2479e8d2ca58f28c455d891921821ee44db931124ba3e5c6a190bf16fe2cf491f84070f861ed4206840b080610145d692c724562b3c76386471f46268c3a290d71cda43643e08b8f20d638941fb90f5278a1ef4585829f1fda391c8bc8c9d125e3f14a168ea0a78b1d1421e86470816103437493c50b224c12915c7b9258e51bc91f52c788162eb420387c3081a28c455d8919218226dc988925d1f2e350c85f8b7f167a48fc3dd946d0b1244dc8a392c708162eb42028403080e10343dc90bf16fe48fc3da834b087a) (ReplayFast.packedGroup 6 0x1ed420587010e7e372c71e853f2366102c5d68a3112324304988925d1fd627c49d49137125e1ed43db91051b063e848f68d9925f62b3c206939116362e3c3de8b0b1c9e43cc7d38e53167a456c91f8f87236146ce88f8d7e9b331f0c2068feb0f6a1edc9c8840b0e021cfc6cc92a91afe1a8c74c8e3c9b33492498187bca76f2c6c58793b7163e36648d94f878f6a1edc882892f146226dc48c918313463e1a97dcacf25f53fae2068feaa29b15148a6535f8f7207b41d9935ea15b1ee43e083f702224ba485651e7a3ce1eea9bec3510f72012c3e083c7046207cc14f824526fa494c13d8403080a4dac0838f1318ee054c76a83ef21f148e6122834b24724daaa32d4650f713fae3e187b51fd61f040b687b90b12405c3db87bb03da04441fb8c572186164432387452562435486c924d1cb647c27f5c6470f723fac73287c124921efc3da87bd1bd21f0c23b85ef0e8a3d4ca0d87b7069a07cc77193051ff6432469a8e071e4e09b41318271065e0abc899947125a14c1698287c29a6b1edc01f8d34a1931ed43de86e9249209a412f90c905620cba732c74524923fac3df82170c8e1ee43e0829f1cca0d3492992371abe0f1486a8ffb282e098c2018f271c0e3a247104d5f9fd6492473292370f821d1432387b91abe50b47fd9417049a4b42a16d3050f85357e518891921821ee44db931124ba3e5c4d18e6d0f6a357c7f59237126250b476491371aae1f043df840b175a38945bf8b8f236a3fec84c8d5326562cf48ad51b59abe28c448c90c10f7226dc988925d1f2e268c73687b51fd60a7c7329237126250b476491371aae1f043df840b175a1d147128b7f0c8e2e3c86c8b3d22b6100c202932b07ee04448da9178a46f1f043dc924928364312732c7b90f8249243db941b21893fae3e187b50e023fac73287c30e023fac15887c10efe48dc39e87b90c8e4354924833326da145ca0f91f3261a1ed42f7843d249247c47ee846b19a23d52732c7bd194a1a94732530d8f8237a418383331a2a335488793f9261a4f3470390089abf1ee43e187b51abe16442c487bb28de3bac7fd91f09abf1ee43e083c7046249246af87c30e023faca2393032491511ea0f87bc9abf1efc6af9249048a0d2c96e4d5f8f7a09141a58de928361edc6af9447009607cc9be913318d64daa924d24903b238ca924ce3302d64922710c03f1c4149267198163081647bc9248ec7159e28c455d8ecd0f763b4c48c90c1140a364c6a18fa321fe1ed4206840b238a2c2c7238b3d0f7a38cc0b6941116fe1efc5d689b7262249748e491371f8a421c5879103265636cc76691c5238536ce4988db2a1ff38cc0b190ff081647ba87fcabb24922b3c5188919218226dc988925d239244dc92d8ec71d9a1eec7698a051b26350c7d190ff0f861034719816d0f6a102c5d68b3d26863d0c5bf93132656268ca0d8e6d126250b27a1c6470dd21f0c2068f431d261cf4a008e551a7250a43a9878f217a143c6b153438f7e18c47a1873d0e024d0c8f050ff9c66058c20591ef161649247638acf14622aec76687bb1da624648608a051b26350c7d18e4708162eb43de8e4f163610344db931124ba472489b925b1f8a41045c790ff0e8a492432387b5087a3d144d187bd1c9e2c6c5858ec7159e2aec76687bb1da624648608a051b26350c7d18e471f4e1f0c8a08bad1d264b24a0087510ea624c43c78b3d235a4cb46bd932ea1ff1efc5bf8b3d21fd40a6323902899df1d146694db3934639b4a1652c98c8e1d1476687b50bde10f4719816d2592145c380877f0dde05ec0bc8c791c8236cc38d866519de1a2c81852498f6a10f49248ecd283638cc0e881d50e8a1f046f287b70f7250ec3238cea9f932c6c7e454298dd21a94a145249a492102c8f752499c66076471981630f7249240258e33100e10340ea81d108161ef4766816d0f6a100c20293d9087a1d143e091091a5250dc6988d9b1e0a1f0c3dd87951ace373426a925923ee3c2a782c64719d5366e3dc83c7069e4bb46cd8f049e17354478552499c66058c3db8e33100e3b343dd91c3081638cc40387b70f763b345c787c1081a100c2029249175a1ef493f829f16fe37f49439400a10f1f045c78e25210d49263e18ecd0f7e1c049244e539636393c8204f258f6a1edc8828f24a65f4cbc91f4ecd9c6607647638919218227c47668abb1462350c7d99311275244dc8a38e53159e496c9a58e3302c628144fc8a0f0f7605ac3e18b3d20722c6c9c887b50e7a1c04323840d08163a4c8098bad171e1d4c84b924f1586440c9608fcb247e40749234e538c8e4e44719816b0f861c0439e834b02ce05a483487b5087a394c3de829f065e1bbc331867321ad3a2e3e18e8b1dfd40e62068e3302c605ac3e187bb0f2a4e440b687011dfe1a9c3548647081640e2719ce33217e45dc20584070f863d9471b87b8a2ef101c3e1840b0f6a38cc8a090bf0b1a178c3d191770c8e450c2a491231ff24cfc99c87551c524f8489f870d0f76354470087390bb611ac81085fb1b6234f46fd877719b9450e20387c3217e38cc2c687b50bc61e8c3dc914328ce101c85f840b0f861e8c7f04dfb9bf6399c8318ccb1ca1450e3dc8e33080e42fc3e1858d0f461f043da85e3228644fc90387b90f6a101c85f8e330f86450c38587c11af2359c80b87b6a40f)) (q (ReplayFast.packedGroup 6 0x44fc0888ff11a3e4c5c69e8da723f136e6a15864b0f8610348a092490f823fac199832d1ab21efc10b858d1df236e4674818d1d59359ea15864b24921ee46ac87bf042e45042a187c3081a16347f587c10f6a1edc6b3942f1a3e0ccc1968f771aa247a477c8ead031a36e2a15d42b282e4922a15c7c30f6a3fac3db8dd10f8645042c6840d1fd63be43bb877b0f7235643df942b0f821ed43db8edf0f760444a17860b0bfa347c0ec849d2492085c2a185e31a02450420692491ab247a43df4d019d5a10f46ed85610ab2340481d90cb0de636b47769287241d35668a08d591fd5467e3e1919f1aa232da8a0c40d2282343c86187c327221df47f5869f0f6a35fc7ed870128c23f343dd81ed0e7e102c71e94391a8a333c23681dd225a48d28a0d1411bca1ee28a0d14121863fac8e287b50f761f0c34f8dc70f8245343df87832492102c96687bb02221f0c6b38dd11b963aa466d8ef9254e4814685816d26c641ac68b8dab017a44cc8b25141a1863fac8e291410f761f0c34f8dc70f8245343df87830f6a1edc6b38dd11b96336c77c92a71a1605b431d90b90f7207b4088840b1d0a481483587c102220bbc8ff8dc8a283430c7f591c50f761f0c3e0914d2282484a754c5391ace3744754514183de1ed42f7878308ee1a7c92491410dd21d1421e92b928361efc85a840b1c6e4bf295cd2b91c6a3d3467e86550da21b5485287b928ae4624088804b02624312909d0c328361eda8a6d0c30f6a3fac3e1869f1fb645347e69212a29b17bc8a651898f7204448c452fd8f72515c97e9132a59b0d349668de923cd43163dc90df0ab61cb478987531871430e861840b1bc5430e3dc90c30f82431492450c38f86102c38090c30a721cfc71e50c3a1863ae43e090b302c6405c3dc4eb9a166430c0b187b908161cfc0f787c30e021ef47f587c1249238f46a285450a7e40dc70081e3080a35f4a2a8e1d0c7619447d790d51d71430e3e1840b0e02430c3aa921ea1871eec205873f1fd61f0c38090b30f7a1f0492487b903e638f46a285450a7e380420184051afa515470e863b0ca23ebc86a8eb9a8ca3ae2a1cc73f287142ce85987c321861d549c887010816487a861c7bd053e49241998feb0f821ee486187b721664e447f584890f861e5438087bd053e1be492483330f6a372c39f840b1c7a14fc70094550c763ebc367830923e5430e3dd816303da430c74f82d7011a3fa489981dd02fe05f479f50b38f861edc3da8feb1ace1ef492490b31dba4c0ca084edd9dba1efa859c7b72166102c9e14edd8f6a1ef49248dd10a723b741f3923ca8231d543e194110e02163c66d928d21721b3492153c38f761f043dc811103da0fdc3e187b51fd6359c3de92491ba2372c9e18de9255a50ac0b6858f22d649cc62b8cdb011a4814899906b1886396ca0a53c38f761ee408883f70f861efca08873f02da163c8b58e3d2786315c7008cdb05de351492190d518864a02956c7bb0f7207b43de92ad05a60b5c92090a125b942ce3da8feb21661ee43e185890f824924a0890c49fd73fac3e1840b1c6d42863dd81ed214233cc8874feb8f723fac3e18f652722102c75e52e9a5d228127f5c7b90f823fac9c89105236610349b987c308161c0439f8d7f269a38f28d9c40d23662df492487c11bd21f047f59391220a46cc5be92490f72102c3e187010e7e38f46a287bd1cfa34540f98d09008a191c86a8c6b0f7a0f9c10b93f91d7546ce7f587b90f8244149b993910f86102c380840d0e7e38f46a2853f0a8a46cc7f587b9220a07cc202840324921f0c205840d27221c045d6834d0f8228c448c90c1136e4c4492e89f1275244dc7d089f916361ef45858e4f26fa0ccc14f8e7d24a6191c56791bb1be24354723909b28ca3e9c4d18f6f1fd239b40479075140a349c6b28e531f62355401f80bd01764a9449889431c464a747268b1126663efc7e08cac9aab1ee46aa8c6b021a34348878ecaa20b28c448c90c10f7226dc988925d1fd627c49d49137125e1ed43db91051b063e848f68d99198a1eeca3792fb16362b3c9988a071e4a397c7118ac5249239349758fab1f96058c0f687c102220fdc787935f011a430c9749003081a2e3c2058403080a37a490b8cd527f2268c9b88b09167a4edc91f4cc58f823fac6cc87c3081a1edc9c88a310f6a102c20184050e021cfc66a92a91afe1a8c74c8e3c99ab2eb49248de90f72246486089b7262249744f893a9226e3e8449787b50f6e44146c191ed16361ef45858cd51c9e085c1f38333053e391c9fc8fa7198a47cc75d8df1254a381c18283011fda318c08380fd25423c5450281b91e4a32d48ef8e23077e34945628281192e2b3c72689a3161e4a7459e8fc29b3328c448c90c10f7226dc988925d1fd627c49d49137125e1ed43db91051b062df46cc87bb1cbe281c7928e23158a4f747d091ed28961f040b1811107ee3a749749003081a4e4458d8b8f0816100c2028bad13463e547e487c327221c043e087bb02220fdc9248231078e3b54122834b26d60eac7844fc9959e393459e92eb1f963f247d5923f23064a747de535fa6be2eb27cac7bb1cbe1f041fb8a0713e22c6c92489190f7a2c2c7278333053e325c7d38df11ca6426c7d88f9522ba2c3c58f8e8124da4af466483011f7e434494e4d998f8610343db8feb2722) (ReplayFast.packedGroup 6 0x4aa405c892f167a28c46c88403080a46749c891211b1a3ecc6c893a9226e4aac3e08e251fd60cdc5c7821327d220ec29f8539223e353c66d89b7251e2dfc86a93271dca396c584813d1b76271c81a51219a1a1d1471e9121066e38f429f8e99223e336c947914b06de0dcc139843d0dd2188c349866aa2433a646a3912120e5402e7d387c11ade1e546f48feb20ce356c68a8e25081a27c44d18d8d1f66102c2038b1b171e210c943807700e201ac584910f1c2e325489993f91a224f047968acf255634344978d9127524fa441d853f0a8614e488f8d4f146226dc8058b7f226e4e44993891b25522cf466d8dbb21aa43cc72d9375027a271a805c40d080e35fc6be8b7f0ef23fac83389f1134636347d98d9127522b3c2068d5b0816101c3ca8b1b0f261e3c9438e370c8e41bc7f0900b136e281451892611cda40b489b94592722516c879934b190a41029f4c7451c793e9e3e08d6f1bd23fac6ad8d15066e07849438ffb0ec6380c99b8f079e0e01c40358fa69e0f31149e492911a1935be7f5840d1ab6102c0f084070f821e4c3c78843250e191c3a28fb90f7e35bc51885431fc23c1c8df90df1ff61d8c84c93e92702469c7c98d870bbe48746a88d031f56392437a84831fb210fc3348ca71e6935be205840d1ba6210c20386471f721efc71b8feb1ab6419c0f087950f824a1c6b78b0900ee0a7c1f391591fd6419c4f8840b081a374c94387951ab641bc502902d2056191c3a281e11ade2c24a1190270d1646449278abb134636347d98f971a864ea489b91471086101c7dc8ec7215a40ac32387451fd6419c0f0840b081a374c6b78b092846409c34591910d261e5414f833500ee27c49438d5b20de28148168843080e3ee43df8ec71576268c3e08ffb0ec64cdc8f28abb134636347f5906713e23ecc7cb8d43275244dc8a3840b1c6e26dc3a286471d8e10346ad84070f821e541e390d5159e4cdc48d8b3d1cda516494951e5a3ca311484c90db18aa4dc2856d2050ce62b3c85651598f6e07cc1a69159281a491407e91550322373c63a812d26b94fa69f48feaa15b2cf49494dd38e8a191c988913b123624c46e592a91aa2374a6b7c843080e102c20686471f723fac83389f1250e1e542058d5b081a41bc5028abb134636347d98f971a864ea489b91471c6e26dc2038b1b1ade24c49938b3d23dd3ee63808fdb194a1a948774d6f9576268c6c68feb20ce27c47d98f971a864ea489b9147081638dc4db87450c8e10342038795163635bc7dc85450a7e447c5bf87bf1fd6419c4f8902d134636347d98f971a864ea489b9147081638dc4db840d080e1e5458d90ac9adf374c48d8e6d167a47ba6e9c43d1ba64aa487751ef96fe1efc4f8902d23dd4fa63db92c303e64fa27dcc40b081a1d1471e876316fe1efc7f5906713e240b44d18d8d1f663e5c6a193a9226e451c71b89b7080e1e5458d90ada66e246c59e8e6d23df51648f7506f8e8a191c71b8feb03c21f040b18f73022240dc0f692791c7a437c3df8ffb20de42b297cd2f91f7235bc7c78e1e9b9f05a43e08dcf20c94c063db8c290c064512650ccbd1b75436e6c68fb31f2e350ca219137228e2cf41a5834d159e24bc86d929396fe1efc92d8b1b252531e63de833518f1356e2058e370f714eae0b4806b055e4eaa99bcdcb191941068208b1f266d49d63de820f1fc537760e18ddca61f31d40c84d3f925e1edc4f89375249e34fc9c5d451271549ee0b3927aa0a751449fb90529ecf27c49ac8f672691352e88a8d4aa527423486e929320b64c3c6c04d4fa23e3f6a8f7d1392342391c82d91ef1b013eae32387451f553b4e6c5902d20ce27c26c9cd931f2e3b4c4f88fb2a28b078461090ab00d634f48a24fab9c92409a81ad37521e5468687991a120694c3e8ea8e53261d36ee9bf8dba9c3f103470f530fa11a3332a29d453223d3b5e94c8ed725b5419e20387c30816419c71b87b8a25344a498753379f624cdc6c0518ba6fe40d48c54f8f9f1e3eac6a79274a16342c46ad504fa6fe32f48c5d05b208247546c0c7c1171e3894934529da06a4a72824c4890f2a4122666cb1b161233346c0529da53a4b6c901918aa5ab2c6c72792d49f4b3e948278ca0a1b7493c6c8902ca2ff01dc8bf83e321b531fe49789a3264e31fc49787b71aca4c04854534b959e4cc49a5507f9ca63ec26a7cd4f20fd5166927945926e9439e9cb90e6a6eb4c749ba921925a5385e68a8e16a3df47548208d81210247ba72fca070f76397c6c94dbba082462a9a5cec72695450656792df2281462e82d91d524d14a66a2f92989f533ea49169292a4d349a48c58dba990b2b3c6424dbb9ade3eac6dd51efa8be4a6458f4feb880e3faa8a0cec721b946ee76392daa53b393c7d44fa7a7f23432948c2af02d24a4293acba724e93eae5d29274a7bb2b149ee4d6f975a35ba949d2931f55391e7238faaa6974d2c7d34fa9a5263ea2973d2e716213c8670e87111e413eee7dd929ca5db4bb43dc51538672454aa05c40d28153e667cc91baa7233e848dd4feb9fd6102c9c891411d7a1f0a7f5cfeb081647ba7f5c7b90f8610343da91410b1a3fac3e08543238a45043e087b91ab21efc3e1840d0f6a16347f592492856192c6b38db9227e1c346e88ff11a3e464c8cf92cd0f7547163de869f238a51348ec87bb250e)))) (q (q (ReplayFast.packedGroup 6 0x1cfc20685990b3631a408080f7033631d492c873320d63cac13c944098d331a4518906713e249944db939727de33dc3dc8e611de24ea489b8fa123ea3e5c0f0807727764e9c3809155281607740f69077249e47b439f8e1d081a0f9c6198c2f1cba1c042cd859924b21cac74b8f971dfa4c0ca208abb20d2328470086c9197632e48064ca19c9e1c042cd859924b21cac59e8f971dfa2c6c74c8b7d0d462c2c5c78ca099ef419c93293a70e02078403b8f9719ee31c463681d503a237fa67bc16d28154e9e932906703c201dc3df80fd07ce51746388c6d03a207546ff5265a0ce078403b944104aa0944832915507ce1efc380840d277d31a67cb859718d2419c03b81e10f463d440ec915498d34c0c9244c6d98da31a40c84d6fa73a1efa987d0671fd53d461f38f5098e331c49874d5ba0ca51728b8d06522e234228f7d14723dd34de6938e5323aa321469b4f97881a268c6c68feb20ce27c47d98f971ab6102c0f084070f2a1f043c9878f10864a1c6b787bd00ee0cd49328abb1c6e191c3a2906f212226dc50293a71ff61d8c3808cf70f7e2dfc63c9409200e390484d93b90cca3bc47cd868f0d161a34816933b26b2451c6478a310a86487486f91a721321edc910911a991f2c2c58d87bd1c9e493c59e904ea74f4a1c3ca840b1ab61034932906f140a38dc4db8ec7157635bc3de829f1fd60cd483380771c9e2c2c4d18d8d13e23ecc7cb840716362e3c3e08fe11462350c59e93a7186230dc6478f6d06064f345ce892f23c62df46c89327159e4ea48168fa3226e516465053a7967a268c6c68feb20ce27c47d98f9724ca2aec206840b1fc228c46a187451c7a1f043238d5b21aa436490292870f2a41bc5028e37136e07846b787bd066a01dc8488ec71c9e2c2c2038b1b171e210c9d383e719ee0f941f187bf16fa4ee489b914720fe46646dd8fc5283a0d2c33e86731bda199412a825119ea4394a03507f9636393c6c6906713e23ecc7cb8d43136e4ee489b914726fe32f483f8b3d1b1a419c4f88fb31f2e350c4db8e4f1636451c65e8e531b7647545ce8b9f1cb2460c97c872125aa4cec96d9299211a388c5678d6523c64c9c1808405125e40bca3250e59d323a5c0f990e4a3332e745cf91830e423bc499d9198a7733ecc9d4944327723bc29d3cec715761ef419a80771c9e2c2c7d98b1b18f25024720909b0cca3bc43458673275240b499d8acf226e4e449278fc526fe423472992db23aa34de96a8d3725f149966b78b0b0f2a2c6c3de8e4f08163fac83392550f7e3af451889f1134636347d992871ab6103414f833524ca1c0439f8e3d1a8a14e49d3892f1b224ea489b8fa10f8226dc99392e923da4dfc5be8407171e2cf4637905b173a2e7c1d692870f2a1f046ad8d6f0f7a0a7c7f5833520ce499420692550f7e1cfc3808b8f080e27c42058b0b1d7a28c44d18e3d1a8a14e49d3892f1b2226dc9938d8d1f664ea432390d5247244dc5ce8b9f23061c849ba933b1a4e394c8ea92f9198e4b52637cb3d2682349c6dd503782c640da974d45926ea40b4974909a998f3fac83389f1190a388c6b2906f140948e61189238a74f0a7c7f5833500ee07843e081f3069a4e9c9e08647198e501c86a810718de08bc78e4d6f881a356c2058feb080e1f044218d6f1fb61efc9a98fb90f82402c7f58d5b1a2a210c203840b081a3f6c6b789a30f2a2c6c943910f27562cf46c68feb20ce27c47d98f9723ea1f0468a910f1ee62814a218107240224bc6c8902d26b23e640f0908f01fa01ac76c81bf18ea51745848de9055e09348558d3d07464d6c5678e25066e2e3c87987c1077e0edc12d8d24a1e743cc94d938ca1e7419c4f88d8d1f6647d4a21892f1b2240b49ac864b27de2dfc6dd90f3249e4c845188d650a86180c8a293271a82098412e89b70ad24d5c79153538f6e4eac9e08e169fb71c047ed535b986e30cc9ad93529fb73f6c65286a528713ee659e92870f2a356c3e0900b020e480456783a31fd6419c8fa93ef1ade0cdc20689a31b1a27c47d98f970816101c58d88431d8e38dc323874520de3ee44db8a0516fe3bc4a21902d26b23e649d1807700d62c2470b93c1125e4c9c6b293212662462c59590a3065e0b249e38d46a747210c203840b081a191c7dc8b7f250e1e546ad906f140a38dc4db87451d8e1f0480583a3020e3fac8fa93ef1a2a35bc19b89a303c22c6c9d182b11aba4464954933727794e8e6c68feb20ce27c47d98f9728864804778902d26b23e6459e8acf25fe0cbc49793271aca4c8499890a316564e8c584918aa1471f0485182cd278f3fec9e3500b9fd635bc19b87c120164fe40b49291055e3cdc7d380371a1a381c11482132602099c79482d1065d4c066b782651f4f3fac83389f10f2a4fe47b98a0513464eac4978d91205a36347d9816920160abc79b8d131f4e35bc19b840d1ab6102c0f0840716361f049438f3301724c045188b3d26824e442018405159e467479689f11b1a3ecc4978d91275244dc69e87c11c4a2e3c17382d11ad2351c59593a3136e50c4584932716fe36eca2c90f29e5b0cbc32593bda40a1d14877843d0dd24ef29fcd00b1f4e1f046b787951bd23fac8338d5b1a2a0cdc20689f1134636347d9840b03c2101c58d8843250e443c70b8c9522664fe49e48d11006a4f047968acf1fde) (q (ReplayFast.packedGroup 6 0x1ef403b83351b7e0a7c79c8f691c824dbc2a88e3ca23f1f0c2a2853f206e447c6bf87baa7d74fac3324c2d985a1f048ed89c9138e056c8d5832d06564e34616832b065a0c9c325930f0f8234549058acf08163fac8ed8d2f27de4fc49558b1b080e1f0c59e81e113e24e5c8738ec7213630d411483a10616422c17e926727ee4a1c3dd8a052886385455d8dd326e23e6c81680771f464d64584925b24f1426e32581e121364a8c038929101d2443c67d8f56a71b4e3488983ef213608a418882fc9c2b084c70a5371a72e510c61a87c127de4fc495587c321ce2aec6e9874521223e6c81690271f464d64349925b26e22c2493cd18b16fe49e49a691c6985b4c3c3e08d151fd634bc0f089c9138e056c8d58c2d0f823fac69784070f86271c4e4858102b646ac11483a11fc205b40b192230f763fec7cb8e0326c20fbc9c68d2306620d1419782b105c24bd48e04fe18f820e841148feb1a5e101c3e181e1138e27242c0815b23563f847fd93e71c061eec94383ef26c232540ee8597271a348c1988345065e0ac417092f51df53f863e0840b1fd634bc20387c303c227244e3815b23561d147f086471c7a436490290d50a8a14fc81b81dd0ea6447c3dd813b1afa396c3ba877907de4e2461c4c2da1364a8c0388c2d25861eec76c8071080e1f0c0f0922322260cc41a280e9065e3d5c15893369db33b646308c6522260cc41a28f3b1eae02e419786951aba00d48145113880a100c889938d20660fbc1f08ddca5eb4ad497a87791872405437d8d2a992b04d409c8f16a6c304ec09f8f16a4173fac697920b00e201ac84d8745044a4d843e0834b06c634541e38ffd192a41a402491d304f610fc3239378a6c33fac905807121360894035834b1392271c0ad91ab27e21f049b08d15078e381c1f790691bce4e3409e9448a4471f0c0b681631ce63e5c3dd520ba416101c3e18feb261e078491189c9138e056c8d593f11dd63fac69789c9138e056c7f5825523a610fc02491d10e8a0d2c20284030f820f1c11886471f8e09ec6a490269dd71f047758d15078e08c43dd8d5d1f8e3e5c9c68331230205a49488f371db2381c69e926f1bce34c409d81351ebe0772905c40b1fd634bc20387c31dce3fec9058c211a2242dc3dd8f971ce6328c704859b24b241cc33d9204a417102c7f584070f86476c8d589c9138e056c9058feb066e47ac8d68d5ca4172aec7fd930f1a5e2c6c59e81e12446482c4f8939721ce268c9f887c128de0d8c68a8ffd0f7628148328d5d212a4b647cb944328624e7c4978e731f362c2489d93270b2e41dc518935923dd42de0f687c1216e3ff28edd1db1ff6101c3e1840b20e21aa43538e991fbd41c68ed8ffb08163fac0f090710f7640dc3a28e3ca35b0d943e05071a0e2476c7fd84070f86102c7f592231392271c2bb8f971afa501477f8ca30b3634bc66d931b0eea48143a991ad0de236bc3a28e3c9b5f36bc7cb8ef91d321edc31d939b209141c68ed8ffb080e1f0c20587bf0e7e41c43dd8f971c7a151429f8e01258941c620587bf0e7e476c7fd8feb03c240dc71e51db880e1f0c2058feb03c2476c3dd903720e24c3c7f584070f8644748ed87bb21ee4f9c84d50718f7e1cfc83850f783c24fbc9f88c35185a43dc9518c5b0f7e376c70e873f0e0233fa77cc5431df1476e88e91db0df2101c3e1840b1fd627244e3815b235639dc73187bf1a5e1a7c2058feb223a476c8d589c9138e056c73b8e630f7e101c64387c1080e1f0c0f092231392271c2bb815b27de4fc42a18d4503ba101409d813f1bce4d1470393cd1a364122643c7c10f863e5c0f092230aee4fc46d79049190e346c202840307ee0fbc1758e070f9a0cc4197864b0e8a437c6f38d31027604d48bd81dca58b4b143e187011fd64fbc9f88d7f1dfa1ef470e9283066a47f2962c2b1053e4b129cfc1e100ee0cd41f3927b230210142019291273e426a697d3ef27e234bc3de4e63880e1f0c7f5873f0e0238f420284030a8a14fc7008d7f28aa1ef4731917ea3b7101c3e1840b1fd646ac9f793f12586426c8ed869f0d521a9c3de8e9900ee191ca098d6ea3b71edc20387c31fd6476c3db834d03e61f0470183f507de0bc420191b8a3b71efc39f870123b638f477ccd451bb139de20387c31f2e3fac91189c9138e15dc158829f05c60b9416d82df0f7a39dc6bf87bf190e4b0c701909a990f12248238e03254544767f5911d080e1f0c64387010f7e05b40b187bb235627244e3815b0aee488c77c8c670ef21a7c95a8daf0f82160485384070f861a7c2448f97208d429e9518e0307de4e346918c39202a429a823c6f9208d4e7e10a939f058d3be69f793f10f7a01dca094c87880e1f0c0b187bb1f2e05b47f589c9138e056c8d58c871df2483c3de8e1d00ee0cd49ef8f3f1912426c8b1831d2719447620387c302c61eec7cb816d081644743db81f3080e1f0c7f589c9138e056c8d587010f821efc961909b1c060fbc17892f52719447677f86a90d4e3a643a28e3c9df7165c7cb8efa9bb307846ec52d3a61e27c4497913b205a31fc9694f8da5a6493c9c58f8c98bf3cfc6228c5f22394d960f093651e6539ae3d18e6aa4cb1d54323872ea63b4c747b353a7a74e49943dc840d19ee04c49ce864b288133de833926519ee1ee47cb81e100ee4e9c38091552816) (ReplayFast.packedGroup 6 0x40b492a8ebd0f7e1ef41f38feb00ee3dd45678abb0e8a191c846924f28a24fdc6da8eb118f1390675e87bf24aa3faa7f1d06713e13d764d18d8b1cda3d72a06c7b703e6503289ac7bf143644540bb91349eeb101c7f58ebd0f7e3dd49ed87450f7a3f8c10a8e41157601dc1f383351e7e49d459e840d16fe268c6c68c231bea1ee44db939722924c3c4f88c2d03c2356c8c390651de245c46ed837306f2317c8de934f2752344c79b8f5b1bae34647cd8a31226e451c6bb8a0525621d1477c8647200212e48e552b18f6e24bc99393751aca44e494e945f1c46191c958945127ee38ac8774d778f8204440ce8d769beb308c7ba8feb1d7a1efc9ed87451fc6390493a87bd07ce01dc19a906703c2356c8c390651bea317c25c86470cc1308e7f58f750f7a0cd46108c2323013dd614f87bca4f7078493d50fba1f64ea47ba918aa4eb3af43df8feb0f7a0a9c93a51fb9fd6078475e87bf0f7a01dc93d812d23f644ca75ecebd080e4c0c39f840d1c793af620687c1080e3af474593030e7e49943dc8c850f763e5c0b6920f0f7a3fac19a80771e063da47a881310c8e43540e8833503c21ee49878077080a100c7f68e311d6a31b46df8c41187d3a2e32387bd080e14fc2a28e8b1c02393c93287b9261e27c475e8a31272e26dc4d18d8d185a3bc47d093a9226e1cfc9818c850f7628148168feb1df224bc993945923da2c2c58d937f056235940f0813103ba079c74b8b3d00ee481483587c1171e33bc67a9225220e101c75e9225171e1f043de8e4f24ca4c3c4f88a31272e26dc4d18d8d185a3bc47d093a9226e47b47f58403080a0cd459e8b0b0602463c8868feb03c201dc6cb837d244d365e6cb87c2a21b44345be8c6ea20f441c5be8c9f1bb6438c6938d371b76352c7114cef8a8a0ac43dc8ef90f6e0cd40988f9703c24c3c03b93031d3233bc7048cd1090638747b48ec31dea45546df916926c948965c787c10f7a393c932930f13e228c49cb89b7134636346168ef11f424ea489b91ed1fd6100c2028335167a078403b8407161648947778f6906fa0c045be918f18df31bc6768dba9d1749943dc930f13e2101c75e8a31272e26dc4d18d8d185a3bc47d093a9226e1cfc9818c850f7628148168feb1df224bc993945923da078409881dd03ce100c20287bd066a2cf42a2853f1f2e01dc5858d7d1d16490c8018e0919b648143e08b8f1c9e4a2414f8e411f5e0df47b48ca90cf62df41808b1b1a4e463c6dd4c859fd607840b181ed081a38f409881dca4cb101c981873f0a72499261fcc3f190943ee7d08ec71f454a7658587bd0f822e3c712929c99574c846168d649f131edc49890d31f113cce0358f329ebb40b4a2c506f880e41bc3e14c5f98be3d72654cca9195643ec3e150ab985242aa911c16b244531be6378feaa53b101c94e5243a486500c3e15311a62234fa8b8d06722e13d461ee8f50990b078405c527ba0ce49ea9c9cf97272546f683391bc9e6f05a479b4ed79dae32127b3d30f1ecd364e6c98e5e991b372c646531d93e24c72646cc8d28a94bb632387451c4d361e7cb8d87272545269879148a72f4c3c4f89396a0cf419c7f54f7f8f86167c7bf50e3a1c61f0a74dce9b0f854e769ce87c29cd739ac3e14efb9df61f0a7a8cf510f8533be67787c29f2f3e5c3e14dd39ba61f0a99bd3370f8550fea1f87c2a5634ac43e14ebd9d7a1f0a954d2a90f853e467c887c2a5134a243e14eef9dde1f0aa02d4050f854ff69fe87c2a7034e043e15325a64a1f0a99ed33d0f85323664687c2a44b48943e14f699ed21f0a6c3cd870f853ebe7d787c29c4f389c3e15073a0e61f0a71bce370f85380670087c29c1338243e150e58e161f0a8f9c75f0f854f4e3ba87c29d271de43e153bf8eca1f0aa20c5990f85400e2cd87c2a6071c043e14c9b8e1a1f0a97fcd5d25fd44d61f39134a69f45549a74d978f7e1c047f5873f03c2365a7fbc5391fed317e8aa8c5ea3f7368c93a4fc19f8247ea8e6d1cd0f854e7609781312739438e74d87bd00ee078498782b121c6103420587010e7e38f40988c9b0806101474d87bd066a01dc0f082b12606400ca20864704ee4efc749867d0ce64f4c7208cf523e6439497650e38f7e3f8c883945d07ce356c10a816303aa064412a90e30f7631949d38d0ca7a74f4c9f553a788164e9a801d3032006492420593a69ab707843de92751ab53a6e74d840d08161a7c7f5906713e22cf420386a50d460ac46668ee71ff61c046a8870d0f7e194c3e08ec725223a646f08745086e46fc6e99453205641ac3a9902728d24ea458490990ce61a2c346919121ce40b450283f720dd439e55d8feb20ce27c48738f9b159e3e8c3e087bf1c4a2e3c5bf8b1b26b23f149498dbb249e39a48b98a31243a38fa7bdce970c06501a948c7c11a22078419b8e1702d201ac9488f7b212a3a646f087b7200a41ac7998c452132417c13282e9065d3b9e203840d199a2144352840b0d4633bc32990ee999b3a6c206840b0f761f041fb906e9d3710342058de30f714b2e688918120d2342437592cb1c823a6a677cf971c123c0a84ac06b2129510e9cb93a928864c44a2893f719de246a729ce53199930b62068c2d1dce1ee2616c40b080e1f0c61687bf0e021cfc7f593ef27e2272479c84070f861efc380873f1fd6078488f8e3c9e73))) (q (q (ReplayFast.packedGroup 6 0x46867f5840b0f76468474d840d1afe2dfc3df92ff0c8e2aec83389f1185a3e5c502902b0e8a38dc6e989b72292510c8168f9b287e28c489b9147237e3be40b69405244641549cc891b19f64dec99b91910d6a33849278b2d197a424c73689a325154e667f592ff1576102c71b914920ce27c48d08a0528863e6ca1f8a31226e451c763840d0f76374c61689b7237e3be40b68f971d364154987939926ea44e449890d30e8a516ca2f922d2752268c6bf87bf20562dfca0692d91d0e4b9c7d28fb11b0233847e04e6d9fd62aeca2f8745081a07cca068e6d19c24b0c76b91bb1a1a3ec47018d8105e23f0490d93469cdb10347298fb11b022cf48ea530f9d2615143dd8f971d36473495a8abb1c6e452483389f1140a510c7cd9137228e374c81689b70e8a40ac6bf8b7f0f7e191c616848319c22cf480a9051165a268c9878e6d209e424c6b28b1b20b6411c6c0919123aa388c9ee50158f763e5c346868f202a3d8468386fb1e0146fe97f840b1c6e419c4f891a1140a50fc51887bb081a374c81689b70e8a40ac32392ed237e3e4471e87531d9e493c9c093490f7638244d1904aa6934d244d187451d36419c6168a050f7639b4945933712354e067f5840d25fe1eec20591a11ba650fc5188c2d20ce27c49ba8a051aca1d147c892ed1d3635fc3df864703c2388c9a4816d1c12344421b9027270219c45848fff00ee0f9c19a945d1bb639f49718559095a3112767c7bb143628742ea8ecea6934bfc20591a1287e28c420687bb1d363e5c82a93810e8a33829c0cabb2292419c4f88a0528863e6c89b91471d8e44e4a2f922d0f763a6c6bf8b7f0f7e46ec7d88d81167a4752a1fcfeb25fe102c71b91491576419c4f891a1140a510c7cd87bb1d3610346bf87bf0f8234546e9902d136e1d148158b7f0c8e07cc6168f971bbe076c9c9854303b250fc77d8b3d256a268c7fd91bf21be1d4c670840527024d248a3834d212a3b3c6558cbd1c8e416c6c091d51f4a403c0258231202241a48c092cb286e386c13d8fc727fa34c464c8d4d22a53b3e3dd8ecf1a06414a9c0d3271cda4e044984ce19fd6078458491cf0d7a3382987c745140a1eec927930f28a24fdc9aa4ce1a846338297fcfeb23423a6c3dd840d1afe1efc9e092ff1a2a1f0297fcfeb066e4bfc12490649b6b3fac6da902724523f5c84850659fd6419484a8d08a3433fac7ba8d6b0f7945c6339840b1bc13a6e2058e9b1ee939cea1e8c9b1ce539f67f581e100ee39f410791709d034b9c7e08e8116115036a068feaa7034e0448d53dda8be46ee8dd93dd23423e927bfc4071efd389e2038e26a5db101c976543f880e50fa87dc40721f54c962039324a87b101ca1e4c9b880e326a872c40721c932362038c8c9b0f101c6c34e37880e38da74dc4071d354e76203939c9df7101c77d51cd880e47327cbc4071f2d374e2038dd2a66f101c99b518b880e462a949c4072525413e203904ea253101c8944d81880e3602934c40724d14aa620392a89f23101c7c852b5880e4ad29c9c407272550162039404a7fb101c9fe5381880e4e028e3c407238d4cf6203933ca637101c98d4d7f880e35fa82ac40720a935f62038d7ca0e7101c83951c1880e47027bcc4071ef21f0a739c4071ce5386e2038e1b0f8538262038e08a81f101ca0751f3880e47ca9e9c40727a53a4e2038e92a77f101c9df5441880e51026efc4071bbd400e2039002a3af101c8eb4eff880e3bfa7d4cfa91c9d480e8ea8fa59f4a480c3de53a99d8e4372797d2bf1f663cbc9d4530fa61e27c47ae528b926227c49938d651c464a2ca2893f719a531fe50289f118fe24bc3db8e232716516a702cb0b1c0a1ae46704ff5a2663fd2849ccbd212548b686e8fa89c8f391c91690929c9f2c2c3de8e4f21253dd67ba840d080e1d1432387bd1fd60cd475e87bf0f724c3c1f380771d6207840b181ed28ba40dc6ed8e3d1ff647ec9878dd727ce39128fdcdc123f6344c1548cdf281e317c84487b69eeb10346f14eb1881a378c5028eb112361eec83389f11d7a1efc7f58f75159e26dc6c692551b1a268c758891b136e39b45028d8b081a1eec83389f1205a3fac3de8077080e3e5c7ba8acf1d7a1efc518927b0a8630b40f08abb1aca1d143238f471cd6386484687c11ff6326c83593211f120cd48c391151a7631147038eb71a9949567ae908d24aa2aea6c6cf75134636345028d931d62246c6c5925d2392103483389f1205a26dc7368f671f322b3c75e8b7f0f7e49ec55d8ec724b64a7293dc7bd1fd63af43df807724f63ac49ed91171b454a7659e929c9d633ac47f189a31b1a28146c98ebd0f7e3fac6168ef120ce30b475889a31b1a1eec7f18fb3140a364c2038f75159e103475e8b7f0f7e28c4720854327022aec4988ec71bc636444db8b3d275240b49938f9b263a3e7c92d929c9de349544d18d8d1f663dd4567840d1d7a2dfc3df8abb1d8e378c6a189b71f463bc49d4913724b62cf494e4eb18f763f8c50284071eea2b3c2068ebd0f7e268c7f587bd1d6228c42a185e5270230b483381e10f6e24c46c8807707ce40b47208abb0e8a191c6f1843d1e8e38646eb9383211a1f043dc89b71ff641ac6ed81f3264e49d40c98d6520ca075c990804522de457c89a4eb1881a3ac46f189b69d63281475e87bf134636347f58c2d1de2) (ReplayFast.packedGroup 6 0x28c489b8fc51c8e416c4db87b72552246c969900f1f4a47546c0540fa81e372c48d92d3201e480c6c0540fa81e43b268acfeb08163dd43dd8f971d3651048e091d70f7e1f0468a8e1d23a235749a04e1d9fd6102c7ba87bb1f2e3a6ca2091c123ae1f0470e9067081a3bfc7fd922f167a1efc68a8de916fe27c48d0892f257e3ecc3db8a05159e4cdc48d8f2f134636447698f8d1fd646843db87bb1f2e3a6ca208eff08163dd499b833703c2361c2a18c9b1a26120c77993c899373fac3dd8f971d36510477f8c9b21ca46843db81e119b634ec68891cc9f1b28c489b8f8d27224cc478392df18fe38dc4db4d11887e34447994d8196fe1efc2068d80a1db102c7ba94410f763e5c8764f938816191c8d087b71f263fac74d91a10f6e102c3dd8d870c061d1432394411eea07847cb84831efe338c7798db49f273e4c9fe4e73881651047ba87bb1f2e39cc2058f750f763e5ca2090e521d939ce7398c9b21d939ce20586470e8a3dd48d087b70f7639cc2418d0b1d3210dc84192ec9ce751042058f7523421edc739891b1ef24aca739cfeb1ce628c483389f1140a46844978f2f226e102c55d8e37136e4b4c89c840d157628148d0892f257e364c5188d4320ce27c43db8f2f226e451c763840b0c8e3dd43dd8f971d3651048e091d716fe1efc74992b5202a2cf4828930f165a37848c5867b0cfa1b3c58d4e73a882102c7ba91a10f6e3a6c3dd8f97287a39cc9c990e51f26386433f867d18a551063dd840b1eea3a6c7cb94410f7e10348e354418f823fac8d087b70f7651049df8d17081a102c7ba8b3d1d8e3a6c6bf8e09055630ac6108ed11bbe28c4801906713e224bc95f8fb3185a28146f483631576374c6f192b30e8a4b2c81691c9136e246c5679391226e4c4494953bf881a1eec610840b1da22c6c9df8ff70f721f0468a8d091a2238246ef90672882400c66d8f751d36435c51889f1234224bc95f8fb3136e44ec6be8ec70e8a188c839866d0cf62b3c9c889a3264e4dd47f581e11612473ca11866aa6eb2cf483389f1234224bc95f8fb3239244dc616937526621f047128b8f0f763dd474d8d7f16fe281487d90dd21024b7a7fbc7bb2882400c66d8ff6a77f1eeca20900319b64efca0787c11a22342468a87b90eaa1d1499e4c218f82102c71b8feb1da2102c3dd8f751d361ee42068d7f200630848728e99281e3fec6ef8a3120ce27c48d0892f257e3ecc4db913b239244dc5bf8ec71f420abca2087b7140a336c99b891b25a647b43a292ed086e437c59e909921563fac3399341204d42ae567933125262aec7838c7f25bd30867f589b70f723b1c7688e2518420abc8558d3d18523fac2058f750f76103474d8d7d27a63e5c98d91a10f6e51048018cdb240a1d443a99261171e377c518906713e224bc95f8fb32276472489b8fa1185a268c993937523da35fc5bf8a050e8a43bc86c9073213a3dec33b86790cf6383474a8acf123642c49988c7f28a2450496f8fbb1f52394c7408fb124d13b463dd90032882102c7ba840d1da2496487890ee9da310347688e27055e1eec2058f751d3635fc3df87c12006503c6888e171c6e1ee2768cfeb08161eec7ba8e9b081a35fc5bf87bf1c4e0a7c5848b3d1da2377c518900320ce27c48d0892f257e3ecc5028d930f6e30b455d8d430f822e3c712932523e6503c6888d5d1a2a1ee44da8fd1225240b48e4891b226e4c448a38cbd2126416c93491d51f4a31fc94c5325881a1eec8019441081649647ba932521dd389e2068feb1c4e4d043dd90032882102c92c8f75264a38243a28e99086e45c48134e279fd6102c3dd8f751d362cf42068d7f16fe1efca20900319b646843db86f9159e12246ef8a3120ce27c449792bf1f663e5c50287c1171e389476393251c12389c2028403081a37947f583370f76102c7ba93251c1234443e08e9b1afe1efca20900319b646843db8e1721de32348558ffb1b8a0bbc178919d1a8d37966f287b89c4f37944db9443227644dc3a28c8d1d3210dc713891b204e4b4c33686cf1c0a2aec9c8925b211a4372702ce05161143767ba90dd245a4b6c82d8fa525fd3c1e7f587c11a2a37a419b81e11e0e3fac19b87c11c4a2e3c7ba8c311d8e084c86e922d20b649a48ea8fa525b62c2403b83e71dc946867f591a11eea35ac3de51a1a34237943dc51a1a3423a6c3dd840d1afe1efc07e8c3727263bec3e08ffb1c3a0e8c2a18f1f0e8e191c86f9098986f1eec74d840d1afe30dc8a4804b08161efc0f991a122123fac0b49094a2131f041d181071c6e44247fa8c951e2530de7f58c3702d2425261bcfeb20ce102c8d087bb1d3610346bf87bf01fa07cc61b81e11f2e501c7f58acf20ce102c51891a10f763a6c2068d7f0f7e03f45bf8a0513e247d46c48d1d1f2e376420687bb1d3635fc612840b23421efc0988de120d61f041d181071ffa379a6eccdd902da50148e087c11c3a0e8c0838e391e3e4e1c9e88f21157640ac6e9874719022c2480c86471d8e350c73a902d1e2e246c7d1944326b2493c86f930f26d23f1480790931c463e949a38fc0a80f44cc6ec940702da501420193c1008a47043e08e1d07463c7c9c38e1b02aa31c47c18077077a35d483d4c95845a0d8c64a5149878e1f02799cf331a114bfe8ea9268a34346843dc840b1c6d3f067e08fb11b01)) (q (ReplayFast.packedGroup 3 0x1d54a1e840b1c313b1e7f58ec7081650f43e083f720dd3fae2058feb1c6e1ee27f5cec71fd60784205840d206e37847f58ec71ee607b46e09133081a4c7c42787c106c61efc7f58ec703da4e746e04ec79d8e3454739840b1eea1eec7cb8e9b288247043a28ce09d8f102c71b87b89ce7102c7398e370f7139ce68a8feb1ce62cf47638acf1576102c7ba87bb1f2e3a6ca2091c123ae2dfc50291a1125e4afc6c987b720ce27c471b89b728863e6c7d18f93146244dc7e28e4720b6503c7f58e73167a102c7ba87bb1f2e3a6ca2091c123ae2dfc5678ec7140a468449792bf1b262aec83389f11c6e510c7cd8fa31f26) (ReplayFast.packedGroup 0 0x7638feb0f72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400400a000000020000000000008000000088000000820100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400400a000000020000000000008000000088000000820100004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400400a000000020000000000008000000088000000820100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 59, 87, 91, 123, 173, 205, 207, 218, 230, 235] 0x8400400a000000020000000000008000000088000000820100004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
