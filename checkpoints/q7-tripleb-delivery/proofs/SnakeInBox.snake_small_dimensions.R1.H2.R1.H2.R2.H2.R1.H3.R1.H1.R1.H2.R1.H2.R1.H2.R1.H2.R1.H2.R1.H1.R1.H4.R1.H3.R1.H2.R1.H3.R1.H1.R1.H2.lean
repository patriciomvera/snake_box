import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc157b2f4)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xf75e725a)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdd5b3364)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x1578fe))) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x134838)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x122894)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x150870))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x103e00260)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe7dc838e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x11a62d26e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc8589310)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xfedf625e)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe35bf24e)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x124898)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x109e0c416)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb8569236)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x12263d272)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2744d81d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc4d82302)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc548a7) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe05b9370)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x11161b434)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x123896)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x106e06262)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x12a824)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0xb4561234)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x11e635270)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1be2844f81f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121812)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x19224444809) (leaf 0x1308b0)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722c454889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xe5dc4250)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1a233c668cb)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x116e2626c)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c62ac51883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdb5af24a)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1558fa))) (.fork (.fork (leaf 0x16224447889) (leaf 0x10ce12266)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744d895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc357f23c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xf95eb25a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2b452825) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdf5b736c)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45a899) (leaf 0x2b3))) (.fork (.fork (leaf 0x13625c49883) (leaf 0x110619430)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e891) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c336)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1422741081d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x105603262)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe9dcc252)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xffdf825e)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe45c124e)) (leaf 0x1de37c678cb))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14e29451883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd95ab248)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ae0e41a)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0xba56d236)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x13a8c4)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457831) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf225c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12789e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de39c578a7)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1358ba)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1528f4))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xeddd4254)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xde17c27847) (leaf 0xb6565234)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x139842)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x102dfe260)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdc5b1360)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a224446889) (leaf 0x10de14266)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xf55e3258)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744d81d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11e88c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xf85e925a)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144681286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xdedb624c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc5a839) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x13625449883) (leaf 0x10fe18268)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd159b244)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722d459895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x19626c45883) (leaf 0x131832)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1298a2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x120890)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xff5f725e)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe3dc024e)) (leaf 0x1de33c658c7))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844e821) (leaf 0x13e675282))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd85a9248)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d418)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc578ab) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf05d9256)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0xb956b236)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x12363f272)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11f88e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf03de)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x2bf))) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd4da2246)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x132834)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xecdd2254)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5563234)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcd593242)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19226444809) (leaf 0x1025fd260)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22e454889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba36c6a8d3)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x11762744c)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb035e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x14224446889) (leaf 0x10d613266)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c460881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xf45e1258)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744d88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc3d802fe)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xfadee25c)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xdfdb836e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x110e1a432)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd2d9e33a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xda19416825)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x105e04406)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc5588f) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xeadce252)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1388c0)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x19222424809)) (.fork (leaf 0x1762d459893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x13224444809) (leaf 0x1005f93f0)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x1458da))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x128820)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c678c7)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x13683c)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c629c51883) (leaf 0x142854))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12581a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c440871)) (.fork (leaf 0x16e29c4b837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1338b6)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc78881)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xf25dd256)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xbc5712e0)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x125643274)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2544681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758730c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc48831) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe24e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17e2ec578ab)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2c45788f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xee5d53a8)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x15623445883) (leaf 0x1035ff260)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdcdb2362)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a228448889) (leaf 0x10e615266)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12d82a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc05792f0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11e80c)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x5a034)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xf7de825a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x143856))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12681c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x12e25449883) (leaf 0x1348b8)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd0d9a244)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x103e003fe)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x129822)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xb0d5a2b2)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x120810)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe35bf37c)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x114621440)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227448821) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd7da8248)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xea1942a845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x10a60d264)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x149862))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb8d6a236)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x122e3e272)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11f80e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf025c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe0dba24c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x111e1c268)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd45a1246)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722d452895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x107607262)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x108a0f) (leaf 0x12a8a4)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb4d62234)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x121892)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x15226444809) (leaf 0x101dfc260)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22c454889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe65c5250)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x11762726c)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c62cc51883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdbdb024a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a224447889) (leaf 0x10ce12422)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0xbdd742e6)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc357f2fc)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x12e8ac)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xdfdb824c)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45a839) (leaf 0x2b5))) (.fork (.fork (leaf 0x16625c49883) (leaf 0x110e1a268)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd259d338)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc52895) (leaf 0x151872))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x105e04262)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xea5cd252)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xb2d5e2ba)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x138840)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcad8e240)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x15222414809)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xe45c1380)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1be35c678c7)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x115623444)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd9dac248)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20238440861)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x133836)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023fc7e881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbbd702de)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x124e42274)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc758723e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe25bd24e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc568ab)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x11361f26a)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844e899) (leaf 0x141852))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xd5da4346)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x10960b264)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xee5d5254)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb6d66234)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1398c2)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 6 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x13623445883) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe75c7250)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc6d8d3)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdcdb224a)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x16228448889) (leaf 0x10de14426)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xf5de4258)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0xbfd782ee)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x128649276)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba15422815) (leaf 0xc2d7e23c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x5d03a)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xf8dea25a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdf5b724c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a8a9) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a625449883) (leaf 0x110619268)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e899) (leaf 0x140850))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe95cb252)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x11be3026e)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc9d8c240)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722a453889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe3dc037e)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba354668c5)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd8daa248)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc53837) (leaf 0x154878))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x10ae0e264)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf0dda256)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0xb9d6c236)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x13a844)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc658523e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12781e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x63e))) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x13583a)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd55a3246)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2d452895) (leaf 0x152874))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1328b4)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc5382f) (leaf 0x148860))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xed5d3254)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5d64234)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(finish h)⟩⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcdd94242)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1025fd3f8)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x117e2826c)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b124a)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15687c))) (.fork (.fork (leaf 0x16224446889) (leaf 0x10d613424)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x20238460881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xf4de2258)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d88a)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a26c4681d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc4581300)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xfb5ef25c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe05b924c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d454839) (leaf 0x2b9))) (.fork (.fork (leaf 0x16626c49883) (leaf 0x11161b268)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e821) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x123816)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x106605262)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2c4578ab) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x11a804)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcbd9031e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x15224444809) (leaf 0x130830)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1288a0)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1368bc)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1662ac51883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12589a)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15587a))) (.fork (.fork (leaf 0x14224447889) (leaf 0x10c611266)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc70881)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12c828)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbcd722e2)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x125643484)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744681d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc7d8830e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c457831) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x20220438861) (leaf 0xfe5f525e)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x148689510))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124818)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x153876))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c264)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb7d68236)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122814)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728e3)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x1378be)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdd5b324a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x10e615428)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x12d8aa)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2414184890c9e9707cc0f88eac9e93361c6cb4efd9dfa2f927a3cefd17c53d1677e8be09e873bf45ef4f419dfa2f7276aced515f53cfe76a8af89e7b3b5457b4f3b9daa2bd279cced515e53b867708aec9e6f3b845754f359dc22ba2799cee115cd3cc67708ae49da73b4c5674f2f9da62b32796ced315953cae7698ac89e533b4c5634f279dee2afa792cedf14d13c8e76f8a669e433b7c5324f1f9dbe298a78eceeb148d3b967728a369e373b9451a4ee79dce28a276dcee7144d3bc650c8ef11db6282a78ccef1140d3c5e47e81c89e2b227c1d485649e272434460864710093c4646088849e1f08e41134f0d8a0625f42804f0b87ee238c2e64f09858a0b444868f0789261402782c45508ae2472781c62b102e197a780ceb707421bcc1ca4eff8152240277ecbd91d762f6a77dc57d0afe16042c18eb30dc21b8c48e4ef980aa013a76bca3f14823b461d589029da72b0c75c8ac49dc32b845718edd893e128448280d512193b66568894f15a53b565778ec115e13b8e1f6807f120d3bd65578aad12922a0a777ca9701262a6277bcef715522a5c54c8ee91dee3bb476f8aa91dde29645348a7b1dee3b7c7758aa91dde2aac5478a91150629dc5338ef514ad3ba6536894714dd3bbe54c8a97149e24ec5284ef79dee3bbc76f8a6b1dda29747748a4d1dca28f47718ed51db23b747708ed31da236546c989cc9da33b444ed4ed39da627a2770cee113e53b7676e8a009db33b645084ed59daa2882771cee3145d3bbe76f8eed1dd63b947738a7f150229b45378a6914b2296c5278a51149228dc5148eef1db63b5c5048a0b140a27e46fd89f69ddf28645098a1501323bba77bcedf1dda3bac5498a9515063bcc53d8a6914b63bd65238a3f126e2902779ca8314da25045374ef19de227d475a89f69de33b5c4fc4eef8866240276fca5f1d7e2982776ceeb1dd2292a775ceeb1dda3b7c76d8ed71436287450a8a09141628144fc8df913ed3bb67738a2a9dd73b9451c4ee99dd23b9c7718a2c9dd33b9451d4ee794463af45124ee594623adc5194ee39daa3b7c50f4ed59db23b545074ed99dba3b644ff4edd9dc23b744f84ee19dc23b8c6c98d9113953b8e76889d89dc33b4c4f34edf9daa3b6c5064ed59db23b544fe4ed99dba3b644f74edd9dba3b7c6c88d8f13913b7e76889d69dbb3b4c4f24edb9daa3b5c4fd4ed59db23b544f64ed99db23b6c6c78d8d138d3b6e76889d49db33b4c4f14ed79daa27ac76b8ed91b1636244e14ed99da2274276bced313bd3b5676a8ed71b1a362c4e24ed79da2274a76ac9e11da723f44ee4ed191f2273a767c00912e6002a766c00912e2002a765c00912de002a764c00912da002a763c00912d6002a762c00912c2002a761c005125a001a760c0051256001a75fc0051252001a75ec005124e001a75dc001124a000a75cc0011246000a75bc0011242000a75ac001123e000a759c8ff11f62462758c8fd11f2245a757c8fb11fe2452756c8f911fa244a755c00b11ee0022754c00b11ea0022753c00b11e60022752c00b11e20022751c00b11de0022750c00b11da002274fc00b11d6002274ec8e700153a6e469800a9d33217c0054e9790ba002a74ac85b00153a4e42c800a9d231ecc0054e8f8f62002a746c7af00153a2e32e80069d13196c0034e878cb2001a742c657000d3a0e32a80069d03194c0034e7f8ca2001a73ec64f000d39ee32680069cf3192c0034e778c32000a73ac617000539ce30a80029ce3184c0014e6f8c22000a736c60f000539ae30680029cd3182c0014e678c12000a732c6050015398e301800a9cc318040054e5f896a001a72ec4b3000d396e25880069cb312bc0034e57895a001a72ac4ab000d394e25480069ca3129c0034e4f894a001a726c4a3000d392e23980029c9311c40014e4788de000a722c46d0005390e23580029c8311a40014e3f87aa001a71ec3d3000d38ee1e880069c730f3c0034e37879a001a71ac3cb000d38ce1e480069c630f1c0034e2f878a001a716c3c3000d38ae1c980029c530e440014e27871e000a712c38d0005388e1c580029c430e240014e1f870e000a70ec3850005386e1c180029c330dfc0034e1786fa001a70ac37b000d384e1bc80069c230ddc0034e0f86ea001a706c373000d382e1b880069c130dbc0034e0786da001a702c3450005380e1a180029c030d040014dff867e000a6fec33d000537ee19d80029bf30ce40014df7800e0cdc0024df5800e0cd40024df3800e0ccc0024df1800e0cc40024def800e0cbc0024ded800e0cb40024deb80060cac0004de980060ca40004de780060c9c0004de580060c940004de380060c8c0004de180060c840004ddf80120c7c0054ddd80120c740054ddb862e00226ecc3150011375e18880089bab0b540044dd384b600226e8c1cf0009373e0e680049b9b06ac0004dcb835200026e4c1a50011371e06c80049b8b035c0024dc3818a00026e0c0c3000136fe03180049b7b01840024dbb809a00026dcc04b000136de02480009b6b01140024db3808600126d8c025000136be0028023000d36b60028021000d36ae002801f000d36a6002801d000d369e002801b000d36960028019000d368e00080170005368600080150005367e00080130005367600080110005366e000800f00053666000800d0005) (ReplayFast.packedGroup 6 0x447e76b8a44a23b440c52a511b94260dac50a511997963b145e65117980a3b0c6035115a22a240466582571999445666587ad1999444e889890b1a5e210469651139a5a421c6974ffb9ff635648598d569ff7242c7fd8d592176355a7fdcffb12213c766bb8ecd1af144466bf8ecf1b013c967918a7d1e4a440c7768a589e473c8c8888ed71e3944468818a56a21f2bf457f80eb121d44365fb864917f1442e0aa8904a213240c44e9107890e156a882c905093a17b42bb5103949e3e7c5285101955a2abc87fc46308ba3aca87ecc4118a631546238c491876259461950fb920a12742f68fa6a1f319a43c1834d0d2d43de75f8eb0a1eb06dc13550f38f060d543338696a1e3244444e8527111943be316871aa1db18a434f50eb8d321a7c1a98e791d6543a63c487851239439e2c0857f1ef5439675d81b50359438e1d18564a1c3158448150df9052203a86ec6d11d65436e1ed834b068d436676e8f9f0ada055286bc901216243561ec83db1d5d434e481889f0ab9434668882891a2538664818e191d66395472d855ca19f13f48628e191d65433686185891f91432e3888908a193156448150c7826a246a862c4f91c9e13f2861c58d0b223dea860c5fb092e13e285fcb811706165448150bd921e0b1415150bb85ea42cc48550b985c6244285bc5f3087142d67268e5509f542ce4588902a163240421e909b215f112475950ad80fa08a2855c6470e8942a648782b701c60a6a853c06b1201429648582af04c1428e14182851d61428615482b51235427e3d68900a13b2424317877b0de2226c84c509b920210f47178438a1331c4c484509785e60ba284ac7e31215424e3a28fb70e75424622f84611239423e40c88151026205c7598459211b116c48e508b9a22206c6894e8f9cca3a3c48e50898a2e2472843c2b1121d42160658fbca1070a6c487508192160a140658266a0ff241c0cd80dd02f141f63c9879f123941ee5c08169170541e61cf84229f4b1c247d250778cce3aba83ac82520e7207c48e506d920e176c8364ffb9aae35647fd88a1121141c624e890ca0df1d643aa8eb2a0db241c25d83dd0be63f82835c81d10462472834cfcf1109419e59a8b4aa0cb0ecc2ba506392f6110a830c9030752242282fc6291d654176460870120b7191482cc745130e1cfa82bc0ad1201415648384bb0b95414e48782c52079414638d8908a09f191c4278fb2a09b243c825c2c7207941267358e730d2d3f0e3a289890e853ee67dc8fc30841411e71d8e37084141160bb8906a08720244d6880ca08312fc23e8474a07f0a644874f09859e3c2281ec299121d40ee7168e35087d40e66a08ec91a8540de4ad81769f6f38cc7db50358c8a2012819cd111a2620a44158eb2a06324040d080aea05f02bc480502d9d6618a438d502b8f3a3e22814c901127202a2813c889134a223a812c22912ce08927cfcf9f077e2402811cc6918fd408666b8ec719b1405e6b19016a03f18bc485501d92d20b9280dc5791209406616981ca9fe33fc46b650179fe235aa80ac81510262472809c4b909323e4a808c8bb116a2472807c2f305cd4036405890ca01710fc4bc8440a01324140a290091205401e0df9006a01315fc2bc50078c66242a802c90d100e27044054fb99c723ee47594ff591823fd27f2cfe51209400e1ec83949f733ee47438694a00314ac23a4fe391963f8a7dcce391f713ffe284850d12393ff668882871a253fee6ab82fd1ab13fe642b82989fef1af44be86ba9feb191c39d4ff38d2e26c434a4ff19ace3b2c6b44fef893a20127efcfdf12013fb6162890c9fd724041b48fdc9fd319dc34286b69fcf150c2a08eae9fcb230c7f1c49d0add3f3e3818fce9fc317144d285ca9fbf10e44c5843a9fbb24042f983dd08713f6e29f853d1d5d3f661f284229faf38a47574fd5850e3ef27e9c4971d5d3f4648381391f553eee3c18fba9f9f1c047574fcd9c76395c7594fcb89f2266c27d4fc98d861b1448e4fc78846262c2104fc59c7a3aca7e1ce3d1ef63acc74186949f8322dc45e891c9f7f19043594fbd84ca258c1334fbb8f161e4448481eb044d3ee67418eb29f6f3a2c7594fb59702058c5c14fb38d6a26c43594fb18c5e226c3f14faf82f2241a7b3cf6712113eb64868f7d1e253eae0ba89069f5339cc7574fa7920a14ec461856e9f4b1c1c7574fa38a7624427d0cecb06253e7e02f83c112093e763c183eb08453e6e7598f7b0c761aea6e2c90b04c209a46e282831d613e6616382c909f13e5e39d8e7d0e813e5648288c50add3e4e75c853308f611d27c8c9110a663e3e44f88869f1b126427c4f8b8c8a1cea7c4c743135e1d027c3c8c10dd21cea7c2c9090f1222b447286810e2226cc3894f838b0e3dea7c0c6b7135a1aea7bfc911111a26ec4444f7d8f821f0c7574f7b8d8e1b047594f7983de07ac39d8f77918224427bace771d5e1f0c3dd891112160bcc1704f7386a61b1c34d4f7186120b7a7b7c30b11a224127b2c7491ec93db63be877712393dae12082271ed307d40fb8eac9ecf3d5438b8f658e9a3aca7b1c4fd1ebe243416482a29ec312643e184749ebf140c4cc84fc9ebb02c40598eb09eb722cc44f82e49eb31b9c3758eae9eaf095c3a487449eab24243898e830e2d3d4e17b855a9ea33c3c7a7c1ed03d23ab27a6c4970932)) (q (ReplayFast.packedGroup 6 0x444478e8d7ca22344446c24f499e92444c78e8d7aa22744446c15039a07234fc8898d34a07340e46a4511ba23634f48898d32a23740e46a34f199e3234ec8898d309e3340e46a24edb9db6445466a4edba042338278dcf1b222a334a78dd02119bd3b5e76b9115199d3b5e8108cda9e573cac76b910d18053b5e88b8c109e57304c60e4f339e663cac8868c009e57445c6074f339826306a79acf351e6644345ff4f33a22e303279acc1318313cf679e8f35221a2ff279ad11718153cf66098c169dfb3bf479e914d17913cf688c8bd69e8f3d1c79e914d178d3cf688c8bd49e8b3d1479e914d17893cf688c8bd29e873d0c79e914d17853cf688c8bd09e773cec79e8f2d15b23cd279dd10f1609440e8818f3b1e663cac56b5103a21e2c0a78fcf1f22063b5c78d8edb1e32446a922c48b1205490e69b913f1a713e163df847f0a66470a844c74b0e8e42247b24ecd9d9a3e12920c309061642ac486523f9d7203b406780c6a1bf243431e90dea47b3aec33586430c3548ee48380e72245456e11e89091136456a84fceb707360e528a0c9070be6450289dc89d1216228c44f913b04d148e691c8257213d48e63b2822aa46f3adc032805d009d48d648388e3228148ce48882f305cd423e03e8137032a03cc0bf50db9d6a436a842c90b050a4212848c813102a4244847507987c641e2918ceb72005402609c90089e073b0c7814f619d723d827b8cf71122148be557844f15593c061fe852d1e0148b6481856313061582915c23f1d9a0acc18c5229874e3afc2c8876107ad489e1728910a44b0b9c4885029a052415a81dd03b12013ef67de890aa0271f0c8094fe19fc2241a911c2e51221488616f8910a43f0b9c488521d84f2243290dc577120948662b98904a42f157c48152158aba240a909c563120548462ba8904a41f15c4482520d9d8a181a905c2151211482675d861a9d933b2443052078fca242a902c8071219480e407890ca40320244864ecb9d9623528ffcec30cbd47f6402890ca3f7203448651f99d9a0c628fbc5c7120d47d62e18906a3e73afc1eb51f18e3224228f7c715121147b675d81aca3d71c5c48451e99d7a0e02763cec70f69479e130890aa3cb3ae406351e3842624228f0c2171211477e10c8908a3bb3b0425b51db9d6e013a8ecceb5004d475e134890aa3ab099448551d384c6242a8e8c2671215473e13e890ca39b3af402351cb8542243a8e4c29b121d471e14f890ea38b0a7448751c39d7211d28e0c159120946fe0ad8904a37b055c48251bb9d8a069a8dcc15d120946de151890ea36b1f9c48551b38fd2242a8d8c7eb121546be76688e4a35b222448851ab911a2442767cecf11d146a64428910a34f172448351a58ab6240a8d1c7e1121546864478910a33f222c488519d910e24428cdc0a7120146660528900a32f0b84488519582f6241a8c9c17d120d46460bc8906a31f10fc480518d9d6e0e528c5c4431201462621c8900a30f11044805185887624028c1c5cb120d3ba621e89009dcb1714483511f8b82241a8b1cecf06353cb67969163156e3bd45568aaf1572113c4808a99153a2a1c88f8a6d1dc629ba8b1d1631dca2a6454b8ee91dca2a5c8b19183223e2a245388f1f22063b5c78d8edb22363c64501893114093ba65418a871dd2447a8c1ca6d00da29ba8c0c19502fd45fe64b906f193145f648385c3133a171a8bdc9030752227c244855aa2f301ec03c8eaca2ef17541d48426a2eb09143bd8228a2e7191c7c35171965e143c5984fb19f62242a8b7cecf063545b60558900a2d73ad43328367068d3c1e2838f06a2d33d7c862850b1d65459e150890ea237446c50b4ee59dca2a827fdcffb1ab945967fd8d5aa2c73b945514ed79dae290a881d10314a54586484862f0f1a1c4a8afc903074e457648185810abd456e48482450c5e1c6a8accc4703c631228abcb810b0a2e0a8aac90f055e44fc1505153992e1d3c64c51518a3a04cc759914f9d863ac28a6cbbf224a2ef28a5cb8f17222e045c18b7512be2db28a4cc470d9231228a3c56f12094516112893f045d450e2f985c0a2830fdc2e0513f90a20b24486513d81a609f289dc1bd121144e61638298a1db3dec8768eb2a26f01f40bf51359132225448e51338e961d1c48e51318dd21bb4897cf71122144b61798260a25708cc126822ea25324141de8f94a24f0b3c07082a4a24b17dc4838199033e24142fe8900a247241c0c29044a243241c0c281771de3050c0a08eac9e4f0ef421c4eef893a13e2779c0e720893b7e7078e170d293bb610e874f12113bae48582ad04c13bde13d890c9e473ad41a34f259206158c4ca855e9da7240c44e8ee188fe156a76ac905092a15fc2b94ed98de61bbc757511da23a3b6476a8ee11e5e2b7c7698f251e463bdc7758eed1dbe2afc5568ac114da3bcc7778a6f155e10045204eef948e296c7778a6f14da2abc5568a4f14a2024421789009ddf29a452b8a6714fa2a3c7778aa49e473c8c53b8f271dea2a2a792cf271dea3c945478aa71dee2b0276cd10f1611447658d8b19223a3b64585511d9e5e2b6c79b8f3f1dcf443c5834f2f9e5e3b9c7728aa7223a3c945484ee7957a3b945508a9715322aec557894b15593b9688e8a8d15163bcc88fcf2114e544767908f2314f13c86790911d223e3b94773911b1de1) (q (ReplayFast.packedGroup 6 0x24028c2cf9f23094e1e483819b270b03bc7d55383858a46da9c0c1c723d94dfe31d87451d0e1af29bcd3791eca1d027e8c1951fa137566ea891aa6fb3dec759937b8c761af29bcc989076e4d329bbc23d044d4dd6315869aa6e733dc9b8cd091a314dbe1299144a6db3bb4758536ba52e44547f892611e7e405c796536984fe246a9b3c1df2289402609c89052682262480453658b023aca9b1c58123e54d860ca8900a6bf12e425e8eaea6bb2d7c5ba52c3a586243a9adc699134e1a6a9acc3a123194d5e48782c726453f161b4904e9f2f24041de87411f2e3f148c7535585da487a9a9c3a70e394d462c083b724214d2e48087a726954d3e75d8eaea69b3d94759863b0e894d2e48083bd06d246229a4c3510d324c5470b897f08514d1e1ce918ca68b425472c91b0a32b241c7d5895123294d0e1a48f22a6832414248857f24354cfe72f8e5324354cf68c589871dd14cee34b8e130d3d40b64848f671eca0e9c816533986a2112421453379eca3acc31491f0a66b243c0739333921e0abc84153319202111c1da918ea01304e48048904a65f0abc893532d921218bc4579098a63b4c74487532b87724632994c2bf05494c963c5835526494c9e2248fcca64b0ea42f08422a647243c077903ca6430d7427e8e151dd14c7e1d09214a63b03bc167903ca6370afc15391b6a01312448045319920a12741de88cb228d4bfe2ed92fea16722cc8598908a62f24241d392dca62b385c7098424a627469471b90e0a6231b5c369891ca61f111c1d18426a61b242c96592d8a61724244579160a613174c82a530780de01cc7565305a27e471286ed0dd0b1e164c98250dd8b16164c2ca858f21ba2472982c6d51d654c0e75792ef1e454c0624a921aa5ff12ec2e652fda27e471297dc113129a0462825c0e120954be689f82c50d654bde26380e7223d4bd61d9844708894bce4278eeea5e30d3479152ef898a130c75752ed898e4722975c0e31d594ba6310863524114b9e424850d09f9410e821890ca5cb1acc35b8e7b219d4b8e26084bf1d5d4b861a78f22a5bf24241d088af25bb242431792a6a5b73acc7bd863d0d794b6648591b1236618ac2428eb2a5af46cc7429094a5ab439c7bd92d3890a4852968c7b90f763aba967c62524114b3615692c2a58b1ee496252cb902e206475952c9875a427a963c62524794b16313923ca58747244aa91b6a58306cc8f652bf805601cc06f91d8a01f403c48852bd827e04f475652bb836e47b295cc123024a3ac295bc2f305d14ad60c9818501ba05fa859d0b305fa242a959c7b705360ab448552b1805a03c48ec52af87de4632956c24b0f1a2422955c7bd0f7e3aba954c7bd1ce319049044e759cde39d48fe4e779cee39c48fe52a792121dec84c52a5920e12ec2e991a6a17b0ab485e52a399e2341a950ccf11a053b5e6728cc31dad4a7e64e8caea21b4434646529d98e6323294dcc73190d4a666268c609ff7453461b4f1d984630da88bcc231879446688c9116a4932e1c5ce5251970e2e8a7a0d24716e13cf65ad8b709e872d6c5bb4f299e522d2a887d10f164d494e5878b26a4ab443c5905257961e2c8292ed25b24ba32c292dd25924b6327a92cd10d24b23222886d10d24ae31d2886d10d24aa318a886d10d24a6313a886d14d221a30e28a6d14d1e863cf47a08beea29b45346124f43a49e3d0c9288bb4a49f49349278b9ea49b492c9268b88a497491c9258b72a48f491c9248b5ca48f3ca49238b4c9e533cc47948b369e63443c7988b229df33adc6cf8f4b1df1443e79c910f1621444e75a803f004d454628a812b22a13c8648384c50be60fcc2e0500189861eec75c849908fe4002801c703073a3adc29a83b92005410675c87bf0a824102797cf2f1e41440e7978a9d2206444c55a4f399e5e3ce478e8a9ea07340e47fd525fa4be3fea931d03924c54a5e92f9262a52b343c68f52939a1a347a948cd0f1a394a3e6868d1ca51b33ac67e528b99d633ea944ccbb1db54a1e64a8caaa50b324c6555283992a32a2940cc93195149fe6348c80a4fb31ac63f527b9886315a93ccc4518ad49de6228c58a4eb3cac6174efd97523bf2939cbab1df949c65bf8b92a4df2df45c9526d96fe2e52935cb5316cd447688e8b42a4d344745a04f21953a3ce2797cf2f1e4229d2797ca7115113d266b88f489e5b35bc7a44f379ae235d279fcd6f1ae9499e9338b2a9dcf499c594511da4ce44745964f3b9e762c4a933d2671dce3cfc79b8f2d1e5e2b72933cf3b162d499679d8b149e9335cc7a44ff19aca3fc27fdcd551ff5498e6a98ffaa2cb35448b252619a9e459281ccd2b2071497e6949038a237349c88d51159a4a446a78ccd231e313b6e6648eda9e37331c78d5021998a408488a8cd0a043408466e525d9936496e642925998e2495e62f92559896494e61a910da29a3082795cbf51e553cce5f98f329e6b2fc479a511797da3cf28a6cf41229a445c5f5910d17f5445e88b8c08a29b304c60a4efd97763bf27a3cbb91e8d3d165db8f44a2332ecc7a14f41a4a23d0488c8bb1229a2f0288cd119179d49465cd924f970a49365b7924b96b249265a4924796663ca658f8f31a21e2c3279ccab32205443e889910f1e723cc456a8ab11e51443e8878b00a2272a6c78eca7115093c7e5028f1ea223280c78f4f499e92) (ReplayFast.packedGroup 6 0x45f2a6dc84f1e2542ae3cc90aaa86b242c75792ab286953667578f7d0c8a199c90454d1a9a2241aa6bd1252435532ea658902a9ab1edca69c8c1112153163db94c4a9a317b495254cfa98e0452a66c5d30bb2044aa65c52f22115326065828504d5531e066924512153f5e7028e731fad53164608fcf1121530e8a48c50a98308f40f782269d0f1a7c99d8e871d6552fe1f8932aa8ab515409d8904a97b241c03a93f6a9772cbc598812b02663ac2857c447215d52e64808ee9130a461aa5bc3691dd152d605a80b7123552ce48882f305c152c67a79376a5c30fcc260836525c152be89285ed237152b603e8ee3230552ae0b983ed230552a695592cea94f1e1c3c7891ca94b242444f9420a6d7401ca2b9208a7bf212436293b6a83b2424a0e91eea487241c1f588e322f94a5694a924327bd4a5648592431a164a54a32936aa9470f748c153aba4864eaa944d24326d5497e921925ea8a351449444ed799c6514476b4f19a4863c62810d451204149968889264a2334e9c88c514da2224e9c78f914d18793cd69d38f34a49b444478f924d17453cce9d38f32a4eb4e9c93a4ee7a2223b9a79dd1111e75443e78f9111221d499e88892669ff73c7c88893a71ff53d068888f1f1e81492e8888f1f2495496678f93a72222496292acf1f22224952927d1111e3e493aa50cf1f222249345ce4f29a2223c7c7944f31a2223c7c7984f39a2223c7c79c4f2fa2223c7c7975247a2223c7c9238b76a4d749a4935510da2224e9c78f910ca52f490c94b5039a48640e2931d24324c5446e921911aa22b490c88a528d99c64a32945cce325153c6ea288f1a9db7514465e8edaa93f338c673549d99c633a2a4dc3e307ce3abaa4cc78f235d401e31890071211525e18682c304aa068c8b1549581a247928a1d143120d524e06991b8a923039c487548f92123abca3e86232131523607980f51d59522e8a58b5516bd42c64808df106ba42c2a44c5930b1e3acaa43c9030a4252162c08f24a907214481e54818c864efaa3fd1ef134e47aaa3ec6f50dee3aba9f5c89b27d551ee480806b22d951e648782cf01e240f2a0fc77f283d51de1b4884f0d6551d6488853b118a46a2a39c8c528e30edc39f546f920a230c24e921aa8db2abc2278aaca8d729b41f08a6ea8d33acc31b9092a8cf241c07781932325519668c8d1b2116340468254639a2250fc6895461856e039c8e4545f8cda51763cc8774a8b7456461d8c1f184d483e907899f228d516648690430c8e405442591fca8af19843328eaea8ab14a4481545390360a3c48653a98ba6240a88ec7a90f324092934d11124d244749e98b1ca23b3b9c88e511195a2444456880cd15a54446485924515a5490e921890e9e3f3c7c1ab9110a74f4e9c9d48908a8a333043c88cbea66f4cdc48453b3920e01a40cd93b2a89f039ca26c2c50549512e1fa836325c151268b88b0aa88f0b1490e544590fe21d48fe544380ea4ddaa20c0e5285550fe41b88351d6550f635c90c51ef53c8e1fa83631e4550ee30e8639241139fe73f91faa873242c315869f1d12468aa1bc23d046150d631290949c3b38746fd8eaea8670fc41fa8eaea6a34d444825431807e50aa741ce831cf21d12a17c8c511a2487aa16ce871cf61d12a15c02b23b150a66fd8df92311509e8c78e0923114ce62248351267250964bf8424a847112c226891ca8432424318941f87524262a0ec98120a1506ea08897f25a550664808eb306be42c2a0bc901088e0ecc8c754159216240c6f78df3090a4b6472f90e0a8270b1c15252d3920615fc9695411920615fc24290e0a81f191c40850879082421c485540d8bbe178c7e4540b8d323a0434b540986ae03948ec5407920e179406e8faea80b469472b9216a80707148f654019ba2088475853ff92020ef47ef53fd9ca213ea73fce7f23f94fee17582e8a7f3114c228891ca7ef241c0c280e71f5d4fd648780e727e70abc8e453f18a0e124428153759ef64dd475953ef8a0e1244786539f9ef64e7a9f6cf7b1d6618ac34f53eb8f6e46b29ced39d0d3d4fa61de857aa7cf0c2417453e5854e246a9c2c90703264e129f1c5071d654dfe39d937f0e8a38cc75953e1918a0ef439d53df9a164a549b593dd9a32346c7fe8cff1a094f6e6828d149f434da417c8fa0a2070bec8fc4ef5920648544c99216a0cb24147bd90e720c93cbe7978ef522054f667bd935aa7af309c61d53d59a2220dc68953d3965e049c59853d1892647ec72e8500a79f1d341da8740a79b33cc68253cb9e7e3cb2705ceef093a382a9e4cb2f0a3a2cc29e3cb5716bd4f1648284910a02396c80d53c3920a124490d8e5b0a0138de71f8e3723d54f069088e51228d38e68288e3921314efe3119208a77b063c7d753bb855e242c317884126754ee63e991a4a76f1adc4d586b8a76b0d7c35b53b3920e061406e8faea763394472f9004a75f31bc63b53ad965e145459853ab921a34047fe928f1a1234649b553a997ce401c5f453a797ce18c45f4536985024da29d2c7451c661cea9d1cb810b1e2e0a705ce0b0a014e8690893938afa4e4a9cfceb321da18a49cec9770d394e6e1b48900a733121440c91a2a60324142bf9300a72f470c75753959cb243829c9c58312394e466478ca4a71f01448ed538d994a32da9c5cdf11bda3834867538984a6)))) (q (q (ReplayFast.packedGroup 6 0x420ab12c3b92311588ead991252325541ea838f66ab9f24243a495cea88f511c48656219bc6379c25c847d092e5822a76c8e329d9554602d9550a13f0ec484f561f8b9e179c8d3561d8a6614d4757561b8936470a9b0d3612329586648887052351585e85982f3235558561a88420ac27116422f9032a4cf2ebcad98baca51b4a3493396111649499e9338b3cac232cbc59889591639583e68894e91a255836481889d2349582e1f392f0ac134aac9cb5607920614bc44f83a9298e17548d2560583d64ddab01c90b090e18bcb00d1a3137a4252a48d49125da241aaf0c5ed0bf6578448355bbab7640f2affc0752049389e7138e471d5d57f689f82c523f54f061de93c0abf708c41218237123557e648385ed098e447aafbc1c323d957d6290852f0a622414488830903d60b7aaf9c649038a1acaaf8c66926853be60749430aa1b543477c55ef9216481c4d491b2abdb14c448155eb87de0fcc75755e9873e4632af3c73b13661cf2af2c7a90f3208baaf1c7a90f4e0894af0c07d1201577e481889f0bc214ccac255dd98f634646478d09194a55dca8455db9616494c59c8b3b27a62c7492b55d9920e01d40c29037920e40dc7d755d784a640927e8cfd1120d5756a028eb2ab930da4ae455d38e023e2aae8c7051e1d573e316941cab9b3d94759863f0e89572e11c822eab9317ec77755c792021e9c9ff55c5920e41144a19192a4db229c7655271a4e249b45c08b8316f22db44af8b6aab87242c44e9094ab831dec3788774ab7f240c44e93129c6b109471a84229e6b22bc481549d92022a5ca358f2ea5ab4b544815451a8a2527276dcedb29394a2e76d928a9e8b3d1479a4ee79dce2cf2946d267167d5276a4e928c9e57527467c5021a042327465a525d9dae4e9c78f911124b93cce79993a71e5630c2adecf331859527e7998c2aa0434084a4f4f1b99723c6aab5c0812ad556ee89f890eab733b8c1f08900ab6f23441878904ab6b3b8c1fd8900ab67179448155b19dc60fe448055679bde559aa94cde72a5152a66f494a8a7a34f444865009a8aa4022ac7c6f12b1d56363c5958ca947241c2f994a2a89712f4a2550b19bde42c2a18c067286156be42b91b6a9031984a405461a8c2243a9f5d3eb1221506ea0d8902a80f1754a0355ad8baa241c2f280e51f5d412e825890eab574c2448352a98e024aa2957c52d07424aba963c7b9258d4b36966890eaa2b44fc151513d921a0c2489e4ef99b323be2aabc03d2aad436e1b190daa97f1bf4a5f5513869e544a868cd111a264344a8a54e9852e53a2a3fd47f121151060389440ab5314941cc83af23194b1637792c4a17b42f448750bba176219c85c5253a4ca494aad3d1250bde4642ad2c90100b645b2ad1d0152122177c21355a1a24a0654907d20f1209567e0ca8904ab3b23048d0559b8f521e9c3cc890100fa08aaaccc89f233d565e462919eab2b14bc8ce559380ee476a6edc90f239240f46ed82bd123556460c090a0ab1f238ca77558d8752561aac5c3510d39562644d8910ab0f18bc457871cab0b11ec8d2558387d617b429d92feab03244437488c127d555fe48183a90bc24422abec8c11efd55ee15691c8aaf3238c3ba5577996e3c6aabac36909f1559eab3890aaae7125c2919564aae317b4972556f892e5592ab6c6e9118a1d02ab5c0831d5955a63748910aacf4b2c2429206aacb11fc8e15231873e48c2ab1c50b09fd558670a8e090a05557e8929194aabb04e49f355279206549c8d2555b84a608c2aacd4512515555e03380df28555556845890caaa73cc4794906727a62c72aa2d54522a62422aa8c90122da24cc817554f99425536a4f8cb32041552eaa3911eaa9320bc68953e38a164f8aaa3c5390a6e3abaaa2cc9704423262aa1caaf155a02eca368900a8cb519488a55418bde24029c6cc8f271a3c6aa9fcffd20662432a9ecc4712ca312294fd29f1dad54ee48384bb2a7317b48d350778cd241daa9bc7a12a6b0da435b537b8f324deaa99c9010f424622a98c77f0ee954be483911f131a469a908d211132e4862859d0b3120554b629283bb268d54ae480819522d9546e1f2839d0a4a546aa94cf5926b1549e4cf90c8aa4b24145b591572a472dd45c55373a93a4dca7dacd192229507ea0f8908a0f741ec7da891aa39f48746e791ceaa43124c42784fb133a13faa8fc507092214029e0c905284e4f047cb4fe39fc62412a8ec6f90dfa3abaa8dc6fd07764632a01c1f10366500a9f2c2ab27c9452e5c8914b16d62dd2a8cc90d0f6e4b2c8fd500ba0162402a8bc1b303a95456145891aaa2712f48b550db897a436aa88cb8129122e0aa69cf7d29a5543e09681311235543603280671d5953a61438295121a3ac441494e8aa17329468c8cb71a123c6ca84d49d19ed46be2eb883d235d541e1d28eb2aa0b0a3440d890ca3370ffc1fe8eaea333466449e919aaa073e7c39d55018ba64692922c90b248a468aa7fc8c5112153f689f82c5121a230490154fb9212477c49a91e0a9f317bc8a35201921a480c4cc9200a9ef00ec81454f58baa53ce1d48422a9e350fc75e8eb0a9df14bc44f8890a9db14ec4618890a9d7227c8d254e99d7a3aca87dcf9f21f5539e72884fea9cb191490454e3913a2242a70c799209d470648291b912724702a6fc667259d5376483852f0ba6) (q (ReplayFast.packedGroup 6 0x5bac7fd4f41a8d65bac7a0524ba8d65bac9255259ae065baca35926724b14956a359254a49f51acb75924ea94351acb7594a09e5351acb758f289e6351ac7984f2fa8d63cba833d6eb20cd491eb75946b248d49aeb75926aa4d35bac9348b5316d14436b8196eb28d6499c8864ff1ae0a3fc280bd705202d5d36b818c64ae975bac5a85749add62d3aba3d70318cd5d161a6916aae871e2c9965063920217bc8579063231d5d063d383650d6558ce7929632ae7f526ca96573da3ae09b490f573b86c21a9c3558f651f853e0e3239202a19b43347c18fc8ae7300dc8ec57379222487c4ae9196ae6b2334af34f9d88463e74ad88224ae670f74857842cae6324041298224ae5f50147b3572d9eaa5bbab95c227128a08bab94cf552de15c9e129807d04495c96486849310325a32b91d455027245f28dec16323794d962bf9364ae4303248f25113805e01ec889571f9c2a13fab8ed5b900fa47dab19d217245a42ccb19500da98e46926ebc90d0926375c8068e5921915c6e8bc8224a83324041ee87a7266250626ebce511cbe40326ead1d51baa479c6eb91d4a87f514c75f943eae335a84ad557179d8a246ab8ac89d12055c4e23f95c2ae230da484d92e4ae1f3cf4928d2511e895c3648087a1296d37466e88dc79b8e3ac2b85d09b2cd15c263179696ae0f24443789598aa7b54f46195705ae0a24346af88cd1ac15c166af95b71ac15c0e62d970318b61bb462e5703921207bc62e570196f6452ab7fc9030d821b1c7bd96fd87465beeb7796f6adf34bbc2f985ccadef109c4ba842aadeb56c41ee938920494e5672f9394ade716140b38904ade3154c8bb84231c1e3f32b77d1a51f9a485ab76c9090c525abab75cb4528aa2d1ab74c90f056e4b0aa45c90516da2de4a4556e792220bcc0f59196adcb24440f594b2ad47311c36f8c48ad7b1ea4b5e56958f165a52b3ecd05194259f2b71ce792dc65a8c48856e3921a18fc6fa8df124024b2c48596e30a5e240ab71d3f5120d5b8626884db1cfd5b7ea848d08adbb19ac3368eae9edb3db482856db9216205c8d856d1848e5b42b6cc90b037a3baa975c0e925d55b5e78e96d5a4924462b69c90b037a0bcc8eb56d180660752b67c3670d715b3631e86b89cf739ec7449200ad9751aca5d95432aa55b265c0816517055b1e0b38b5517062d7ca9156c5920e065403e9194ad870654073818500d205fa73ece7d1d164802b60c90d0c7e48047459058ad7f094cb5ec06b04515aee129806b04595ae639f89b70e795ade84391c4ad6b3abca8e9208ad5b07e411255ed8f061e441174ee3a8d6240454b946d1e613ce679c946b94da29bca358ee312013a165b08b752c8939e673c8e8524015156a2a95ed120d5a6e1b487a70d7d5a8e48196a324023a2cb4d96ad2d5d5acea4f8c3ead5f24243c596aead632424117878d2d5f0ea486556ad9bea24346f892012596242c74596ad240237d44868df12596242cb5788830dfe5aaab57d2011d161e643a256ad83d65aac441852f20b21d1448389010f5201f411256ab85e652cc4ae921ead5308f4035822aad4f17d44268ecead4b2e642db8b96ad4718fc48656a18a5614b4757569f9212432c4da91ee9e733ce4797946d15315a761a686690f061a72b4dc90d120a12744278e7ead33242411482250f1a1c14828569792121dec828544b8cd2512ab4ac34d0d395a4e15b91c4ad2356cc2cc95c4ad1f19bc3398422ad1b40344d791faad1703b40788f68ad13093411b8228ad0f03a40718f68a63324142fd9318ad0b0d9c1f492f0ad07241c2ea917cad03241c297917cacff3d145c58ba0acfb553467951a1a34246a2aeec77f2bb94bee0c092faabab4574aea567b8192479aaeec3a90e393d1e48483a92ce53d169338f44a4bb499c92e4efda4ce49c45bd8efd171e49d45d2927b1e8e408ca4f9281187e5564629928f18ce57749445119a4ce4462b3cd2671e8d49ce9339272acef499c77e4ffba4ce3feab3ac90b05e6475ab39c909113e42628d0c9a3234159c61ef87830ee959be3b98085044d577e48183a92bbd59b603d803d23b159ae03e95b9269559a63d092e4accf0bc48fc5665892e3e12a7fc6fb29fd598e48791c7855e471ab30c78b06aa108ab2fc911113e1ba48d65373859e40fa93ecc27188243f493b8c6724fa31ec9408c8f2ab23294947957726e64a227c7c9110de23e3ab2ec3dd0baa17329e3cb8f2296455c9e354d79f5e40dca6b565b922214ec46f88bf233d59667bd90ed06a64d6aa29d50528a63ac2b2bc3632c15558e1b09562acab3dbc1849204a91352244815653892614442805651921e0adc07391c8ac7b59044de963ca78b24149e289892785593e48285ed2a8e3abc24b901aac9b18ec3a48fc2ac974e8c481564986d217cc8625647988e1b646245645971a2d5479e5643921e0adc97654f1a8a653c29a5d34b0bf62402b20c70d0e16468ab1fc66d06ce1acab1ec70d0e164252984c90d23fa26f490254d18a42241c2f694d113224c22b1dccff04e23402b1ccda31b3a3da2b1bc5fb093a15eab07cd111a2620acb075635913653529c1c90f2706254c8295633a98e479ab18cdf11bea4cdab17d3cf269958b62e885dd123958ae1b0850b09f9433e35190ceaa0f541c48454f1aa0a53c2b14cf652b9a0edc7c45627a922) (ReplayFast.packedGroup 6 0x60f4759585b9fce58d2a85cc832a15462e4808df123153d160f58f0ea49b49347a251378272065489b585985e63d2cb9b518fa596480aa0bc901077a24344659417231e509c965968d2406125431f90aeb0af0f941f48eaea4630ee491858558d8e0d8435f57cdaf9a58c2c29ce5d240961469408c8f2ab23294abb8cff121a242c676908b2fbd4dc69479370af0b17fcbc2584fae4a61367b2958cb08b24441799737308a479ac25d0671e8561263cc963ea05737cc815584796aa5282c22c0c91e95572e0f595cab08742247af584186c613e2c1fd83f120d41d622590af089a124c83a968caaa7445478c9552b07f04e4b62583d8c7e18b48ff583b920a232c1de85fb307312749075837822e24bc08a55dbabb65d22914d2291f9160d648184852346397c90a583387ba17bcc04583187ba5f3ac17c5ed2a5d4eaea8493aaa02f4da480b582d816e242cb828dc4b05760645c5582984820752c13d54d1a3233cc88a8d05207234549e5cff127953d267bd9536a02f5c148e956c7a0ce3b0cb6394ba9e6f2abc05e8aaca2cb40e478c8ff122ca3cdc80b8f48ab4356848ca51d3a3a6242abf3cc772fce4a528e9d1d7129a474ac12d0b305e642628fcc2b905de090c0c591f89bab242c05a80b71baa3d72c11c6290d821a72bf0caad017e5f82c10d0b305e65cb2af4d5e91d5d607e44f8910a1a7396472f90d2b03b535cad99216b037385470484fab033455c5b650f79a22344c8198297052a43dac0bcb8117065e2e0b2978ab02b2a0c5858901152e51b4a355813921a205c31e9202ae9b2db45c596452e9a5442c08cb6d16162e2cb2293a3220251aa924d1192492603e5c08b832a22059c0b2914ea2233cac68456eb830205faab2c5232ac960165418b0b300a419c76196eaac8f311c624964722215d369e49066af3b5e742114dd581963752a74c82b29d1530ea61974ca247241c03a9122b01b30ecc00549da93a3ce4a188a82b0172e94b3c54539a22514c68958098a4217548fb580796725d22c02ca831616419ca3593ad2201600e8a88b30b0033144ba657ff9e0a4b2abfed25720cd4d6e3c5935aafbb5f7468957fb892a2064242857f23b95c0e9289702aa174a3c647950aaff3419c5b057f78be655d2bfad0671e794f2e9e58f192fe7459480b56d7adae4a62bf8cc2918755fbe79e96d4afdb322cbf5cc512e9a31dabbfc89b2efd5fa65978b3129763afcbbb550baa164a22bf3ccf31916553abf2cba11e895f8e8338b6116e95f86060891aa49f493c88c57dfa51e54249b8d37125115f7614a82971d614d6e7bd935aafb70d4434c57d99eca4df47598f7b13565f5e31491fea7df17b49f757d58c5e226c71c543f9a2250fc689556589365592958c03d00ce4ac2866d5571ed1430e86190ccabe30d64af857d3915a22a448e57d19d5e4abe1dc92aeaf9f17cc8a189a11dc95f364c1902caf97382c96557c99e3a4a62be3c62329c95f1629185251d5d40ae6f68f65076a40aabe1c74d28fd46668cc8900a6234c4435e55959222227caca57c19eba40a2bdfd02528fd5ef648881eb2d55441e48188af220d5bce5c096f3170537267d58dc920895ec6486863f2f615eee2fa8eceab3f241ca2a85272b3e3eaabdcc9070a7654eab70d6e127c55ede24b91c2ac5f1e9cb1757b59e0e3acc1ae9168af67475c8ea90b320195ec64149204af5f18fc82c5387920e01f49c357ad920e5a84b4154718e9a51c2bd5c5392f215ea645c891caf4f2434249882b2d195dee859977aaf4b121ca934fd180fa3f42bd1c1fd041a5cdabd0c82923fd57767b8890caf13242c457862d2f125772bcfc3eb07be3f444805787963a5e1abcece0f084d5e6e2938902af33093c11a8228af2f0ea4770c8af1dc15e563c8877f044d5e4e7789220af230eecaf45787a4aa5e1ab98c3dd07d65cc2bc7c7910efe08a2738c6271ce15d0e1d49742af1b1e2c3178696af175bcc75857899d1646c2aa9d03922ca554ab1ac6e92c695e1e833944928d55e163d58eceaf074cc475957819bde37cc821577f8c5e4262bbec90b0c5a5b6abbdd5cf2a0d5de63139098aeef145428e8eb2a9cf396ca7357758c4e4aa2bb9c9010be65062bb8d1ed22f1462e85790b106ba261c8c5576f8f3a1dd2821c90d2596480c821863d092a3acabb6cb81171543b67048e1509f94d6e9ad835121d95dae7b2871caed3093c1145767913e240a9fece5b27f95d9672d90c89c6f3d5471b8eb2aec71e2ca4754b986ca52e2bb0d761120d4fee18093faae7300a4b9c5761830206348c9575fa812108a7fdcffb25315d767048420aeb72084413891caeb30fa41a68422aeaf11dc75957558d7225ec35e55e38f32578aba9c36525e15d469c08eacae9f189ca0f525b90523aca888c6cf1d653c7e7058eb2a77b241c0c093bca4fb191c93e53a792220bac17f921e9daf16042bf93930d9a3acaaa9cff1202e4f2a93ec7a7077a232caf35261a4c2405ab82c2eb05de246ab65d0b3115e479ab75d6eb2d955c0eb81970524f951aeb75946b2aa54976b81946b2dd64972933d70328d65bac9338ed7274e3c7c888925b195d3bf6b8197051df94a56b829294a7575c149d55289ae0a4a2294cd70325314536b75946b24ce4532926d46b2dd6493293fd70324fd408eb819022a21f51ac8874ffba8d6))) (q (ReplayFast.packedGroup 6 0xadc9cc8e86a863241c073890d286201a489081f12702232c98458f9920e06140738905121a127403495c527ee515489288cb1fc61c9c98458f78cc61dec3cc900931eb63cc9a9c74d26a563ce7bd937d25930d849db55a3a0023aba9cbd2ef272d406e4c4901ab1e30d8481655b58c82593a746c77b121e44fc74683eb120622bcba1958d317e53d41a895b50ef60faca7a83510baa0ea4afa87492df556d6486958d309e639c78092d0a9bf4b44a6f8eaeaf1345e4aad58ef893a382c28098c11d655686843869ea1f3421c15b90f8b1db0e943a6871cab531ee4be358e7921a3d94393872931cd6146c44974730a14cee811974b30a13a3648786631d1a0b14481974303d60ea4ac6890701ce1dec317913f28c247249fa908721f24cecad4890307520f7cbcf8901120a63b4ad055a9ab52240cac68907307e63bc48255a992021e841b492f9120622bc9a58f650c822414c1a81392c3a44ba746c90d120656344878663120e1dec3178e8d121a240c1d4958d115e243c33189070ef618bcc1f807d120a1274ad4890d12065634331877b0c5e0fa41f292d112060ea4457890701ce59448e493f5210e559c34b933b2f1246c47db95b4ab53241c073965123924fd484390f927323a1c71e8e3f2b52109c96898eb2b665a448d898f1259d3a3648083df075222bc073965123924fd484390f90d3e4e647438e8d1c7a38cc987900b0bc61e8cad191a32362152496492d0b1e31fc4a6b58ef92060ea445798ed1eca546c757852325a563b648188af0e9a1e6432086bd1ef64b5424296912a4d56861d488af0ef618bc1f483e51d5e11fc2918ee1242a1034873869cab6b241cada979f07ca103448292d131d6575424e91b1241251543f895a0b1d73abc968847f21296386323879920026382c74cf433055637697798dd1d5d639e2499308b1cb50142cd85971e19638e09e8f70b1c358fc75758df827e3dc2c6ec3670bda3bbac6dc90d120a60e4465849d0e6e4c22c6cc3ff07fa466c96898d78c4e5392c6ac479238558a648688cb0bda1274b1493091c16191497758d38baa17cca5190c506c65a82abcc7992af139be2ea852f2d02528c43892ef1cde480a7c1c90d11823e0ac68cff11e59633e486849d3135533ea6791a4a487241c29785d5248563362499204b197241c29085ed2305632631f9308aedb0e7c84c541792021e74a0b574dae9a5db2c63d0ed1d65631680d898926815d16bd5949b2e8a3abac61d5252fc963062888513123962fe3c5834d29e951c64d59470ae07527cb8158bd874e0edc8f958bb84e64882bcbc9030a561754bcb58b99e5e2a64c5bc5d5294562d67979256b16730fcc58cc532e9562be641929ab15b07acc55c2392e5562a67b4912eb14f01748ed52a199ea341468d911520723fc49508f2ca86750cc9a558a5a596503a866c06b219a089ac51c3512df56286481852b1dc1571e48083690bf6571ac4fc90316aa455cbf752a1afe63c6468a8d171ffa33b49505609a5de5822c4ecc1f312937566ea890ab137243446586472611405e80b890ab13332446525897965e04bc5985895a22e4524c0051659a2a4592c49c3fd30fd624613797b2b05b02c405a80b33059623e3bd9697311b260c8f85645825246eab63d60723cd5d365b689052e9a5b1cb22588b9f3e3faabd5c3e32f55600ec018b2eacfb59f468a527f85fe4892a78cd1129e2344abbbcb2f2eee2cc2799c48523b95ca648485512e5154366cf8da12a195d4e33283db2ea558866f5853d2c4149ce9398f32acef59dc7995275a4e649d279fd67724e93fc67f88f3eae8f5d1c93f5889ae8e31f2ba5d74718f53b9e773974aa51b4a34ba55679974e59e2ba4cb3b2e916116c22890aad334094b4c4f63a10e3d8ab78c5512de1621ec2c8910ae6356c4b985831b062241ac04d809120d5dfebbf8908af231bacbc857cfaf9e241aacfc52f2b3d5f56bea89089ce31b9c738579fab6a5e7ab7ac3eb2de95b0e09c96c2ad575aac48856858cd25a12b18cdf72c6158f6b1e890aacaf1314b2b501f856e421c157901f1fe54dce9b9890eaacf37ccab355299bc254a29b5cde91bd64daaa54cde52951446607082af28253746a2a8146b06760cc48355658f765592ba1d74312115a46a2a9690ad1b5a3448654d1a9a2241a970c66525c13c5e3248f169b7f36fc6e84e279c06389ac23d8472231621611e930ab10724043d383692d36592484d8f7ab10307acb54587f8ef651726eac0b5016e52d46ea97050522474ac3ec9050a720eec2f68fe2a9ef240405994f6aca7179cb2957c19202094c0358911027e04f44ae8f691d5a487c8ba91ed216640b40ed81c11d825f02c3dc90104a601ac09f813d1d5a47b40ed81c11baa40a2c3cc8251d9561de1ae8ee8b0eb126ca7c534386b24d0ac39c1eb047a089a87fc4212c6243fabadd75b1a2561c63c594f5069a5a82a7cc905077a53e2c37c90d1032123cb46586d994a320c647576b8f16108cb4783512ed561ae0e091ecb0d302fcb824ee19dc2240ac33c3bb26b15286a509118b0cb0904b5f57ddafba3442c31c8211a2561865cb97e4b073241446585ed307146e62f685210b9936f68858dbd23715eee46397bab0bf2e2c928508d9a22344c4138d132066584c410908cb05760ac742585d9906322ac1ecf652596) (q (ReplayFast.packedGroup 6 0x1ac16282af227e0da47e287a70be64abc7d986490c76190497796491f323b74c3783091dee5814be18eb331e63af4a2b91c9214647b491b8eb901d25f02c37d2af06d21e9c7d9864125de24148609744af8301447564e11a5aa242c1578e11058a24041b4913f0f4e3ecc320863b0be65894b2494189c23241c07391c89d1b24041b487a72c4a4d2c86095eaae7b42cc44f973ca5ab243c96a8e8d1c225f027b5d8ed25954ac69588f6a9c230b1c48682cf227e240c708890d2c7a61bc480806b2586581484382af31ce5af2bc0c90d11965e048218f7b276e381c34e586f921a191c3d392af1f660d7c1b292d129023abcc378f651f120ed47bd983caf83243c96a82c7227e633c48251859d5e11fc87052d59d1a243c96a91852f825bc40f5890d0f1644fc4818e112ad6243470889032b1a1d241d488af03d61e2cad487a904a6634c48194550272241c2f983dd0baa42c4b7d58d3b1a61edcc27933906a256e4b7a8fc7120e56cc77958d3ab1a1d2431788af0f164d4c48696ab2f46089cadc9339309e3acc3dc9399210e420cb1380e731a6241aad4c90d0f16409411795b92f464ce4ad4556b920260fcb9596f529ea5e8c1a895a8ade35d0c48155a98f6e613a708c9032b1a1d2431788af0f164d4c7e28901307e5e5c708852d28ae56a4c6c4e1192061754bcb83a9115e1e2ca0291a5242e3844b7883e328ad6366a4d9870af83461448792d51d1a44fc16297c103d63cd43c5862f120656341d4874931b256340f58f350f4e0da47d986490e4e47b4ab5862f0f1663b4a2a813d027e04e49188ead120e03a47f4556ba7ce0834b9582271fba3f7c483912501ce55ac8c9949523916366480983f2e565e5cafa85d52f46469490b96f107c66364a4d57c1ae86240ac6cd457255152560849494afc35f8455751859d1a461448698d92f8263843a683b50f4e3e22c70c90104a66204c738902af8324347e2890100d65814be058d9921e3a3496a918531b15d4615b90a9239203a47b54fc58f4e3f12be0c90331cf22bcbe14e918c8e1e9ca3b5829856e60a2c0cd25130324932c6cd8d903c2077c8a29687266647247489087227e2434b1e89030c8e18bc4579001255e4e64a2b8f7b2d353a46480806b2d7e022481458d9921a636411e81eb2e5657947e28900b1b35d0c48156bd8c5e22bc80093991ef63844c1e945706c24abc1d0904f12024584b5e4e119ef64edc1b0983ca30b46143a6958d1205461648782c51d1a4b54b1e913f230a08f40f596052e56579403795b1120217cc1b48fb3231219041dc96251c22636475c9456a2430da484d56258be6130c97795eb2c4960a601a98289fd317cc3d383691fd244847d986610c764724977901f2c923a4427e4fe98c5e17cc3d38369255e44847f4866128ae4724977847f055e639c27c51218f4e0da4c6c92af2c5358a47d95185ae86240a91bd1450f5258f42f983691f66192431d864123da4bbcc6c964909fa515c7598e151d723844983813f246e46148ed4e11a28a1ea42f983691f66192431d864123da4bbc9838ead2c9213f411380e91d661e348e48e11203d63662f987a706d24b9298bc5d51e4950e61b3960a9d334bac8e44e919c223acac73ce45212950a69a898f2af870e9cbe158f1a76e1e2cc784e399c723a1c82852c98e9a0e6ca3f52dfab6201ac9a552d5921e4b547468903121e44fc16282c325bd4b56482913f319d4b7eac683a92e8622bc3c589050c5e63b43a492df0baa1484bd595d525aa5cec96452df8e92571c457890701ce01f49de81eb0f165cac8e4820d0466407c850835105fe3acc1749455283556866f7918aae7724142f6866128ae4bbc29b849709f24f14b9d4e8d921e3a3448188af058e2434331877b0c5e4d4c07091c92b42421c15793991ef54b1e9c990e0b1b7328478d58fb9072204c8d855a181c24724b7495a09d1b243c89f8e8d31f6636c481963d258e240cc6d890f1d1a63ecb1e913f25be08f40f59905120217cc1fb890d200222bc3bd862f26a61e7495790772b521dd49778eaf11c6238446d95f11e460d8cc2097bd259650a48628ee91ebe639cc1e8eb31d22399474c95870d161a3cb6d9439123a1fdc2a9926ca5bf243c48198db1d1a63ec3bd932d1da22434b1e900125be41dc45793170c5e623c89f95a931b24bbc7578eb52be240b4965972509261edc89080e32d0e610448097c1244248dcba89654a58f243496388af0ef618bcc70879907423c04827871d06c2639ab85c9010be61e84b85590580d6556ac20c5f3308158f648380e72bb14486457877b0c5e4484b1e847f20ed58f68419333210e58f2c81d5bd187d64066518f1ab1ff191cc4158fdb00e2d7c77e58f9827e48daa18c3610d71636e48782c51d1a63ecc6d913f0f32198c317877b120622bc9a998f3286257d4c7a5431ae86240ab14c64125dd63d61d485d52809636e48380e72bb163ee487913f120663ecc6d8905120663ec29085ed115e18bc487913f058a63d2c6dc905121a14842f698db318a61f4b1458f78316599ac7ac6630ef61e64c7a98c5920a12442bf98c4b1f7240c746890f227e63ec48380e7224652f489288af0c5e44fc16298f6b1f72434c7d890701ce448ca5e9125115e18bcc7b8905121a1274317943131f2623ac7dd83b120144868419333210e) (ReplayFast.packedGroup 6 0xaf416180e724420bfcae3966b2b8a4ef40c3891b049e5ab294ac6e527f55d169fd86e9122140d689295e123295ceeb9d890727f607e45cc8b0b1e762c745928b6b120a4a34934890f1a420b140738c332ca2452460f9035121633b431797450dd24feaba2cd4d22a626cc37295c72cd632b44818b5522ae22bc1d496af16c649bca0d8b791e7e320c5c7927b3016527c61f8c532e8e4a04aac974524ae5d245af95252fca309c61d98013112323c65295772a124a54679954d1942322c63c92991e3a627c8338b2f16624f24099943f25224a2468c8d091a02232c24e981d0b02439cc1e57459e5e3ce454c8a83297a028cb545035a7ea241a7d3cb5f2a495cee9fd86e912214fee48293fb121a243c465849d2e7644fc488979b0bda14ec7d3987d220a5604718890b055e40d4b039744a06b243426292ef1efa40d2ba2c905121a12744658e0b278a3accbd891d4af37244448789052f36241c073890d2b02242c157829aaa6754cca83518ba3163aca9fdc857121e0b149fd97452e762444bb3890b055e48dac55cf4f31555e467b2851b22655d1648393fb27ea242a9fdc90f2e7618bc488889b120a2314487878b27f6244444d88c530f65eac3df87bd25de5d129fdd79b235a4fec80f8351069a4aacbc8839f081a1c743a495d4a7f7243c48380e7239161ee29d91acb127242c0f582f3201e09b48e955338c52507299fc9110a4e597aa14d8c5285139fea4d9682a3f747ec73f933f1d65627e5b5989f12094e6e9cd95329bab1e2c7a3514b91b2175c8d34ef78e8226ac39f56c7a5aa242c15792c32e75615648385d507d6632a7cec3672c9d62e6c5c8906b04f31dca848c8b1a123284c13573bae76241c07392d512160abc8e4573bae764b5448582af2d0e4722b9dd2d52e763e7448589031c226154b638ef731ea14bcb5556c7a5aa5cecb639855275a37cc6f78f9d12160abc5aa8903227e33bc8a5908325da59246ea514b921a191c3cc866322922c2c79d928d16c62c74592980716be2dec8a5953f1a4233fc708915324d249c46198fc51fee58fc4808a990d925b0c7978b9724ae602c83392731e8660ac93d97e52b7a30fc629974731263534b558c6d2e9660a49418c1f184e30ecc008c7719223294945928f2512346468495091e3632846418c8ab127198c471852f3126534ac2ad2d52e765b1c486890b12063e74708913f30a93756480825312160abc8fc82cb057e375403580e930f640a49fd81db2bf647b40c892eb00ba51eac2ac77b0cc61e643239855205a5ef447188c12b1e624cc3f83ff1ef95b1e4818f9d1c220c24b6398f531e351542979220ad8f0b1433189031c2244fcb6398f09f3b242c1578f9d2d0e47227cec90b055e240c482852130de17b47ce890d119660e41db913f0cc61e643238f7b0d7e0d849a64f9d920a242c89f82c52e7a198c3cc98f131e60bcca1793509def240c1f598f5283e188cc3858f5b1ea240aa18cf7b28613e1e1d485d52c655cee96a890b2e764fd4483573ba5aa242c157973b2d0e4722b9dd2d512160abc481973b0baa0ea43c58f87227e3bdc70896c72c6242643118f9d2e62628a7cec90307521e2c84c86230baa24343238f9d1bae501472598d89f3b17541d4878b1ece0d841a8904f0f523e7277bc5d5121a2414c3798390bda148424e88cb076e5eccbd8981b1d65628ea7a987131455b1e48582af2f7a0bccb63581b86a2606c210573ba5aa242c157973b2d0e4722b9dd73b03be4512b9dcf87121a2c2c79d8b1d164a4b544858903227e3f1454c8f2f24ae5d24b9d8e11121a3f14480806b12063bdc641914918662c2c79d928d12162d545b18b5f24d224347e289012d862e5c035864722a6348467f8cad120633bc6f78df32746124ca9f91452c0a5d443d48c6d183e413c77e83671a9a3eb4297900522e6386c8694ef7a28a5cacb0287a90f1a40b41b0904eae773f14480890530de60e4c3e85ed0a420edc7bd973b31e63bdc9db87a90f16260c1b09881266d3846859889f2e6d3e1e96a890b1f0e0b0c15e92d5121647e4708806b2ed260b496a890b055e5a1c8e45769920e52f40c79769202d3e1e7c3890b055e5f04b4391c8af8344fc48182c52f8217541d4878b12165cf491b83091fe2198433292ed2d4250148d2976b298e526c8f38e4105e66094b97867306c25c7c2104ff19206242c7f89455280a4694b9598f1298e3cb27f8c903212e48847f898f0af8317543c5890106d21e9c1ee930f1fba3ecc99c87390c824d34b1296489f0f4fd44834f2d841a479a7f8c52f280948de48185d50752242c482986f0a425eac8ae8f7b2f665cec14393b706c25f62bb4c2372ed161be48285ed0a426312c16d2d512160abc16182bd1c2260b403591f922a6320c162914918663ff46568b0b1e762c74592928d24d22d545b19271120644fc677973d30de2a6479792572e922d7c5bd914b246e5b0cb028b9718da602c939927b20464a04aac91451a425d443d4824f183e405ca4f9897032230fc8338c531e8660acba597e5191e309c6528c3b2aee6004a848c772522322c650954d19e6342c94a8d191a9a445481c8ff11e5a5fcc78c8d151a0a3404323904f1f0e0dac7cf902ea46f24142f685211dee5eacb9d4ef7b18a2414c7896a905e61ea4a179428b1e35f0c7bd98f0b0df))))) (q (q (q (ReplayFast.packedGroup 6 0x64c6c988902a47b0ffc1fe923cab87121cae1523d9efa3abc7d2923ca9b31beca6c593592160abcb3dd67b121564ce44e92ab112164c629785d3221164b644e992cb25f14bc75792ab08fe4e5ac96c6fb29a9450648392ef228164ae2f385f522653db68998f6ca38f0b3c8e35929a27e0b1424c91fcb24f12649cb55c18cc65702c92d313272a3aca77dc8e32e6d55aeab586db1df5648ead98185084564865af948b16f64f1ac67c90d109e633abd2c9030bc25e92c8fc3a90efe109ac8ed5b90449646e1d4878b0e3960ae3c5901ea48f3ce49328b25300e2d84923982b120564668438fb0b05f4bbcc17591786aa20fc265585199da6142c8ac23d32094636296918cb227131c81e58ed8f1663b2c88c5e91fc138ce7168e3328fd643e48782c722cd643648780e10582642e15491c4b213515c7385907a0962432780c3510d29562e363958aae6737c41a89732b033492cc0c54a196da5282badd75b1a2159b6b368eaca0f31e2c83c58e1921e0b1c8e557c9983e5f22a4ac3b123193fa632192ceae6b191cb9a51038572440ab0cc1eb2c3148c6157890e9de7230c1d9857a9f8f240c44e92149baf44d46eb584f8cd6466aa13c9011ede0c2448283bd284d634e3d482532661487676e8649243956a697582b70549580eb01890aaad74e4c36e8efaade31e2c1aa8420b1cf244444d98e6b0ff198cc3f5043a0ee59c297fc5f325fd5af675a8f7cb1cf4aac8ce4f2d8f225caab8fc521120a0c1cc78576f8dca5dba8b7c251060e45ba818cf9f20615dae03391d89fe33da4b8d57c1a0464a027cbc2411ed26412a13d4271f2d4ae607092b90241405e77c8eacb05b4c1c11351078742441ab84c6e5114a1d2cb845769860e09648b158d78f72635a869c30322153bf644f902caf5f3d94bd78eb2ac0722bcb015547920a551ca7c57518752441a7c7c9110a5e238c7c75603921620fcb0153a3922214bcba9c89f2ea53ba6774909b2ffd63663c583551fe5565e488853b2b2d5666488852f2b314d4e37293529c9714bcb1a51c781c2471a9edc90d1a023ff49ed4dd79d962472ac2c52b2b0962368168f6531195f467ac97d0b14714842f79182a9e703c4a79558f9a424452aa4d5491a2157ee1dc873aafff204c40a97fead270384b4955d5915e63aa91bc21103fe465a7cec0d32215524e482830929255f9e5af9523aa465f92c49d25322e2601a94ac5ef1e4d60767be94e4aaa324040589550a8f30b3ca3c94f32079618ec318d10ae37094cb8d54f381da3ab2b48c903317e5e5c7ac58e996aa2d7cc748902ad2b1f04a405753a33e27048ce55a5920202c4ad24f1d8baa0fac8fa5429971659e2871cd1328c61f1c2c090e2a7f74fec487579b9c824252c3ac905119661d2c59d49f316562fe1f398bea7f74fecb63913f2f3650a41579087056e242c31797971e3a3d627c3cf87120550a6a1489552391627e3c5989e9c570d4421253fb921e2444374913f2f362414488853b28520b1c48688c312aa4fac48582af23915c1e48888e32e0d44fe89f890eaf3750a4bcd82c7121d535e4838185224601d4a2a94d6af3750a4bcd8905120624349fd8907121e5b1c715890b2aca0ea4b74862f0dd63d64a2b97532d2a2404873807d03364e1ca0394551e49389e4d996ae9c574fd44834e4798a65d1ab9dd6d522ae240a7a0c9031e82455cb6a53fba7f650a4271890f058e626c48253fb921650a448782af120e037414d5429a85224149fd852112054fee9fd94292e76391c482890d10a6515481a8eef1206148c1b38f589c8f50a4b9d890d10a64fec48794551c8e38ac482890d093a240c293891103f248844678e770f163abc7138dfd2696241c0738903120e5154ae29691030a53caa14d4292e762434c3e981d12162414b9d890d10a650a42f692951c1612749fd98931222240c4d988cb278a3f8c1db8eb32f6218a48e990b305e65abac49c905121a3bbca3783671ef96076b9d890d120a214c9fd94290bda2414486849d11963f8c3999308a52b50a49fd84c509863d62b9ed5b3030a0ea4bac51fb920a243424e8e0b228e47ec90d5429ae7624344298905120e1274c4d93f512153a3603493f6b13f5d6476c57c998664524be4546f920a2434461849d1fca51bc70591fb9c6247eab9dc9052e76627c29089029daf1b2c76b589fb13e0b14487574584825caac4fd89f2e8a5cec9fd890f0dca1b9c37592ef120a215c74689b3120607e415b94290cea515cc5697972e7a5abac4fd89f058a243ac4fc90f120a5cecc4f85211205627ec4f8b97229230cc94a8d4d183e4fecba289052e762c2c79d8b1d164a2dac946926912062d548ab8b6324de2de479f8b8f24f6602ca4f8c3f18a65d1cc0e98b924ae5d245af95252fca309c61d98013112454c37586e5250632b46418c8f194a55dc76d942928ae3484bcb8cef3126542463697e6a8531bac37389050bda215ca14873113121cb435e92f921ce3e72a14c90528524d44395872f287a451c1b384971eb160769fd973b098a130c7ac589fb13e243a746c6e71d19627e9fd973b01ce627c375981d2f2e515ac0ec6e70dd64bbca1c97971d5d627e48582af23914a6611b824f04554a5637493faae8b4fec3748910ae774fecb9d9745120a4a5494c890e9e3b1e2c1a68ff2a533241c44181f928aa) (ReplayFast.packedGroup 6 0x3fdacf0d0b305e64574481890b28223dec75999830c7618ac41c883d1fee1e943cb871f272647fc3ea90e0a5d355bc974949ab2670f8c1f385b50b7e64cc48159df8c8252a2ceec05300b2476acedd0853319676685982f32b2d5e6e722979ab3af3deccc1c90332f218943158eaf1d6611fc1a899832a4d643e843990ea8bf24447789196a56b227448155c3907e570acaed95d121a039c826552b93521a72c70c2af31c1374e480824f0456374ca955127849e08cc1155069880e102434e595da7ea242ccae890320d2657407391272b6204e495a979f07ba2404112824f04aa0f9c1f19781032605fc0c08187120616fcc86891b0602517cb48890905da42e48008fcea8bf5d0c17690b9118264da834c1f903d65d0aa43c9030746521abc0d2d1260b4fd448554dfaa3a537a893d3f507c60f9c48288cb0b6a16acad8995d12064c049a885bb12164b44ab28eaf224e0adc84386250cc23deccbc5127a24e039c98296510cc218947dd904d2f016576488995d0f861f04a4d595db2ba242c0739119055e24442da85bf118241a4323930523fa1264a4d5721ae423ab2caec9110f6e16d42df8911120622748d550a5921606dc85253b58d8e4ed2944c1eb32ad656e96b8eb2a77f515c9df528798ee32449439559251e656c94455c3ab86242aacec8c12b3a268c8d44e01aa9a62bc65159d58f6e4cd44855685ad0a213ccea89070f32243c3368e0101ee6574a2f903cb2bb213c70087990cda191c35f86c10d8e6574759545f8c8e230497c849326124ccc485516b86ce413aceac3ff33aa45ac47186fb07fe517c33686470f321a1c6fc884f0d7d67566f28de125dd55b62978902a8e30edc3a688c50dd251c4ab6598d92163ac4851998cb3a70d5c0e9869cb3a3584cbad599ba5de666ace7c5ed20a9673648782c72395417e48490511c66417ab45d68b2099672e0f59914ae5b24241f5877f0baa0ea4b969176b3930da44278f8cb38f41b4aed55c18f425702acac90b055e4212cbcd9790d3d51f6488947d2b29504e0709412ab6f56dc466890ca5e3199497851ef921237b46f98f650dd247bace2c3550bb610b2ce1c90107be1e7480559c19d5e0d8c98159bf8f52077c7d959bdab6617548224e6f87ba39ba773cee7165e4a3479d8b0b12ae2cc27b6cf6d12115ca62aa9728b033606448159279bc6649aa99c9090f1654cac46d88d121163aec75890aa49b3ca4926524784a61ea43238fb29e533ca4923566da9e659b2c17d82f120d471e8e3890eae6737bcb99573d8ef65cf2a18cdef286151e6a3c890eb03b37a4c0e5625ac4a2402867c6a1219d39fe73f8906b06b60d4485519d922207ac91054cb8cc60892cc7c799331d4ea69d494cab2330abcc8c4fe98f723fa2a72c7b929c94bfe1ee92feb0ff1b94c3f5295a52a240278ecf1d120d50e62629438b16f62dc4835693ad26243ac7bc24931ed619e3759866b1bf637c48858fbb1f6242a9ccd3991215638ec718910a5934b2448457c3af8624228a5d14b120d37566ea8908af772134bdd57c78dce5f1a80ec911203a48828d5c911235626e48ce5211a4222412cbad975120d409e8138910b2bf07cccaf59438986650a80dc9052036486ab84d70912115a5637a9694af571bacbd552af8dd64aba91cc79124714db69b68c96b127624caed559dab3a24426d5d6a1073a3d4a834cde51bd6244446090689b5336a46d294ba9b5f36bc6d594bab3771a3460f53ab921633bc9d559b9855e459ac9fc47b327d66de95593952bdd66d6b428eaf091a3e12c47d88f121159ceb6390072ce566ce89a919eac3f587c48359b1a5963acc31f9200a92b0e5ca4a572daf3a5cb2cd7c90f207a254c8db59ada8aa42cc4369196b357242c3db889d26193c6e78d8ca1194666a68a98c6f2535669e184934b12096696932890f32a62c9458e82cf2d25668e48196a132ae46927b7d4551ede21dc91059a19d8245faccfd3e31e196676a46903cb337126427f599991821d12ccbc48d08f24e5accac9070a5e39facbbc28732ed664e2a585492ded664636391e8b31f1ea43d390a7045566360dd91d2a6db3264aa2936cb31718ec7d95187920242bc75983b5230d42de480836307e642dacc4cde3324e12643eb940eb30f0254047598592062274a0d515da2ba240acc1c4090d31660648593691f7965fe484823d00aa482acbed3391d6565ee0d795f6b2f325d434d515d87464572cbbd4c71f7965d677289a1223d65ce46583b72bcd65c648792eb32b165be2ea8425084e0d441d192caad7708f4b5d5475a8ea2442cb6c91111c61beca3ad597137e51d2cb5d2ab122165a62979967913a46b2cb2c90f055a4b0acb1c9030a5e240c24385d32b7d65868f68eacb2bf0154c7c595d8f32230432386fb274961ee48888c330f5532e76894cab2b7346468495092aee61746535107a20e240acacd0872391655e859889d2e6d655648383dd2d05654ec0391712bb5654607384c7120d5246a4891c89e93198c7a4594f857a0b0ca5a594d8ea61d5c48e594b9ede231491054e58c4a5392ca4c78326715a6e427969ab28f454c6375945921a213c98459438a823d82ca0c64711823d943a24dc592163ac40dc8dc4b27f174ca75593da556242aa81d503205d64ee3cc8fbeb273328caa659378a5e538aa75d4eb1205)) (q (ReplayFast.packedGroup 6 0x4acc2da85bf07c6240cceb93f51215675eceb8910a5674acc48693c52b62039c1ee83eb120244dca4b81eb0302557417682270466376a9e2c3e3120a4f142da85bb32ba0f741f596f5120262b4967956f12054b3e48285b50b3e16aca4d94570c8218949678903290e61bc7bd99791fee20e441e87a50f2e1cbc39693a0b27b4d447bd576ba10e420acaec90b055e039c8e453c581ce4f14cae92b3121a5dac1f383e307d607acc9e890330de0f7448098ad2b623eecb7a911d01ce3fe44828a831e722c749328b2532a63b9c5b28b6b16f24f1c93492710b6a167c2d585bb2556521c9fa99591ef663cc67694572f2e125c637901b09f20dac1b0952526ca502483453c592160abc8e450698c561a52cc1d98313521f2c83491a4b27b04e4184912f212e64f2bb5d2b3121a5dacb6181390612240480e83f307de4aac48581eb212d5daead8976b256624349c1995d0b6a56c42d585bb01ce4f140738ff932654f164859155278a4674b02576b92020fdcb02519da566243448582f3233a0abcced8ebf01ce45543cc866331e54ee63e793b8b2672414cae85b52b6216ac2dd80e7278a581488e83fd07fe198c95598f332660edc015976b06d6240c7d985812b6964ce9e2890531e60edcc998ef112063aec2c0964eb2674f14c798ded203a56dcc998902a56756c4959946f12225814a378911256665742da85ab0b760fdc1fe83ff12025b0c4828fe3076e5e0499a97cb12154126a8e94e4a56b24147f183b7119612749e28e0b1d664b2c31f8810af97232c24e884f2f96503aa37d46f256656c41f59604a8df16d42df946f12161edc95a91aaa8df0abc073829aa567039c2df95b10b6a0fac1ee8901256651bccae8b1d1dce49a45418f3924ca2c94ca98b6524e2213c1f19025248e0dac1b0904932ba0fac2df95b10b6a0f74480884f204a491c1b0911d07c60f9cbc0946f0b5616ec46096191e221c047e799270932531ca0799890b760faccae85ab07ce16fc2da83e32b620f74480946f2f0244744279025248e0d8446096191e223f3c24c940f1fca557448182f323f53f964828fe5076e4b2c9825989a35666247ea5049922207ac4818b5532424124157923304e60a92824c90b19da4004cd799592936515cc5d81391fd256c44888fbb2d2231bc82494092a493f5648582af1fa947ee800890a9e232304323884f29a646a4859955d120a4f1424e9093281d4acec568f0f122207bc9598f10a8df0facb7a864732ba213c1ee890107c60f9c2da859f2b6216ac2dd85bf2f02409488e92472f760d84a3791fb2f7a242c48197252002515c35e98f32f7a52cc48551fb920a232c8fd54b392060e8ca59546f8c8e213c4608f7d1f5a4f44900849928dd5c3e4828b6b22ae5c3aadfcf593099467607395b107ba24041f59739233a31bc1f183e70b6a16fc9fa890b2b7e07ac11399df0286083cac98dd2b3bf039c8e499af0f16407c1aa99df1d765e5ca4d59df87c60f9c2da85bf1d5a3ae47ac99df31ce5b1c7789236ab270174ac955bf92221ba4c73519da7ea467448283dd15323cbccae8b1d24ca2c94ca98ee716ca2dac5bc93c719da242c93492711d7a16d42cf85bb01ce56fca9252e98c563fcaa92c90507d65bd46198cad07ba24041f183e70b3e24446a698ad183e240c5aa9487229249d4c378b5f28c63acc93d917f2a4a408cb3c949f187e314cba592832ab24ba49688d011a424dc4a849577194a320c64752e9922207ac1f183e70b6a167c2dd956f28ae526c9748ebb33c2517a8cecced1216657458e8ee724d20f7454c8f2f24ca2c94ca98b6524e20fac4808f37195a0f8c1f38ebd0b6a167c2d585bb01ce240c5aa8c83324256fc4888d4d315a07acb618139225e467460f8a83121a33fcc6795b724ea5e1c427908b25a22db4c0993d131d23cf4a88917f2cf23484b8155bf92060f8c1f392ab33be11fcadf91c9210e0abc485847f1f0a2274246995ab3bf0f8c1f3945729363f3ccef4dd383da36841ee890107c665742d589051ba63d34cae89051ba60f8c1f385bb0b7e4aac87899e733ca515a878c8c521e2240a7a6c91128be3bc4cf3994b04164674a2b89032b263d347cf920ea8df3f3c84954b392063c9486188ab107a52626e9c90d07c60f9c2da85ab0b7612746e998cf1215374e486884f03da36846e994b31efa51baa59c9111de252ca6e9cfad2d55675e955889d235564ce9e1935126f9679e1f595b11b3e3d440f68da107ce16ec77899e7055e242cc9982af1216421c1f581ed07c60f9c1ee859f2b6242cc176890333ae24040739137292e01740c08dd32141675e482986f290e675ac99d3e728be2414462993333ca3f3acf3c3eb2b6207b41ee890101ce679c1f58da11de256c46cf8f5103da5bd41f183e71d7a16d42cf85ab0b764e74cf093e728be0ba443f8fcf2f6e3d3480d8f951cae0edc397873333c54e760f696f51d7a65742da95b10b5616ec073994b239644fc16182bd273a07b4ca596f507c60f9c2da859f2b6216ecc9991971206521c8598f7130de3dec759937d330618ac97492390d3a1f2c2038f52a73b242c17992b727ce240c17f826d27864d448e98f7b26fa401cacd9239273a08ec11999d31236543c97d59e7920a44dca4b805d2aba061c0c08dd305da246c15e9166b3cb599448159e39ef6) (q (ReplayFast.packedGroup 6 0x205c8da57e7920a2db409c8b55172e5f9aba6d74d2fc93f96ac586c706a23f92c30c4e9099e2c7459899fcb2df4244cb75525920e2e64a9297e49f4f3bc47d39860aa631b94a984fa7a57a3e9acfecb25300d5c3ec0596792a4a2e5a8dad1b5121563a64818b5531d25f94b878139172d665e6f18de71bd61504ccb59fba27e66bacfcceb91f0a470c75699f7a98e4292718ce311c76402acfac8c10dd22242acfc0e700fa567c48159f3831a065c48d5601ac02242ab31c4c72cc545569759154aaeb44fcaba4fbf8f4e3efcbe859f1920e17cc82a4fd19fa2241acf7c9090dca4142cf6c6370c425ad2c28c5fb077a483a87ecb79171d664e8579992a49f20b4418891ca4a34f5496757efaf0e5fbacd3c907121a669c8d1966b1209603661991493019468e48881392a1d3c9e48085fb1e4d669e483890f334e2434079816d2345669e488890d121e241c81e890900ea021403e966b334e24143c581392262488c8598e851205468e041966b31522412742c90928424c94b634f53965e2cc428c851f1239537e6f089030baa5a841ce848523494cee60f949f26755a8e1d4842ca62f240c2979316a6634b2c4085877b0ee243aca6d0af1ba54cee6768c33229230fc93d933ab0ef0b3cb494ee99dd22402bffc90125965ffcc3b4f0b8b9e3c2abbdc5db12065a84243839d234967aecd584471ba567a603e99e926ae2434cf4931d1f8a24029cdc9010f3a17cc748939b06d219b433583b92c4a672475759e980fa01d448793f5121605cc480817133d259ac48299eb2b6217ccad0977b121a5dac841994d26625a8aca6d94d02e24fd448599e92cd62414cf595b1120217ccad0977b2d461e743319670a66324042f995a112161e7437f86fd0df24cc48cb89031d6642cc31590f931d55dee488950f0612242491191310f165deaca6d5b1120217ccad099eb122259ac48299e927ea242c0b8994d29be543c1848909244644c47a954dfa7ea242cad899e9120217ccad0994d0c5616dc4878173121a420c31f96a3120652fc80090f929bd5a8e9fa890b121a56c40b899e933d624042f995a1329a205c7e296a3121e05ccbb590830c562c747739269152e3cbc9328b2532a62d94938966b29162db4a368a832f0e3a14b3c927322fe35344888d21120a32b48b78c83207a0afc4818b551e7a594415a8c1f293e49e4b48901d03d64a24180912b234641ec48d848724a2625c5858c27249e43f4c4a9850ad23240c48496912e85653648090af1d66374c48159ebb3d24fd4cf599e902e601f4ca659eb80fa24042f9890b121a1edc46094193117243431f8e7d1cf63c0aca6c90f12025d04bb987a706d218ec7fc8fb2ab3b56744884dd38baa374a744ce8932f15c5e64b8c9904365c5cca64f1f921a44fc16792050c7e4bbc78f4e0d9c1a1af2c99c90d0f6e604aba0c90f058a40f2b14c5d5290d3fae7599365076e15eacf4d9e92cd6241297dc493308157ee3dd95fab3d367a497d817300fa243c48087a706d217cc7f583b926ae40f47fc90c5058a58a297dd3f5121642cc97d55fb8f32191cafd92d12dba5d0297dc90d0c8e2064249884f25f64014c9959e9b3d2622c9fa817300fa24043d38feb077217cc1b4890f26ae65647fc9649216a13142619434b3d34fd4485890d33d267ac3dd87b92609622e488830902e205ac041807d315259ac48080d10f4e622c88559ebb3d64fd4b92890ab3d7213c48659e980fa24043d383b91fd54bee486849332894ebe8a993aeabf71bf4afd53e98bde4fa2a87c91106124072ce9c9030a5e4382c54d8a91221635624798d4a2c70b2c8b14f53a166573a824ceaf20ee4122cf1cc970436326272bc4f709da5a328b1c30722c53e563999200a36b46c44ca91b4a73b121c26559e58be65682cf3cb55303143c6843930ca67b4cf44804f4d87724d1a99dcc532675656eca68c98ae07240c48486f1113e5cb2a2fd6c9229e5442cf0c90d319a124cca291d6ae170da4b8553718c465a82c73c7c10c864daa6e9c3a32ded564e89f91caa6571c0c99559df9efa5672a5fc39d297d61ae0d8986aa49b51ac5aa8f3d1e72624cc74890324a24934b7995111d8652eaac2d585120552ce12f8ceeaaf755ec4874f0b8bd23c2a7ead13f335d441e48185d3220d631eb2498c69ca324042f983f7273539367268e50a60b3abca2b9438a2a32cc45978b8117065bcc2c99150a25b401ca6387d9225a242a8fdc90104a61c14c8e972710f6220cb4189029fcb26a434c4e519ca24382bdbd35f2f6d6626b6a946fade651ba788c7a90f4208aa94ac9010f4e4a52aa5c5ed2a95486e90d8e31228d577642795dcac33243c0739154af9756dc4609220a6d3242c9b491d0a56f07ac95b5781a64a17841d4898b2de13f8e48782ad236d51be8ab9511120a3af4b648eb0ac9f0d742858f5ea2df065c165916eab6b1ba4a608908ad371e9c32393a50e763dec1dc94572d35633641598cca33b515409c9318b17b4d947b298bd1d6564ce48895b71196488c09c8904a0d3243446586472409502677882e8aa4b04e47d3c90316aa3e9a9e3ceaf0c825ad29d0d4550a5e44baab7c905092e17b49b2901aa59f45fc75e936cb2bb240c44f83a9242d376e89285ed1f5d44de843913f23954ace1f392b2a11f423ca5853c5921606ec14197b2a567) (ReplayFast.packedGroup 6 0x104420c890f297a175448154bdac7a52f48928905077a42d61b490b4a6d3401c84c590781c20a6c157890b0f6e641abfec2412d7d4306484976723d5595e3349656a5eb17ec97a52bf81ce40daa26d2eb23894bd61b487a125e9592e58e917133f9366ec90980aa4af1e44113506786d607847d95815a57a44baa2fc18f2dd5682615e82c3123567ae99c99eaaf0f5e1c79e5713ae26242a98fc9030a5a4c7ab5ac6452d696686cd0936cac7f191c427963eb2b7656c64b52798f6e64dac16c23d305949de93b92792a7a30faa5bd4b7120163a6481890f31d2682454b8f2f2bb62404a9285f328be6824ae3545fafce5bcca2f83dd2b4163a6d048a971e5e576c585890131d2605475e8da920ce495c58e95c701c2366ca2a89052fce04e45c08b832c965444c5b944d0b2613a42738f49335e0b1c08f92bf121a3da431e99bf22896826a2a9a09121a430454c8f2f2bb663a4a9297fd26d20fac85f890321822a6479795db2ffa54941f585d52f62601448550bf920a2db4bf3813903422e045c196c9217e240c5aa8b972d06162c0a5816716be5f9446d88e116ea243cc0880e10cc62a0ca26884f1d863af401c8125016600c4a889199239a18f49884ec3909e5f9c5c089051706059c48196c91d62517c761836121ba4eda988c7a926215ec6d0498ceb4172d54c905369a1822a6479795db31d25ff4a928b1d26d20fac48185d534126014c67890ab193243446598c91fd5601648793f5055e5244c6557fda1822a6479795db31d25494d04890d16165154bfe8b1d26d2495c2f6849d20ce60145978b31275a4f24c4b806b026a240c48799af2c0a44fc4659a0b1fd6254cb4380f90c7e5ec494c8225328a0954485970523a15ff68608a991e5e576cd048d9b2a4a243ccd780e102364724157890b2ffa2a0c0359557219a58147dd8fa71ed2023404589091d76046480f98cf298e0d3420f841d33462412bfec90f01c2430454c8f2f2bb64724157890b161663a4d04946b155e2ab4aa18f3708c6240cc67945f920a517cbf350c1b4122434a2a90c134122434a2a813f26314306860813d26314306d0490c128aa4c6448655c9909e5722860d0c13412243424e8b0b28aa04e44818907316e175426384c5121e5ff44819455027262dc48395db1e72683454157fdb1d25ff44819455027262dc4838f39150665ecc5e57fdaffa62f4999944d32b2242c58e948724ae419cbbb99ff25a20e7479285690c7e4c22860da09121a51544828139027e04f448189072182241409c8907120604f409f9a09121a5154c5b84c7121e3f1481e908326660b2c15f82cf056a242c58e96af26d252748328eacad5f241409e813f2d5e241409c890715065a4479c81eb2256576cd0350c1b1d2576c79c98b91506243cd06d8bd32f7405c83296aeb17b191c3d398bca89b243c167903ca0cb3aeca5f92eea6d3240c58595db24ae5f9c8a89066ad5f094c8a281f5202d62f61b4884f1f656046585946b30223cdc8a75a09b41266baaeccf3924ad6826d0495d915323cbcaed98e9023a2c2c58e9257300a549426390672792240c2ea816f22a25f9cc65840530aa51542f694ab165e03ec07c9897275a581448498bd121e58144848f6505865a1c94c822704865abcb7690b326d15b2eb6591f0abb36824a2a890f01ce254ca4898b712056826d048902b4070ef485ac7a7088968269c19a09216a241409c89070baa3cbc54c83dd34062c2c79d94552bb21e8433193b5121e40f4a9a82c70d822c74a889723164a5f9c47088db300e47248619777055e0e8c792890aabb3682479c8a8300d642d44828139120e3cbc54c9455121e58144848fbb23920abc80f890b069a62dc2618f592e85569e050942aa0ff1b04a8850b5b4123ce45418f2f1532680c5858f3b00d642d4ad985d520fe569c58e8b250f4e576285ada091e5e2a642fd9a091e722a0c7978a9934062c2c79d904d163a2c943d395d907ba0da41de8445082a42d431d90531f6542d62249455215e4d9485a9212abb35494c03806b120e06148c8809f01460504aec945520a64194a65942b1ed141969d683692a6a1acc7bd90e720ca0ecc22383a30e4a47cace6c90f056e6732d04cb0b2bb663a4a929a09163a495c833890322a25f9ca268a99300a65ec2ea93c9275a6834487995923924304157890b0cc61e0ca4397dab41b019cb029a0ab2f7576c7d398e91616682458e925720ce240ca268a99300a366c9e493ad121e01ac7b4995923920adc157890b1f765abc9bb997b0cc652ec75f97dab417243c8e482af2d5e242a860c90f056e4722b57c909115e18bc7b296aea89b576cc748b0b34122c7492b906734065134aed952531d22c2cd048b1d24ae419c48191512fce680c82987a106d20fdc2f693ad25ea3d22a26d44d121d5b2e80396caa89b240c8a897e72a4a51340fa972b0f224304ad8806b0baa0da43d3930f20a6682cbbb50c183ea089412990c0a89b240c8a897e7165e366ca928fa722f24304a26803f020e4762d05c63b1f6543062f683690f4e3ecc31d86412eee4304af592f4a183130c8605a09921e0b1ccd74d9b9b36368c7d35a07a0f65f9ac04c3eb301168161f59682b0c32c2c79d95db30c262e2d01d13f20795ff627484cf163a2cc4bfe57db9ef65f6c9f65a0183d6403acffc90b0c56)))) (q (q (ReplayFast.packedGroup 6 0x243cc9b88e3294256c4b0289090b5216e448587b71f623904cd7884f1f323c4ac8cd2c3209664647209308a943191c460993710f6528439d8e21274a6664cfa88e30b5216e446f88d910ce242c3db98d72b625814484977d1bf609041139639109e53bc7388627268a46c4a34881330865ba4867584386c21ad4a3c98429bf7242cd06862f28ae3abc9a28dfb27b153beaf58eaf120238146ff97fd0d655286cfa993711c621ec433890b2b621ea43d389013102242411487910482683431791611c3a3fcacfad93711c6635ccfa87a9228a58e4cb859f5921e421cc9b88e310f6191cc6b88c10e763884cac91b726ce4bac75d916b1d5d4d9eb439366a3df1ba47598f6523de38b439f5937921656c4c9b86fb2b6964de3db88c1326e240aa81c49932861f54a074eff9dfe1ea4a815617a166585ccfa8908ae775ceca5058d7b1ae3adca2b94ef29da07dc8a287a9343a2424bab8901086645cababd4ef29da07dc8a287a9343a242437488c10c8e3d5c9d2890332860d84bab54efa9da07dc8a294ef29da56c4d0e81f7228a1ea448782270f22368448486e90a8261d409f91731f3e476c4818ed1113e64fc9b499aea9df2404923913f335d3686c6b8eb728ad635ec6b83f3120237fca7681f71b42367c8a2971b0f52413ac6bda1d12121ba475b98d729da07dca7787a9323953bea7785a90b72219c75b8f7d29da07dcd0e89090dd25f1c75791731c66240ca86936f238e24042198f4aaa1b650c23b8f80b1af242cc6b8eaf2002240a7a5cfd51f1953be75b8f7d343a242437488c129de240aa76ceb707fe3df4d0e89090dd2238c46094ef12056876d0e87990c8e687475b83ff1efa1bec1fb890132be2414a7690b30a76238c6cc8d9f1e963684460873b33323e7c387950d1de2240c8e18eb729b2401ccbf51c3920a126c2f691c322096876ad88d991b3e52c2d0dd00732c1453eaa18f37229e4402d0ccf7b2a565f6ad0bc90b2b26685a9f2d3e52395685e40891fd050e475a8e1c4c3238615448d358dd909e6372b90d2eb2e4156a6b6395a8a0fb3f2483e86bcb42b401cb63593fb27e240ad09c90725de62dad08c0e732a2528ad07c0ef01ee5722d03d2c3236e4bb489f8e0aa0b71b9c82d569fa1965a7c3c8822e9d5b243c1639692a0cb244437488c5204d57061fb88e32b8160766f58fcf303952769fa95b11fc15abe1fb99f0a90f469c4c89182b17b0abc0709166af275e4c4884fa99c3e3ea2ab3c90b113a1edccd58eb31352559acbdc90106c617cc99e5a0d8f7239c473994809f4f240c45780c9298e368c6cf862f32e25802706ce0d0d6558b633198f2a3e70e9c2c0874d23e557de0d895f6b0a3614448254e3965e2cc46d4851d287d3fb67ac98ecb3d70b1c8b34ee9898e459a9c4c903242a46942eb90c2a43b1c1448853e19b3e36647a78f0eaf6f3abc23d97b6b33b66744875107ad42441a73ad92d121539be09c92431205552e261965c9d4f3a9caa58e6f2a963a9c381890f05ba0b6c16c914526de1ea448083b91cea0fbc4838139233a2414481890d0bf650bc9f0920f058a487273acea72a960b749b7890107721c0ca2a8e752a963a9c16e936f120245143d483b92886241c2f986af231139d64849359120539be73782dd1bce37a473a90d52712647273ac703121e0b64a2a97272e56094c4838791044a01ec73a83bb1c36241495e8903332a1754438887910ce469490b84272f3a531c7e697292706622c8524e75a8aa4d1c4814e6f9202400c4815071a7062432aa5d54b121d44a648486e92949552e75382dd05b65154aa5813902865c9c48289010bf64c64894890d1dba414ca2381c529195a3648285fb092e44a2aa5c9071d4e5154aa5887b23f639cc2f992ef2a5d552e48382dd2e62552c480945527062434b46907110e25a0c4815071aa9624049c1890d335e44fc48385f31d4e0b74a2a9071120a04f4761890329224bbcb418e6f210e0abc75d8e691cea236446f890b1baa137c774982d0f5257b4cf5532192024f449908eb2ad1b3df443c8f20aa974e0ccd7890d1d4e0b749b78253044a01ecaa5887110f241c44828903257a241c46f88d92e561e4489f968d05ba3a9c129822500f6552c4389071120a243495e8ebb09321994757568dad1a47f43249381294a4aeccb7890aa0e3241ca2a85ed20e2460c2ea8902a0e366bc97799fb058a41c473a554ba8aa5a0c4814ea7a8aa1dc43b78ea7121e1dbc3b5877128aa199c33489032a96039ca2a87710ed61dbc33386691206552cba0890d1186515499a8fed29c6242a753c90502725a0c48155f987424da2aa5c907121e552cafc94912e82243415788c324f2242a754c9010f3a3c9a755ceab1d523a9c75285092c5a4832ac5c78b2b1565a64609968a19b20fc9ba5401a0de3af4a0050dd9f7a531c8e18eaf1f9e4dac988d1d7239b42cc1799026a5b722748cb4f819ef63e04427836125b53fb648799d51fda66bac7dc90b113663eab83c3eb29e93e3e4888f8f13825c1a8cccf7d12215096a1284289d875154c5b89029f2b1cd47ca5811ac56265cab15805ab6e230480e57b184a601f40f582309f27125c7c954899bee5222accc9110dd2566285fc1f90dd2465aa5ecf652839642e15f990aa6d324249b496c6b127624c58585e11205624ec498f391506) (q (ReplayFast.packedGroup 6 0x56d2ae1d5c312156336c66890ca9b7536c4864e8d9d1a241aa18cded2861427e375909eb03b3794c0e51a1a34224428f9c3b723e5419e89f9066b32f1efcccb55db80f65ce2cdfd13f337d3fa63308fe8a8731994a1c58678a4a619aa44cdef29113ee67dc95db2ca22e5cae78ee72dd22c72ae7d4d12b9d3ee6aed9651172e2c2c79d928d1f722d94b3b980b16aa6482aedd5db2ca262e4cd255db95323cbc93295db2dd2592acd2d2652bb66694b2558b9b1720da43d3852d0a564c143208fb3121e44fc15b91b6b173590cc5c52df80d62a5c7979265120256c4b2892df2bb617cc970964b2e323aec330930701b63a44ce6890ca5bf01ac54b8f2f24ca4a34b288b9725be573ac63d09b318d5c2eb858900a97f52fc8244f4baca23d2a9cec4bb27c64e72716c667338f1be4a72545d8cc651727a5d19b12223d2cad883eb07ba0f8c4808a991e5e671c6f58eb90a5638b4958890e9c5b49949468b97163a60bc5928e2cb38f3d2c1f5919b12220f74480824107ce56c4ce3919b2d262442ce3c90f315a5d0c113890b2d0e55eac19d3e30902132a7a5cb970baa3d2cc198a991e5e499494695cf0a4245f2c19cb973066573c9468f3b338e2c2aae7cfb92b9d3d2e2ea8f4b3062243c15b92ec9e972a6479792652bb6592c25d917d1dca14b429584f309ea24047a587a900d637fc1aa9077260661dcc9d4f4bb0ee3ecc3209304ad2707e4a8e9744b38f12ecc184ead87ba2a62ca9c7032a59466e4878b55233538b671699532b9d6696cd28fc51d5a24328cdd651120e14bc8cd84bb317249949469269172e2d8c938967730166484483852f097662e4932964b338e490c480806b1bfe3ab4c839693121a44fc7a58f12a3375944483852f172e2c2c79d928d24d2243c15b8b5516c649c4b3b980b3242576ca4898b89b3749c46cd55cfacee573cc0552bf830a4afaceed80b2ced3d2e27692469b37366cb3b55cf96ca522ac8cd8cf1215616e7979264b1ab24145b5915721f943760588057011d685eadb8f5aac6f0ef446596369c5b49a49388b5516c53ee69348b6524e1564e3239998a903401c86554a9a27e0b1c27c53abb1ba2412ce4c4c30be66722c91c78b069a648ab9dc903075253aad0dc6493435492e925973aa71b33bc9419559271a4eaa8fdc6e9113618bcc76584f8d86116c7634e978e9a38bc77b544d856e5132ab2c90f2aca230474b83e307ce3df4c278fcf1d5e47ec32383eb131a56c4a549481121207ac7879457303a564c42794db09be124c9db86810d061a643638f7b1f721cfc7178e2d084152a6ab285ad11820f8c1f38f7d0b72613c7e7889121663abc8fd95b128ae191ca5498e7247a242c32384c7342d48f640084932479685e1579a16ab27191c91c867f1fed613e2619565aaca613c2a08deb2b262424374890f0c8e0f8c1f38f7d118256c4cd7913f2d8e401c86e98d530b6226cc8c85a92b9e47bc1b08f4aa1bb243c484890b055e4724b4397952252240aab2d84f2b26577c484584f87c60f9c7be959312121ba4a408eaeab2747ec32383e307ce3df41ee890107d6263446095b103d6089cac9984f120614bc0f5890f1efa559486e81eb120614bcab2890b05e64474323813f00ba67749f391db2336081c9d291d329d2480286ec905093643749c5584f9f9e3abca2b98e72952242c17991d3335e213c13897a72479564e46083e307ce47ec48795b1223a191cac98fcf1d5e515ca54984f1215559648195651da62414768813f314d564e1f183e7120614bc7be959305e6126448799f901d24fcaac9d00112153c0624c94daa717213c7d650dd9216126c157884f21b9466e43593e723b63b448d28e41109e5112bc7cfc9123a211435e575d9c0e5d7286ec90b0c8e3df4a07828721b947ee8fd85b90b5a5bd448497312c6a5e3c48551fbae6247ecbc7c90f2d0e4ccaafec86d10ce54ba8fdc3e307ce3df4460890b23f6206448784932bfa66ba8fdc90f12160fac1ee890104a656c48fd96f512125cc444d978f2c72573ca83919b03ee51e47ea96872716656484182b70c5e3c029b3c4c726655aa624c9040b26f00fc814523d8c8e1f04a408661121244749bf58d7b1022422755c5e71d55466e2d185a92c6937fe12082289d2f3a5c6ff890f2336635c3d4923d121e64dc15791c89bff1c1437d87010dd23f3caf589091bfe213c48092472d51635ec9b890f055e3a5c32398d711821cec71093671c0a47247578ebb25d54d9e460890f326e466c74b98d726ce613a729ce531e254d9e9999367335d613e323873b1c42213c15786b31bfe613c757523dad0e4512c27cebb25d647228cdd937121e3a5cc6b88c111c60fdc1fe83ff0f32466cc27923d12023df475d95930a5e240aac9d4d3055e4bacac990070c8e42cc3ef967b342e405c249937f9c1a4dfa74bc8c10f861504c9b8e972c2e243c6f58de7109e649c24c94c71e26503c14387db055e474274bc90f0f8664dc32388c12b62219c46c88df11c616e42d4887b2c0a242474b82af25853a5e42784991f1a503c28083611cba3a5c84990890f521cfc114879120bd64de48788c12b62242c3db993710ce21f447185b929426354b0289091f325df43db90872a2a540abbed77d1212191c1b0862f23dd3e664879937294216a42dc8f99210e4b0ca8a8f8c9f33) (ReplayFast.packedGroup 6 0x3cd63ca87790ee9388e1ce83e30845511e0e294469c4b010427c5849a5de6152bc8c74b31825e42d07c0e1207961062629840a28f1edc4889147341e612470d8e251c4607ac4848f3525b9388e3fe87b71222451cc249383335e09cc13b9303120e386c7119a0f0ff21fd490f90b307621e649c488e12d4d4e263cc89030cc663cc7fb848527116126d07890f0ffa1fd496899af058a6122d07da0f25a23ad43db891123ca24141849245120e451c7cf87ff0fea1ee49c199af209609dc13a836725de13e4bfb91251202442ca2a813d257a3da48f6972b243e0814a7a916ab41f451cd0791471c4a386c71187b7122247944828309248a241c4878f9f1bb21edc48891471c4a386c0f589091e6a18bc3c590989bb35cac90f95010f22376448190b3335e09dc9b4823305da68242ea91bd1e49683e1dc8900aa03487c48190b3090e54028f2d14723ca491448387bb0f72378482598dca3cb0eec9685245921e491416299aea48b1edc4879147248a24141dd92d11d6a24449ab87f506ce479407b9a0f01e64bcc4808f692bc2491c11251e58f6e244481e827704e64724922890526ae451c8f281411ed20eecaf1916b25a147963db8911228e1eec3dc92211ed20eecb3591e531ba04248225245921e1edc4889357228e3e7c3ff87f5137a0c248d18139121248849138f3503f207d40fb999d291a09dccac91c9260609749688eb506ce62a48f29245200e5b1c7e591250ad6442a8eed5cf291537f60c8816100b646fa707c907098a5f3a8a3d147335d3b5e76b9364a28f1edc4889147317609cc80e890903f2383c31792232166243c16282c704ee1ff43ff87f90f761fd44de81f703ea1cec39f87970f4a1d343a5878b213237f43db8273203a488c8598911317624240fc862f21320e844814dfda5a2515c1b39431276e5f646fe87cb107a63048ee90c3120537f61b38eb51fe637f427f8e552e4259028a3ce0f121e0b1413a82730ffa1ffc3fc9455228e241cce687bb22ea1e64b1f951d0e7545d63db8911121e3f144808903027a04fc8ba87a9128a419c8b5873b2bce4b440fc8e1f1c52242490f972b26ee1e4410291ed32c21754211835725d647628bac90328aa1edc48887bb0f7245d416b91452e560894b4882052ee145d690f81f903d607d47b489092d2245e4cb88eb522ea18bc7f992d1265a3874a9451bd920a06448de5147a8aa243c162827504e61edc48887fd0ffe1fe43fa8143027205044818905228e486476a91250bf61604480962d0f6e24443dd966b1fae1edc48887a92bc6447485696ad1ed224249858eb533b93f5e8338f8122d61cecaf38fd71f5207e4484921f2e56510c3c8820532c256b4baf562d8f3258b2ceec3a125a1383e70799dd0f6e2444bc993ab0f4e2404c56945504e653d46dd81f52021383ea308906a9eb24243d4921f2bca64748a290b312061e44a7a917707521754c7a8e0f27723d94b5859dd8f325e4a9d5c7b7122262ec0fb81f520215e4e3fe87f90e7609d43db89110ffa1fe40fc97932582579c48457938f6e24440fc8273121e0b1c3dd87b92f263adc8085793a5a23ad4bc998152756241a808d011121d673648285ed228d4c0e7cf83b90776240448281950272442a808c2b71d313a9648183a9115e5e9274fc84f0c8e1afa95cc2c725713a865ba9428b21364247575763aec62422751c8df1d463a8474f8ea5202249e2b85c90107ee5c2a7dcd651172e3ee49818b1d24d267345858f3b164a6774b49980715324eb49e491511e96624c2f9890f27062434290849d30c2684499998c912153d2e5b6926f2cee602c87e8b5525196776b289303163a2e5cc5c8b5524d567369818b1d24d26734b288b9729a2677498199cd2ca2174c7a5919b12223ee44878b1d270624344c8969315322a5cb2b96af1df214b429596a11f2e41dc1aa84bb0c4a3c8cce092d12d693e5e485933301c63e5aceed8b933b94c0ec3b8fb89e5f3cbcc0397492c2262d2ce6cfb9339a61dc58e59cdb39a61dc7dc59cdb39a59445cb8fb930ca2a5cb498b5524d55a4ec2d8b252e92592c958cb0b316967367dc9865152e616cae799cd163a61dc7dc59cd964a601cba498b516164f4cb2552df9b3624227dccfb9121d366e31788af1c4e5d0a935d26b1b353ee67dc824125be466c4889605044e07e4ba1890b2d0e55ea748cf432b9e6776938948b33b93c7e1628f1ea3df47bc484510fb0b6443aba5cc552e95622662a9888ae8f3154ba3527798a66222aded5bd24ed4b86ade8c40a93f527c93b59a5a93e3102b3ccb8d2cf15f965c697e49dcf3b9c5b158b99dce2d92934cee724d14a369468b62ab9f4a345b24f43a51a49a2a35d46b1e853cf6a358f3ca4a751ac5b04f399e72494a932cf3924c93cbe7979252b3cf421c89f91b6a11f01a484758339be660cacf6d9ed1d5d3ca679499e6ae53154cb94544da89a243aaa5c52b2a956056c0a8910b3bf677c48857b7af8a5edabbdcde12ef55cb6b968902a78f5b749e353bf9bd64efab8cd719120d55be295956eb0333ca4c0c59279bd6649aba8d7511205560e4719582b09f1e1cc274f018f863c02b57d6af120d62f6c5e890e9f2712e47c952f587be4bd2c85d90b121d3b0e09c8ec2b3d767ac48754df9bd2537ac04d809120d55d61639574a35f22ac8d755b58df6))) (q (ReplayFast.packedGroup 6 0x57869709610ad471e2cb514e879c7a3a1a6d8cb552fe94a1e6379286a27344e44875775aa3a39aa9f9d3f3121d381e7048e072d4536e622e8dd29f4b121cc8b533b9a9a2414a4596ab30164cea8ecc35723b138ae7048e2a9e33381c21557f3afe6348478c55679bde37cc6fb95669b6f3534ab28d4aa0c32a647978b5516be2dd44818901249a617c963cf37301d4aa633092a8abfb0adc11c95169b6b1bec7354ecf8f4a3b3a6d9cdb31b6a40a2a39c5f3296d3e7648281a11f395d2658e969324aa5d228aad693245d5d2e3748890a45f2c7454b8a8328da495491751e5a3ca241aaa6d54d19e54a9e2a5854d254d584eb09953f08c25d6aa2dd8b128b65d2a71fcb752489484e372902ca3c30c1417f891aa0af19247fb50fba05243ec82b54fb920e0fdcbe751dfa3be53ec8f08ed10f2217542115401921e038c9994efd9dfa24228dfd1250bda46fac8dd8d516ae6482904c90f059e66bab51c5d52d4544b617997369c4b0dac7125629ac52240a82ad3f52b624152a5ec90b0f72481a905c2af241548f633098d7121a3aec32092a927ea241c91e89030a5e52f48969209200e1874c8d890905e6240c157959523a6479ca0094c723c23b442ea92131c7e3acc75e9431331a014c8aa591ba4121874803912d12120bcca5e923d27ea198495486410e02635c4868ebb32360bcc48389030a5e17b4a398fc31d661e943cb9431055e44fc42491e71dd21754a6395fd22964b1ac8dc90527ce4af415780e92391482638086610c82482443c94bd27ea241c481852f32361ea43cc991d2d05646e38086610c824824439923d274a3dec7fb512d920648f489686610e02188c44f991b2b163d92a5ec903247a44b4330870103d6242431181eb1212227ca5e523da7ea241cc6b890d1d7648f4481986f055e41849f392bd241703a48e4523d855e55e6b4391c8a7df12ec9f754bd9212562ca5e50619bca37a46f590b305e64184bb1512daca2241c89681bd12121ba48038ebb2af65a1cabc923d120544b675d912d121207ac179823924164fd44838db71bca37ac7d288e307d639aa6dbc2271b6e4042896c6e9225a5b1ccd7512db1ae2434156912d1b724b34a4895af05e607ac3748ebb2af63f8cbba823903d656e46d895e12a3e509cac19175120d509ec56822f12021ea4836942728115dd6787866b2b06241c07a940904da5dd4b694db9aaf636e4abd99510dd244b41568ebb0a7656a489698d7121a39bc37481f71b3e55ecca88ebb120617547c391792a8252727c3c53b120617541568f870afe0ea444f97951e8e3d5471b8e691cce189c75e97b321464e3c7cf805920c624044c79418a71f4e3cb8182250f52545470655a9a91a56a4a7993ef0bb654ecad785ed2b0641b443388713022527448094710c823acc30f91ee9b73039c4834e6f8dd23aec16e8e6f1b72240cbca86231e8d39beabd8e6f120e1ba4ad485db05b25154752917b1dd539be0a1948ca25b635c486957b120a0c248968ebb05ba4af47378db112063c3c7dd8e1f1212188c7a3512da56e242437486231baa240a7abc9030a5e5ceaabcc66b0efe0facabc51ef921247bc7b28f5720a21e44114523d9212227cca883a91e8e48f4bca972b120245d4c92c9070a5e62da88fc49510562042735c78328b948f63c882392131635e7e2890131ae213c3e086431d765a54484923d109e198432194311cd6241cc6b87c11186127429d8811223e241cab289032d065a5448486610f82190c433887b0b363fa4a1d9209324a242c157912ca23f230c3e0884f0c86127440889070bda14ecb4a89092aca447c43d8fe926d6242c179828723a548f64828309247a1984954523d92160bcc95b92bd00f6387c9b588c1247a204414391d29c3f37946f58fce9cd7635c7358e1f120a0c2409c96950c4a242495b890a9c3f39ac24e87c1109e190c4618811200e635cb4a86251212242c179828723a539ae330981cb1af37946f598d71cd6387ac6bcfcf0c861f0433092089cd739ac7f493f51215387e70f98d7120e5594481852f2d06219c2ea87c129b6124c42788c10c8639a473c8e291205635e330981c9c5350c4b7e8eb29fdf230c7f74e1f9c3e1f043218e290f52635c3cc8de931024efc48458d78e0e1ba4c6b4e29920e559442786431c520d847fa87c109d6536a7facff510f6220ca2284df223d3fd63e086431fe938a642786431f653fd642799991fea536c7c184931f6d387e48087a7109e24041b486431f65579e483852f2b5545d6040948cb39b3cf4bfa954330054b6e85992daad9f213cb675327a42e469499396f6a553189495458c792020da4c6394b6aeff1e2cbbf522f92022a5c9179748ac8334444198d12ae430adc1524fcb858a46da6ecc9111f9e51d2a7ace472a7a5d1a885c3dd0be64bda6e2c06f2961592e79c964b16155a4e58e9692ac2362c4ba5953daa7a30eaa7bc90104a653dabb6c9090dee5db2bdac5f309765ed27d5d1250be63eaaba4d7f92892494a92dd1331d955b66a63848712160bccb6c566589865992c66c90d240a633492d4f399e72601cba496112bb142068408dc4a48b2d54481967f2fca455c5b697f4a99b5334a675203ab6e0c2490151e5aaca5a02b53d6d529765fd2aa6d54d259e32829c4c901152e51b492a52dda7a6601aacecfcf2b39) (q (ReplayFast.packedGroup 6 0x33cc81c93db27956456c8a890ea21f443cc034fa78ada3bdaaabd02325054c3660f930c9c0f4ed49be59118b9e6442a60d2ab2e256456904991529823f1448054c1a09624328fbc8df0bf247da775c7a71f656456c8a80e11dd624442979581121a0b1c81e4eeb9dd65304703955701c2645403586471f4e520c7b49247228a532c3cc92090d655306825890ca2db021c8b6591580d62424825890d1fd26454488996920c65302c8ac23d03d66454cc7904eb3ff026ccff517b96163cbc54c9a0fa006684a9ffc6632e553bae4828eeb120217bc3d393ff058e683a9ffcfe927fd3bae4828eeb22f6148470f9581327a4dbc0fb81f528f164f648298cf22f63bac70f89050a4256047038647327a1ea4b459144b27b67ec7d95301920a232c980993c9c3f45ec484806b1dd6387c48899690e0a4dda70fd17b121201acb024eeba09624328bdd17b1dd60b3c070903c9dd7381ca70517b921a0b1ccd75393920a14849c9550ba5065564680950aa3df1e0cbed538d87761cea7d3c13d1f4d584e7809304b4070d7c2249a029d4324145b591571d4154a61f19528ae0f1dfcb8359d1b3a2116cb095287a29230ccb598e471a02242c7fe8cef1a9a309cc06953d250e454c641938ca25b24440f5912cb31b550c79b998cb1fb0d44c7e553b913e63d29b9d08723954ae601c92b89ee7344ca3187c51ee5671e31e86c11e0537e6934927116aa3b9a779d3651de55526aa496411e0a37e2c59cc1f18664524c59530d984e60328d7c8db235d63de15a98f6a8b30d5c2105889acfe4954c07cf371e32603ac4fd89f2b1965361ee8df3329954f693b953d31113c665578463155968363c59a0d2f3938aeaa4964112396626cc497c8ad9b3decb668eb2a83330ccc819418b1fb118ca12590da8525acaa61cc291876530a7fdd1491ff53c2e2978f0aa9132e0ca448b809b6f37b46f79646a51324247b28efeb2d324443db9968a8334524c585065a5564192b9ac90f058e62f288bcc1f313a445cc4451af8f0246ba818c3b107324632d05d5cf34165c3ab51d6d52f9137e66888d132a92518c41993f8afbf55dc6a697deb3ff0b1c0708120ae430b1cb90583786020ba2a85cd4d2a153bfe1d086eb28fd5c860709720a99f5e5ca4d55a38dca6132d06d58b0c46526a703cfe9121e03848264d9b81c244e27f4cfe91b360f8c4868e0712166834ad1583d92222304b2f4e07921e0abc9614d9b9b3624142908fe90f16381c48684f32602232c9a8890f01c260f2a13c89f0dd21c72c1ec90d1ef660f4485890f055e47226cdcd9b121e244429780e11fd22434b4a889f075217541b586472b021ba4460890b2cbe1f0ca1389010342533c480878b07524c94ce2806b01723bfaa67d8bd055e581c08d9305299e60dc1ab90789b370da47f4890d06d624046cd890f01c24fca6cdc90b1b3668340f599ff30e25a84035823d1bf2663cb5198f1017240c4b9a59ff8baa242c7f4890d1b36191c279884f33fd395e48887b71f9e65a2c29d84b2489495e3c192569fd324347f498531cae3fa4486941930f955067048eb2a83324247f4985307c613cc296890d0c8e175442799ff921a13b42739309230604e4c0258539216243c15792c2a5bb2c9496e4e579222227446087030f6e409a7f4cfe91cae244448687b71182227481387012b4556a63ea87d932f1395e7f4890d121207ac72b86471ede213c27693089caf3fa44868e570f72568a72bce57121e0384cac4e579cae2424ad48fe930a6243427999ff283262b4aa095a9121a3fa44848e5709e6614ccff9419220248246199289121a55946db89092b523fa4c298ced03d64524487908b190633fcb9b890925662e5c07093d307ba2a64c2d8b55251a0bc47a195b1315a307c69081eb195a31bc81e991d2e566434b0282cd049e080c541907b192e443cc7e528989e62434cff941903d617549448e2b2e55550648288cb26a23acc1a8835b2a821ab478c5541921a241446593511ef65f6ccbc95410f1e1894757849b203615f4a2c4f199e32515a715c791047a38ac9864e579fd2243440c8e56a60324144659300b0a7243c07082af23914c36cff96fb07464c32ca6cdf532994e4e9c9901a9c9f393cc294fe99216243c07082af239156a648695a90a5641dc7f499c72b453fa648495a90a5e148448297bd121556a6ad4890d2b461be47f455a987d6242448684f3121656a432386630f3224440f5890f01c25ef491993732b6e4d449808f7b109e1af2a79c52f122138fe5b68e3e9f4f3e9c91f55a386ce568ab81d9e91e8943c698990f0a0c714bc471992caf535fe46d84e9d9d3a5ea2adfd79731ea56faa10cd111a26552441994a69c4f24243c590071c4e50829c7c3a31ba638ec792555d83d65572733cc6f31615576179955c9cd3368cc55584f8ea2613a71bcf590c4662327aad80131113d1e2ea88d911325262aa0c7870d861a627c3c39d28ad39be1f595a89dfb24243748efcab53238c6da55d5921618bcaea53999eca5dac9cc56d3ab6267a48fa5583ae8a560aa04d7312b0536c65b68b751b6259e2bc4c2392f11516ec81945aa2eb325c10f8c98b12343946e59890abc3309caf055839e5a108aa13c3652fa138febfc8e3eaa3f5fe4c254f198936626a8c7c90d274a463a704ce091e314236a9f908d1ba5) (ReplayFast.packedGroup 6 0x476a840cfdb1f9e525279bcf3721014dfe3d4825326fd6696cd29610ad234a04677890b2a7e591cb484da59b4a4ae2d1ad79d1ec968ce1ef8db4b3bb33bccee890ab4631124cc8c35f332168be3318224a8b74c34a2d5a2d83d60824b955a23849e688ad15ca991e7968a6b468904a0871e7437d90429bf738bc7c44f2f9e5e2d7c5418b752cfe5f94a448dfaac1f238c1299024b2733c64bc359a9a51a49c2b3dcaaf155a4404232967aa7b73404677890b18f2322c93795772dbe3464aa993db19e6553ccd499389fdf3fbc757521999de55dcb6f95591216658490c8df32c1d689e03e9a2584a64092d11c2330461402e1da900ab44354f49d75a1f84a645e481253afa50a6584c5393af272166760fb81f5333965fe9759332a4b33cdc92c4fef8c8a3fbace6cf592f5d5a3629e968ca7975424b6f93caa3872a0c8e14fb5963a2a0c58595d928915e9e937957719de242c67f98a71a225b7cbd39218a7132a0c9c4545b99de242c4848c6d28b631dc9428c8b2ab249bcabb90392dbe553c9498c97193255146e287631f6a6342b48d8b12d214c2eb3f95e0ad5b33cc71494ef2d5a371468098d121164c2a8edc90d19fe476aa24d7f528926732a6cd3ef161555e615b9578a387240454b946d2f0d3bc648799af2e560824b635065913641928e3c7a52f7554369549304adaf5e1cb6b4e33995a62accb08c6d1df15fbebf797c8af8f530c63b593faa8a514aaafc9011d66461c1da95b92abe3f7ac3ac0e71b431e2c1a8901f23915236a46957aaa673d94a99546599e638a4a77929731a2519493051739e6e492a8c7c7b7231d6366317883f31b15d5eae38904b43b3484bef54ed953242d61ee85f32169673654199cd2fe9433e28b91e8a16b0ed422390b4b39b4eb479e99cd1bea4402c21d7f528923cf2a34d54f310146c6aa79881222233b4aaa8ff4b10333cc71494ef2a9a62029a2d45f224e4a468509a092395532e07394cb2392093c85059a19e6e3c64cd0538baaee3b6caa7911127164a4c7fe929719da6344aa692909c2f385c215554d9a32422caa64e71992e326410d821f34113fee6198ffaae235c4448054efaa124a4c8458d009bf7440479e59f5888e5bdaa81c24f215955567fe9554aefb44749bf575baeb667443c384249f335244c0854a1918a213c323849d1efa2042b0bc361223a413ab3dc46720d567e6482890d093a213cc3e8facb3bb4a0caa7955933b9629e6419285191649bccb0564ba4ca592a9c5d5771db63cac88892971a324a44c68574b8f6e5d2aa74c911118a597ab5ad8b92915381e3d38e06ae97227c29388c32e95670693098d0a4334a4c7fa92971a22344cc688297243249829c6c8c527195ab6941954f2ab233cc9498d051a365ab2950d29325413c8e89f903ca2cb5b7c68c91152506553caac8cf31e5634148b24f97a8d659fa6e3d28712194dee372988c9e0b3c14759511ba2365d7ab3ed43f334259f29aad1e126a95d7e7d0975eb0c330cc9869860b1273404949890d2d623714676989331a16186680890d1906516c9c895771db631dc64598609daf3b5c9bd51dbadbe422c8ed513d921a034c184913d239e371a77cd41927215abe8a49276b42345247235861ad62553c67691111ffa476ac49cffd26153d2e94d9020ad63320c6808c8b24de55dcb6f92932a9a5ab2810cd01121a6404b6f92931b8a6344cc191151a32346c6888d1327aa34141478cf3259e40828edd28f23b55536680890d1a32346c6888d1327aa3414147954ca07333bc81c56a798de2424aa79939192e3264aa2929b043a5a9cbe45915b22a242c48782af01c24722840c90b05764202a7bc90100d653da90cd2cf243166ce7e099b2a2770ab489d53b9a50a4a6c9459901288936ee3648ff6a757602cc595793a7a667f27dad9832c1e3ed2b56cdc52d595d7ecc198d0ab5b5564abb9508a8874f4c887577587d65dd281cccf320713ea6c5997dfa5024e44aac97dea3b7371468c96adad5a6342983d30723b54cae9958eae9feb4a4c7fa593583fe0804c9a8f4eb3bb33cc795936b27ba620694b9880a6173ed4cc156ada22a660a7ebd26131a140e6677890b26d64f7488a998331a240e476ad2932a123ff467f5219aa9e445467993dc9c3b33cc9b5532d9866452493d57719e76573cae3948aad234e44cb0d5592aee511694796df1feb4a5c68c9881b1a24a4688a9260a04332848104f2b9e564a42714cf2b1a155426a849290a6d75424685526f9922329a942cc8f25093d0e7a1926ea4d349a493752719e8649c2b45d26924e14a5e6a59296a4c7352c93152619a9649826e2cd4d252d3e866a69262b30735349305411a8224574cc150f1a1e2240a6eecddd1f414e762e9939caf231d1cbc84d9f9b3e3712aced59d122160ce6fb98329eeb07bc7ba55298a5a54a28fbd1f7120d6446c888906b39f673c48358e181c26382d00da0112213bfe77f8908a417482c4874fa58bc23e92a39d47312015dfebbf89089f973f2c4874fef9fde2432aa5c5f32a955dee6f4977aa77f37a49df59279bce649aa3cc1e92581521ea438906a2ab4554480522fa45e24026fecdfd1209511ea23890ca8d7494ca354f019e02243297ed95125f9516ea2d9418a4a73ce4929593d830a423a70fc5d50a56528ac03c5ef07ba680a9e5cd19222a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44fc9ef8d2125be175489b91672fb64d6c8f7949905521e1c6378cad224e5c5c48d98b31d8a38aca8557c5841a31baa97c0e72a5d3fb6c5f88af0c5e5e5c7f6561199da58444854ed992120ea43c59631120a61bcab797ab311a188c9824fa9a0463a847d44f6b9ed64fd4483545b9866516ab9ed5b312125d0c1d4973d0dde3b64be28ee09ed75d2c7b589091bbe60fca8789011f8a24326efc90b120a633c7b5890903d631bcba58ddf317666bac57d8af320161465418b5f34724e1cb254ddf986645245cc8c1f120624148ab8a8324ca2dac7a18f3f24f6408c4838b55251a6354c0598b32396243c80e830503d6465c17682f11906039c6908ced1216377c483890f203a0c140f589053296465c17682f101ce240c3d39a3f00fa4ef4a65929106d26144893849107be4bd4ca48f9a9bbf240454c938700fa4ef4b25929116be377ccf198c32fc24e449869787251631dcb6a8c8b2f923d2ad1fd5c712093dae485974b12063dacc1f890125be543c7e2890c9ed7242c48192df03d663648cb821127f666baba5d74b12063dacd1f852f0baa243c99a933332a25a1cb9891f4b47f240cd1f8f6b12165d2c72593831219513eb439730add73904ab04f6b9ed65bacd1f89032e9662fca27878b121e0abcb729333236e5a1c70897311d0a1b9cbd65729861268047ad98bf0baa1e2c1d491312132188cb50921731ea4694b97972906a25cccadc949b21fe240475c8253326e62a27b5da3f121618bc48188af2dd65d2cc5f85d5289e1e2c1d49383121a4b7c0f596f52f3a3dac4819a3f2e96242c96f96f5317e1b9cbd64f6bab0e3dac7b28485297a668ab75d335347e242c48188af2e9667a4c5f85d5289e1e2c1d492df03d64e0c486890f01ce45bcb7a90b932165e74b7586e51c5a561cb5087492df54e6691b92d4ae97241ca279a3f0f16240c1d4983f12025d2c37283df3292243c99a938301ce242c48688af0c5e4e64ac3574b9206513c4839335120e242c96f890f01ce4ca6bb09328a89f68fc481944f2e9662fc4828527113e1ba4bd594d327062432a97d9512a5d5d2e48389051206513cd1f974b266a242aa13c629284d5d2eba59383121947aebe991eaa89f513c4858905120667cc2ea852126ce17b499a91a6b3e7242c99a8906af632a0cb2597492ff243e65578aad2a861174c01544fb47e513c3178903115e2414a8d92df121e0ea4b7290f903d60fac1ef890712025ec41069196a1f34e0cc04890d01ce38b487c983b12025714cf9992331d567ce073976aa89f240c96f9383121a60ec87c8901344e241ad20d83b12013bce24e85fb1de55c7e5ba974caa97422c4854e0faab231dc8ed985d2aed68fed1f8e0f12025b1448489030baa5bd4aa5890f12125bd448185d51c1e24041299a3f03d65c7c2979681348245bccf480e73446517ca27906312195c7e7078901347e243c48481eb21725c7c8b799e92f62039cd11823b33e55c7e484890f347e383c480890303d6094c7b8890d2002422cb7a85d52bda31bc60f8a83172e5a0c296971f20ee38b482492ef069a582caf897591dca38d427592cb0a8a13c426c8f331d66488431f9654ae3f14845b68d212dca33b40f58f7119fe4994656912b24125cac58e964b04762d54b5a8e9116be465cc058b75335e5c7c101949f19060afc64b902320f64c2aaa5c90b2dca4cd4b4059f3b21667ca707c9031212243c707954b120e410c99a890aa08768fc48789031212383caa59383121a442c801992d0a66410a885c90701ce5d84994554b8baa5bd42f9954b0a5e5a04885965d20a61314486933512162274a624e0f921e68fc7078907121207ac48196e5121642e48b780e72ec2642cb338233049a08c404080832d8a4ca4331976b1ee224347ea9957335e4884bcf99490f0638b43ce96711eea0d341b1940b230e124c40c86472ca93dd637e980503d654747ba98eb1d72686cc94566792364284b334e0f9212243c0f59a3f2172240cb72890b1ee22434b7a954b1c1e45bc07399e932165bacb2b8f4c9c1f240c48789092dea5b94d1f81eb1ee260c4caa8e0f32a214b4b50890b0c4a2434968890b335e655cbb58f6f25725b8ccc990949e9b38b4a8e90492d423d32b75d12b044e08eccf950b985da0c0485c59f3b3e65bac48d532983d644ac9945a3dac3a3b4c86a532981ce45bc0f5983721424ca448d96678476061cb33544fa89e60dc8505783a6725e0ac1bc2ed306d68fe48481eb347e24044819a3d120a149c1299a4124864e0c99a8e7512194d261a89349262a54aaa8cc90b121a66aca8c913f2d6d6906b93991d2d0568fe481983b27062432c04c9070bda6022d1ec9092dca242c4829383319d43e6c1d8901120a1754b7a8521200261f48dc9683098a4124d134fd9873a3f62c7ed5b9267136e66dc98fd1d655b5e541964b16be2dd4b3f8c271876600463b954f1c026684b6b526faaaa33b2700d29d1c016176c2e926ea397320c9424f2d9e5a5f6abc2c8df2f093c7e482853b263158469c898db2c215dfe48486e92efd68ee28384830976645a90dc90d1c5a61f49778905093a232c07383eb0f0616842db921b34764b2c7598f1f0c56622c8e590f925a168ee1a8956108494c2e98597deb4732404a368a9715062d7ca219154b46f198ccac91eea57344fcb925611a516) (ReplayFast.packedGroup 6 0x3af41a883612e6a469490b979d294a41e4210949b23aa4bbc70a8e410506428c281978b00b646fa918d3451216243c157852f120a17b4a9791c8a4f3243478091e5121e23047e780e724f2242c91891c8b36f537ccdb53459cde50e42ea890f2efe4aa40f59a032cca24149f382f12df22404a4b934503d624149f382f10612680c44e852f0baa56e41f192b32936449c977992f08fe469c76e99d32e7e52ba9a2d68133d2039c9a2573f82c66824cd756f98a5e17541ee90032df1599695494392cca3f3cb9f93049b9367a4a2f9127214163f6ba598fd121a3724c1f8fc5120168f6b7b83db347963f66e48309120e2e647b5974b229230cc4818c1f15064994c1f8901152e51b4c7e9489275a443cae792711e7e49ecae38fc534662db48ee8d01195a602cb598e47121e34840739761337207ac84b9a0305d2242c6768b5505e24f54d1c8b752cfe309c986953d3322472cc2e95592aee4a3cb6f8d192aa634546828cf31906322c8b2915333c639c4b53929122ce3cc40cb8b0b021a464acdcc90f12125dfc1d4878b0dd2227cbc0890b26d266e2cc8ca8318ee31e463797c931b25b545858f3cb1fb5d2c6e4983f12020da418489071ed6240c8019a330f4e4ed43329457121e039ccd793f532b25d847fc82bd0586242c775977f255618ec0f59a032cce5c4caaf82330cde63f411353b5920e24041b487a728224ed40f5909712164aa47038f9b1be20d442249991099e136c26a8f8521ad4ed63d3977f1dfa242cb0c93b4a82337b46fa955e9b933724487989b921a213c482849d3136242c48380e7055e4722a7fc84f1a2654fc3f694309b9337246da890ea42324141db8581242136d648380e7055e472277ec9090f163bf26e4cf6b12062414293890b330a243c4818f6b12165dfc0f59a03120e039c44e89050a4e37244818f6b1216241481a974b2d193726480807d2b8a4654cde8dc9030e06748ae8f7b29964a44893889d0a4e36d4a7f951b07d25042d01c2ed05fe0ba2b46c369120a149c46290030f4e4aa49a8968d28ae4354d018f9ab4630d44d18577f92120ea4bbf52dba16663d27b5c9031ed6175448792db2dca24241d498bf345e1984b50945930de4fd49f98e7f2d0e11dc70891a4a8b3240c7b5890f25b65b9448498bf2e9668bc33096a11a425164656878b075217548e38c832e2e243442793bb28b60d441b0979d084241e4a4d8e153335471e33096a112122414bd593f5305d516e541964b163a24347e28a9925be31b48a48c33183e4994a218df522025444c5e8b6d1e865d24b5a8b7524ea49ec811945b16aa5e1ab8bd6e512121e2c1d485d5061244c491398252d1e526c75c920b315168beba58f6b121e4b6cb72890928b232b448192df19de454c6368a83345e243467f8647109e50c4b8b8df3275a54fc6418d211f515c5eba59a2f121a191c42794311f8a2a647b592db2dca2424a2c8cad12064b7cc5f878b18da45246198c1f15064994ab78c831c6e5c5c4818f6b121e4b6cb7289090f1662fcba59a2f121a191c42794311c6e55bc7e28901238e0ea42ea8fe9209e4f7c9db923f0f2e3b34861922cae2f592cae79271288637d488095112e923484b80927524f6408cc5e8b6d16ea516c5aa97869f534eec5aa92652c96573c9388b1d291245246198c1f16be648493a927b20465f7cc59942916ea612c5b694d9a9b257629ddc0e127e5516e67f890d2cf2617ca2d58bd919612742f68feaa88724247b2878b07524cdc75981f91c225bb271bc9090a5638dcb505a2f9ed6240c96d96e5121262fc3c583a9345e510cc375a2f921e4b6cba595071ed6240c96d96e5121262fc3c583a90baa24142f69a2f121e4b6c16398bcb45f55bc1a89a0d0842130cd175507adca24243c5890307520c248988f5b2c62541c3638361277656bc9db5a2f892e5582ab7c9091eca3b647ac90bf2ade59b685996eca8b30facc3f523f9ef6213c9db522d875248b490b94c71c225f4c91f81f703ea1164a2c966ca8870c2489892271eb660949b898f4a5b7243c4818f6b2e96242c96f81eb28724b6c7e29001120262ecc6789052172510c33093ff2d4208cc73f99e901ce517cd17825521424722a21c90b12064b7c96d98bb328a2a0c9328b5533524a34ba592db109e191ca18890b12063dac7e298bb319e2db467f943920025dd46568a991a42422c67691491866307c8bf8c832e3a37d47f691012a2231bc87e927524f6408cbef9443316565163238493300a6512a21d42916ea2d7ca219748ae3b213c3239431200250e47c08eb32e3a671c3dc92d10e461c7cb50949b268d5c76427864728623e049658eb324021c84ce358bba5be07acc5d99aea5b7240c48592df03d633b44878f6b0baa5d2c8a48c33183e2a0c932890d1a02543cafa92db232e4074641890522ba2d5418295c70bda4a34cd498d524ea49ec690952f2e3a198c82693ff207a32b4b25820d040609b45af8c6f192e34447d4571da5be2434afa89050bda54bc6908c332292307c541926533524a34c6a927524f61754ae3971d05e20bb4c378d0103d65c5c96f95f50baa2414ae385ed2e3a61bc0f580e1321e5f6ca4c8787247263cc42a884909de4e4ab8bd64b16be3a84b598e472e2e25f41b0937d2c5a518c8bf87a9195a5f7c11597c531655c5e7bd93b710aa)) (q (ReplayFast.packedGroup 6 0x43f4c0598b319065f7a8aad21b121e3dac485890325be07ac7b8890d347e175460f8a8324ca5cc48aa82532bda482458e964b2b9e49c4b9b980519062d545af992124ea5c9c3b787690eda38b49a48dfb1d6618acc45942d32f25a743e58dab25a15c9e485890325be4074183973705e23dc44868fd5300a33fc6769a3f183e32b4895972b2e4e5e8c1018b9718de325cc05949f204667346f8863f26123484cd7849d1e4e0afc5b6907b2a4567365aa890b211633b460f8a83220265f454c92551f2e578469097deb2fb6534cbe4dfb9ba638f46fd4f4db2de48028aada3f1216240c96f81eb121e5cc490d8f71121a33b460f8a8324ca240454b994d190640042f995a11d664b2c31f99b9163a592c8aa93892b9e5c0493892752e6e4074c028fd505e20c1c5aa92051a4266bc24e82bf16da2dd4a249679293e3d34ca698bf33993d366378f4d195a44ac793907b30bd3d36b2b8f4cb3730384167903ca437242c48298cf243666e40f58e891a4268fc48189050a42242c48785d53406652c2f695c72cca4844c5d9197203a0bc4182937301c241329b9d373229230cc60f8b6b15064994481890522ae3d0c5aa928d31aa49d493d964b16be3a84b598e47121668fcb3295c71ed6652c2de8b973186309c986953d2396647c33193ff195a08341018c6f192e6182c8fd1491866307c5b58a8324ca240c48291571e862d5494698d524ea49ecb258b5f1d425acc7239a3f1ed616f45cb98c3184e4c34a9e91cb0976654464185212422242cb328ced0baa647c70384e129f1647e54c8fb52daa5f2463c985d19164a2c81096b1253632b4c8f8c6ea6e7460ca5680e728be4a44a65937323de449a7c0c76f0ed23e0290dc9051216633c744914918662dac5419265120624148ab8f43183e3dacd1f85bf172e3cfc93d83dd153224041f58cad0b5266e40f58d210a4233b4485890f32964d44b3298bb190634045aa928d31aa602cb598e4724360384826521bac962d7cc618c27261a54f48e595592d626644aa199a129e25f7acdcc90325be242a744da3f12062414290890b121e17547b58e892706243446599c31202094ccdc987d0bda1274add90251c5a486cc2455bb921a52b4ca892ef0c8a56ec98459b981c20b3c81e59c3b0762432744d2df120542fe5859846a3d7242489991eaacdb24247b2878b07524cdc759966d217d68fe7b58903347e3a24ce1890f10ce21f443c8e5f120e66e4aae890d109e394acdcd6c51202241c07399b89ca7394c7c14e5f92161214af78e5f272a25fc90a59c3921e670c4819a3f12165dfc7448f6b120e243c073976110f2219cb6281eb1202400c8858fc5121a0c241749a03276a0bc4a2b9959335e11fcb899a0925ae19cc3378233215e59bca1259c3920e039c999510b9d123dacb628901120668fc485977f121e21c443c93833116442c85787830f3a1dccca499c32f0610d4aaf534184224b52744cf6b347e21c443e89031d12241481a9340a30b66144824db59fb241da744ce891b6a243a744ce89121e68fc481918512165dfc48380e72b8a060433181eb00fa626cd01822504aa532a8c2c903347e242cbbf8e89121e24147b5887d10ce241c07395c52b66061c0c0915d230a3dacd1f88671d12243c482887d120e039cae295b322ba240c485977f10f2689c3c1951b11ae237496c835126920fa4bb5956aa5b35dac96c5185b19e4dcc8f781eb00fa680c8ca9127033a4a429b9d373226e0b0c15e962d03d601f4d019127123555ae34c86972ad618948c24e89ab8e2412a13c3a91eca509acfac3a333e94b6648592d91d6618ac7445a3f920e68fc48780e727e568fed1f983f12162414c678907121e039cd1f95c5030e0604481932912162414b9e901d060a0bfc948807d03d6688ac8fc903115e24143c1890307524c94c8f862f246e549c9fd848508fe4dcc743989eb47f241c48780e727e6240c7b5890f2652240448592df347e543ca338d211506592c9328b99282e3a4460f95cf245e5c04c05949f16da2c749c4890d1f8a241c0739761190651b454b876d03d645bc5aa90b932165e1c7cb9667184e678c97094f5250266bcb0893991215584663795e12c22322c63b98952daa2e045c194890b2668daa33c90f1216240c96f9a3f2a1e2434480932907be65243c1890701ce519cad9930f2596488498e8906a44307aca87890d0c8e4884a4198052bf6480a793c90d211633fc60f8c2725c253d4af097df328a45faa0bc90d12021e741ef951b282e3c9c1b192d0a82f2434480879d07be1e0c2fd8f271196505cc4584dd2ff65e0a707d1cb1c1d4ca648193292dca4b7ccf95329921e4ca448380e712063f4403e9195033a2414ae28181030e242c96f81eb224e633cd019290a653241c99a8901120e243c073890312164b7c994950f2ead4ca6486983b26523f129a2d6d522a2611aba5d0912ded49e69f18fa4a20708ec0c391029f2f614c8b8915116163e5a6dbcdb722fd63f6be49101308d4bc683c95df291d4b8e97192f11d5d3dae7b5890331fa14bc2ea92792e9661bc29793450612242c95b8909113e63d2ba5c90d109e191c2498f13200a21a49ca5279b1fa50e47b589030baa49e47b5890331fa14bc2ea974b268a242c487923d055e5be4480923106124adc4848efd07521e2c374889f2c0e) (q (ReplayFast.packedGroup 6 0x61bcb73890907521e2cc5f9227121a124c9998fd5335e5a1c96d8e112f965cc4b508e771d09489eb738909061244c49138f5b304a4dc4a0252dba5b6465a9f4c5210afe12549f4588d9216240c96f921b347e3dac0f5986f32ae6234afa950f10f2397ac46d945121965fecbf890e9c6f1e0c2ea8909075262fc8bb86e52f3a4cdc71b988d055e38ec8039632aeb338b43c185d507465d64b50951d292a41226dac78306a236d49a45155869a1a6290dc903347e17547b5890f24364554ab7886711c6269443d887910e258c491e93e72cda07ac95b995306122434b098fc5109e0e74a4a890121be1e44b9550dfaf3a3acc86f82af201a3ef2ca9c903347e243c90d93e72ade2414ca985d52c6248f497793f531954f9eab7921b121e58c491e8f6b347e269443389030b5216e4ab2949b121a5bac0f582f327ce3dac90d9a3f2ade55944868903121e219c4d285a907c616e4b18923d29365bac6418ffd07ba2a642df8b9707ce452461988e3195a348443c915519de307c5419265120a2dac8ab8f431e7e49ecbdb917b16aa5cd4aca95cf1f6a64845af92cf2daa602cc6197c92d66309c9868c791c8e445cc2e92812b5a4f6ab75c5d512123bf41d4878b06a25cd421096eb234958c6d1f8f6b2ade238c481890f243645542ea963120e259b40f582f3256e60dc9f3830726ce39ec3c892572e5667a4c928900ac6368fc481921b0baa2414b1896f51f0939ee4d2907126ce1754b3682f303d6238c438887910f6219c73d85d52cda0ea4992979d1de2509c8c54e7b9cf60e8c73c918b1b723accb078ebd06a25274892972b047644aca0099af2666687c15f81b7214a246c8e991df01f203fc6df91ba9cf70bcc99a9401324a2404d0f900d214939e648688e30c7e5b0473c8e7d1cf62404bd091d3036e5004b8d566d92123bf41d4878b2f3941c6ab29070aadf240cd1f921b0baa5b9448483a90f1662fcab7966d2a0e2434b0a921b1ed655bc64196e512121e2c48183a9347e17541f585b30b5216e4656975d121e4eec90d575daeba3484a2d566daf3a5bdc71b966d2e0e07e48169a171d2d541eb0a956f120668fc487921b2a0e1984b8b5615aade68fc481921b121e5b9448498bf0f160ea42ea96151ed668fc487921b2dca242499789032ade5ca44869367317e1e2c1d485d50b520f8cb9881f92eba3d94816988d1eb6188c42792411d5e1ac47c65615af3a38dcb3682af2e0e5a1c84157079c225bf2baec3512eba108470a8f5eaadf240c7b59a3f24365b944849153317e1e2c1d48c6d22aa33bc2ea8c1f150649944828b6b22ae3d0c2f6963118664524ab783611e320d449e498072f3a5c1c2108a990b7e16e46568e15221e2e5cae78f3f31aa49ecc059023316658544868d011ffa320cd0e5615893a213c2825631920a68fc2f68903243614842ea93672c624cd48c15631b47e243c90d8909265e4d9c2f689030a421e2c1d485d52e6207e4b189615121e0b14cd75615921a1274c5e95612c294556487921b120668fc2ea8f6b22aa238c46f887910e22364bbf81eb05e65d2c9f3890d2aca622c8c58f4d247a584ca1c884f1f060e743ed99a29e9b2434a008253343e57b40db93811e995d2e4819a3f24364554b3289049f0b4cd49b398caa2ab5b9496f521b921e240cd1f85d51ed6242c90d915511be21e443888d925523e14ba589031ed668fc4879155134a21e4c84921b11be21ec43888d912163e14d0194392cca4b7c0f598372552175418493e7292e0bc46de86472002213c757839d231a5bdc98b8f9f2122204476e90d9260646f4892918332a2137c948904f046657926dec903347e17547b5915510ce2694487890b243664247c292df03d65bf4541926516aa66a4471887927ce0bc4d019497061259945b69837229230cc6568d2119da307c6808dbd163a592cb5a8b5f24ea2dd493d972b335e08cc101820d057a682464b8c6f20f637f4811942929e262cc8e59559251e320c9c895772dbe3464aa98d151a0a33ccaa78c8b18ee4c34b3f8b9733d2039ca2f574b921a584c323839d2e964802b7ecded1bea5bf26dec3090342034c1638dbd2926473c6d2913cb407242c95489012ee6400c1b487a70c5618ec9829a131f665c4c07391369f0b4aa4471886725be07ac2ea95b907ba16e4ab2949b120224347c2847f224e0c249f39a031dba674c17885672e7e4702c84da3f1ed6455446c887110f2237c485890325be07acb989383121a622c8c582532bda65bc7ea8f82a3172404ca685f323154556485890325be07ac90d890f347e307c54192651ee242e4486915532125c9c80098cf32ae5cdc80e980519060c1c5aa928d3352577433193ff28ae348465697a304065dec6378c9716163ce48ee927526762e5c0738dc923915776541926516aa66a49468c831ed63dc4c678b6d2bba68fc486864712064b7c2ea8c1f2e3a50c46fa83a31ba638ec71e8e2f1fda45fca8896fb21925ae463790fd2d4a121c656927516163ce4690933aae4f24347e28900b213486c485890325be07ac7b8890d22aa68fcadc83e32002585ca2b917f2e3a37d4a889a3f1216240c96f81eb1ee2633c5b6890d07c60f9c9689001321231bc8458ced229230cc7b59a3f0b7e2e5c60f8a8324ca3d0c79f927b20460fac65681eb1ee233fc6908b55251a) (ReplayFast.packedGroup 6 0x52eea1c891125523f9c25d85db1fc2240c44e84871f4a1344c97839d0ab5634e03e819501ce05fc08691c8adc35b84c6c8908adc33dac48899b525c612ec2ed9a272dea3f84a998911121a23043db84bb0bb650e49548fe71e02584c4278fcf292a3e0c81396e10fae645aa99c2c5335d4b8e7b58911336a4b8c7b58911336a176cd1d890107ba17ccad0953320da67a481298d301ce3accba0890d0f6e2304c4552e3920212ec2ed9a3b06d242d4bb987a725c63dec31d86b5208211f426a9916aa672424374889b2a654b8e48083dd06d24aa43d38fdd07724b8ab23cc6f261a31dcc2e91cb2aee3b6cb23993e9ddb31bc541954f1c02325c64c954533425f2477694bb249564fe8e595591906307c613930d18ee6174645993f2aee369cd109251236164fec2e95771906322c8e59559344264fc8d850f3907e18948795623937e467acdad9b51205591e67695551fe947ee60f8a83253a443463791fb2c8d42068408eaeb293622c759544782a60544a235361aaee3b6c7fad1111fe93fbe7be8feea06b2a0cb259034a2e72a644808da922e543e654190f8a06b2d545af5427a84e3acab8fc78b284d66d648393f533696226541988930a543e67cb90f930a53b8e5b68a831e722a5c77192532e3d3a5e2f083a90f161ba4b7894271d2e3acaae2ca8324ca573c5aa9920a7fb12149fe90e0b36b242c4838f6b122266d448780e70f6e34044868d212b8a40d43c18ced1732307c541926526c2652461991490cc61e647358fe511ae237443796c51202571c80183692556588c9ef834d2896518c7cd942516164eb4226844b28463ce4bb88ee332b6493c2c6926d1d22602c71f874b24f65acc613930d18de391ccd28c7723966174945944531b6320c6455949920e243c0739740b36b57147b58911206a242c3c1889d120e243c0739361336a40d448595c526c23dac488889d2d8a2404ca4879d2dc6243c48380e72e815b8e48695671c5a23047bf96e32c3a0d8caaf59b58cc61e649548e6b1fca235c46e96c51202400c1b4962327be3e6c24299b52bde20c4a11970d0bd613947e49536ab8b3dac488903512161e0c44e8907120a546c29388c51efe243c3df80e720ee571c9f695c4ac4767d4b11909aa7db149c7f2889d2b664574cc29a1927da0d343e592ab073a58329b0c9072b720f7c9b04e6b92224aa437d8e6b07d20f94b0e99d6a06b40d46568f6b1222242c6768b99120e307c54192652d8a240496f9421121a33fc84598050f6e3f14c45890f01ce5d84690931d210640f458e964b245e0b2c9c495cf2e0249c493a980b293e4d5cadc994719062db45ba974d184e4b84a7a9a21313a610c3c58c6f2bc2472ccb0938527214d5e0ef9024a70b325c64c99e3043e4282a10cf6b1222242c81a96c51202400ca368a97195a33b45cc8907183e2a0c932942118663f148a495c725521e9c1b4890f1a022db40738d21270a3dac48590352d8a508469095c716da24047e28d01229230cca368a97195a33b45cc8c1f15064994adc9357163a592c91793892d6a3a445ba980b24f65d34b598c27261a684461d96af28224f549d698a718ee31e463797c92f0242faa08cd211222242c480890f06d21e9c656890728224ce463786e930ea61329c2d385337a3eac9c38b1d2c9648bc5aa8fdf0f7e4e24b5a8e911f2e0ed486a9457301649ec613930d216268f4b5994f52d5e518ca449990a70f3dac488890b206a5b14a108d21120e240448780e72b8e2db47e28d0106d21e9c9549149186651b454b8cad113a33b45cc8c1f150649949c299bd1f562c74b25922f16aa3f7c9c496b51d223e5cc05927b184e4c34b5994f52d5e449cd1e948927aa6646cc898a6a24f24443328ff92c3a3ecc3998739235968f648083690f4e3f7c1da92a91f361124ad08fe5081268f2a10c907121e039cba05339921624046769647300231dcc5394632b424ce42ff85eb28414d5e9ab8906a06b3dac48889050a4e2314908890b1732307c8ab8a8324ca2dac7a18f3f195a22746768907206a6314b2391270f6e243c690890d1a02039cba08c332d1a571cb35927b15324e1ccde964b16aa573cc2899211d42630cb59930d342249dc8e59559190662049d797c921c664e4b6a51279ed624444828527206a6314483912712164b7c4839195344e2402893d66b224d4656c1d890d121e039cba05843920251b454b8a8326725444b6a8b553085651e48090352b425462c40cced121631e4c2e8c8b2aee6204aa799471c01546648688c3093a5464779cdf51de5449e7b589051222149ca748c6f1732307c5b58a8324ca455c7a18f3f229230cc93d90231216227446291ad0e0a4b7c690890f195a33b44839127120a242c7b58911206a5a32893c901270e449cb2598cf2422573c073919528be63548228b55033a602c0c3985121a262ccc61930d18ee629c6809617109e1274c525a3f844a409438297429de7149c77953638746111c9b14f6b92063dacd1f921b311a5b9c48788e30f061db4b728909075262fc9f99687232e4b6c9b89824adcf623490d8903347e3dacc3796e710ce269443c9227061263d495b8908a44f243424994daadcf240cd1f921b311a243c690986f275a32b46f78df32a7e175454196e7121231b496f8c8307521e2cc5f915319de489c67f8fa90baa)))) (q (q (ReplayFast.packedGroup 6 0x41e49824e7f9ed62444cda92ff11b2237c72b89031216243473f95992e6a24241d48911113e1e2c2f694390a5e1754bd594e90dd2523ca3f84c3092e390c7868f151cc25e42accce571206242c4868ffd1a023dac6909533229230cc6778cad183e2a0c93297352c96573c9389599172e3cfc93d90352e02602cb598e472b3a54cc4868f6b122266d497f8e5712165cd4acc8b9712060abc97c8a99206a565473f8ffd1a02348446c88df19de32b45aa914918662a0c932964b2b9e49c460f8f3f24f65c04c0596b31c8e2c747b5980d325e320c7b58911118a66d42f685d509764fbc967928132c24e44c598c6f07521ba474b96f106c2117cab092e722663e9ac97cc271616576487c559db186309cc0655999cae4fd44854e7fb26a24344828e5712163ff46808f6b122266d46909533229230cc4818cef195a307c54182af2e6a2c74b2596b51bf249d493d8e7f1cae4fd44854e7f972e602cb598e4725f22a64cc08c2730194be629790030f4e0da4c5b9a131dd2190433092f8a5ff4bfccda8f6b1cae240c73f891111825664484864712160abc42794390a5e567448582af01ce4722aced68307c63df4ace849932ee649a73fc911121650e42978f012b3a1f049fa8e7eb2ef65dc408598196da40d45ba967f22a2660297fce5712160abc7b58911336a240c29792ff15064994c97964b2b9e49c458e9533229230cc7b58911336a395c481852f183e5b4c58595d925e2395c9fa890aa5e32e5ccaa8f3f153249ecbd8970130165acc72390a516aa43e297fc9050bda54bc8e450a5921624347fe8d0119de32b469090a4ada7395c48699b5287264d47b58911120614bc2ea84bb2da6517cbdc9533229230cc60f8a8324ca64bcb2595cf24e22c74b5a927524f63dac48899b51cae240cc9a9439121a175429784bb2da6517c5cb980b2d66391c69092ff153245c44858ffd1a0233bc65690a533032db481a8b75163a2d54c44545f86aa525c48582af0baa039ca2f819502fe061c085998112121e2c44f83a925e16606cc0824f1e5164becda94391ed6244472b89030a5e242cc97990d01c2242c15799eab21b3c04ace87c127ea39fac97ce5712165cd4486503f81c20abc8e450a5983e309c61996b3301964d672b8903336a54cc4858f6b1222529615785d512020f742f98fc5121a6384775913f2c323ba47f04fcba7ea4bb47f04eeb92020da42f983dd20061e9c775863b0c824bbcc635663858a598aa99d9b51cae240c7b595331f963f7484f4fcbaa663dac48899b51cae242c48482af1f96583ca00807b343e3d3c95d81dd236d3f2e7b58911336a395c481953312123f2c48682531e5214bcb4183e707c63df4780959ca13f2434488890b2c0e0abcc5f83a90f1614bc2ea86e9307a23043e187c11efa0a6ca8a949b1d6e54a484f80e92f3a4baca529935214a0834b9554a5acda4304a5284930e4e63348ea4fcb92160abc7e555339ed62444cda89030a5e2404a9998bf1fba5b8448655339cae242ccda890112063dac488852f2a662424cf480e7204a077c81f5533a6ce62dab70c91120063df4c1e4fdd858a66ba794c07d204936c65b68b75285245446d8524da49a4f247945a35913a17543c586e90752561cc7a9a349caf3daccda8e57122259944814e57b36a3dac4818e571ed666d448194391fba68846804fdd9fba5b847b599b5120654cc6198c1f150649945858f392b9e49c48ee9275229249ec5b6890512222d54c978a992cf25acc72396e112063f745aa8f6b122266d4c978a9925be64347978b9716da2a0c5858f3916be2dd4482949733d2039c8c08195204a47240c3824f0552041483d959130be0c0c7da8f9d01a667fac86cfdd2dc23daccda890325be54cc9868c1f184e2444c978a9916da2a0c5858f3916aa2d7c5ba8c33120a525c690926523ba320c656990d172e602cb5996af250a3cc4aaa973524160abc58e8fb5335e472415e80e31e9e5cac11d823320f65b54be48c7919166174abb8edb1fea46c48a98eec9e633f74b708f6b336a240c96f9533261a307c6198a8316163ce493291dd120a2db45aa8b5f16ea309cc868b9730165accb578911325e2a646908cad29c6412c58e4e57921a4004a1c8e56b443400472b580d99066034d104f2f96da2a0c5858f3916be2dd4482967f2e9a3cbc7988df1258d63b698696af183e309c6418911344264fc6888d1327aa31bc41a862f0dd263b4ac58eb2acf32a0c79c8b5f16ea50a4b3c980f1e796436a998c33292e34846418cad33d2039ca2f9181204a47240c3824f055e0aa48688ced20f66434d10592fa5be4aa4a1c852f120a400cd07992f33d2039ca2f81951dba2414a4b90252392093c04e90d32141538e6419285150633b4d1095591a22344ca7193d5310220d4c7e4fdd9ed666d44818911113a14bc48083dd0be6400cca695a11fba0b14cd74fdda8724aa41b487a72a1a4aacd098fdd332e039c8938f9aa5c7244446087b711361ba481356e1b36a3dac48896e12cca240ab70c9052dc263646378f6b122266d469092a9229230cc64192e3097645c42ed9a3b107e0d546568a8324ca634c5cb906d153252eca4d96a9208211f468099170a16135c8bf8b1d2c965ad4748980b24f662cc81191cb272255dc76d91b1191631dc9868e3f24aa2abc880840325d1) (q (ReplayFast.packedGroup 6 0x45ce5858a9915062c747da9173249153964838903120a6154a8d9951098a130c97793332a3a41dc48594e527062432c4ed76b3355689e99a927901ce414ccda8139120a633c485557d92221edcabe5279921249e44859a27313a0abca009519343e07a495d81dd335d546648199b528aa2404b1398b6b13b49e448580e72665689e4888e6f120e49e499a890aa4f349e44888903113a66d4a2a975f121a1edc4608f7eaebf0b14cd75279a4f22434481975f2872688293cc2c5335d5d7e488975f121a1edc8458c6f183e2a0c9328b55251a49e4b2599211732602c4838909344e2404a368b1d27122a5c48180e716be32b444e99b528aa400c460988b235a34847cb8701184e57849af8b0b266633fc6378c1f15064994cd4928d2c96648493a980b293e408c480946d152e2c74488890319da629c63b989d24964f248a895192daa2db48e1575f920e0b14073903ca4f30b3c070903ca6bf121c2f0935f262649e288ad1152ebd383e6378e0eb12761748e595771db6340470091113125588e4889623235166d6cda890eaa67625cbfa564798de3804b2359b5b36a54cc7b58e6f122154cecda8f6b120654cc73f92ff2a53244448496950752227c3c594390a5e1754323983d0dd21f0c7be909928fe526cacc95292d1e1a0c3918ff6a5ff39fc42792ff336a50e47b58911120614bc2ea8e611e023f3cbad8e571fde0f8ca964e5796da66d4a998f6b1222398467f8e7f1f8a2a6472b890b25fe348446c88df229230cc4818cef195a307c54192652f522c2c79c95cf23ba49c493a927b211a54cc8a48c33183e2a0c93297a916163ce4ae7927123ba49d493d8b6d336a3dac4888e6119fe39fc7e28a9925fe348446c88df1cae240c677890b195a56e4cf48b97301640fcb598b1d1c8e5764bd88b752e9a309cce8980ca11b585c81f8b1d2bb25ec46d88b752d66391c84699b51cae242c4818f6b122254cc97f88df11b239fc730943933f240fc58e9617161633fc7e28a991a4233bc6568c1f150616fcce88b551f6a4184613980ca11b2e5cba68c27261a54f4c068cef23965564cda94391ed624447808fc51532213c481890b1506344c84690f72cf60f8ca4d8da9308e3df4b4a97c918de31e494e97a6aeb7191c427849329b640144319394b3a31754ce8908d06a20d8436391e90a2e5d6abd4d9b52a663dac4888e611e0233fc73f92ff1a42236446f91491866395c48185d519de242c6568a8324ca0d54acc8c6f2f522e5c81f8b1d2c965ad4748980b24f662cc81191cb30c63dac48899b51cae240c2ea95331cfe398478083552b3231bc8a48c3315064994bd48b97121664d497f903f2c963a4493d9023163a5ad4c0598b3239645c467f8fc51532348446c88df0a5e33bc65695b920aa179cbad98a732c231dc9868e3f24aa66846419390b0c7585c8bf986332c2320c9c8586386aa17546888d1330c66744a9f882707461084a5385891d555ea67b58911336a395c48185d52a6639fc7308f0106aa5664637917116da50e4cfc8cff1f8a2a6497f8d2111b2237cc9a9149186633bc4858cad183e2a0c932807d0b7e585c5aa917f33525ea47f48f14af532c74b2596b516be49d45ba927b20464234bd498b3239665846419390af535ad4bd49429258e4952730cf6b122239fc4608e5712160abccda9439120614bc730849d262239fc730849d336a17b472b890b0c8e3dac48888c1055e213c97f9439120614bc2ea946b0afe15ec1dd8f7d2942447c72c9395272e42cc43298e723ad51aecda8e7f2a663dac4888e571216240c2ea99351cc217b4a3582af2b723f2aa35d6170a5e51ac9fa890aa8d72e5cb9a8b1d150651ac24e884f287214bc2ea84bb20264fbca2f95631f9e673ca1d98bca8d72c2caec8b5522ae45246198c1f24ca592cae792711f8a2a6481a970124ea49ec15790851ffa348465692cf229e51aca1496b31c8e3e5c613930d2a7a62f4b8f8c6f18ee6174abb99dd1906322a988d87d1efa52841438fbd298e650c9cb8fcf31ce4c42730d533229230cc60f8a8324ca3dac48899b51cae242cb9a964b2b9e49c4c9a8e7f1f8a2a6481a970124ea49ec7fe8d21120614bc6778cad120a2db45aa8e6116163ed4b3c96b31c8e4fd45cb959d33025224613930d2daa54f4be491cb18f25564c2e95772a124a5cc689261222a34649b58cf31c0254ec637559d9cae242cc9a8f6b1cfe4fd45cb9533229230cc60f8a8324ca5cd4b2595cf24e23f1454c90352e0249d493d890516da240c5aa8e61161659e4b598e471f6a2c7415790851ffa348465692cf229e4934613930d2a7a4d14be48c7930ba55dccee8c83191539864829533229230cc60f8a8324ca3dac48899b525fe395c48597352c96573c93899351cfe3f1454c90352e0249d493d8ffd109e348446c88df2872240c2ea8cad06aa12ec809959918de408ca2f8b971cc2602ccc09653306662cc986883b18ee656cc2e957733ba320c6454e619ed62444cda8e57120664d4a999439120a517c5cb91491866307c541926512165cd4b2595cf24e239fc7e28a99206a5c0493a927b0baa0d54809959918de408c8b88b1d055e42147fe8d21195a4b3c8a792552f5262cc71f930d18ee6174abb99dd1906322aa2fc07d28bd3c5642792471e5150ee1f1949b1efa515ca1d5599ad2a) (ReplayFast.packedGroup 6 0x40dcad9890920a666d488e8911120651548e482af12162274ae28d0111821edcb0b916b21e246b423f8fceab8b414c6378b9927a6243c541890722e601f40739037336a47240868b0b1e72041459795c5301662cc5aa96e120962c74aec9853261a31dcc2e91491866307c93299a91e7e49ec81191cb055e242c84395b31a42240ca2a94f11222240c44e905325522d545cc9149186666d4a2a8c1f150637cc6f68df507464574b7e917f2a2244047698b6d21aa615c54c8cad221a4e2aa78d4f11222242c44e87830cc639ac8f788dd11ae505424294050f7e43841ce90c322aa50d28c7c90d1e022304323884f2c2e45ac7e7918f27ea242a8c7d18f1219661632388c100fa4474794916b1f9e4dfa9e9c90727a6242c48782af01ce0a6a9e9cc6f20a62e645418903122266d49e9964b330a5a3463b930d31862d545af568da0a631bc5cc8a8324ca4f4cb2595cf3236602cc59890930ba45246198c1f16d6240c48291571e863cfc93d902323962444483917300fa66d4a2a88c524224cc4680968d1532243c0738d2116aa44dc656946519da55549b096d71906322aa32d05318de2a0c932964b2b9e646cc0598b330ba55dc8a48c33183e2dac481890522ae3d0c79f927b2046472c94598a728ca518c7008f192fdd66164829455330944deb16913723df198c8f753d3a0a62444484890722e601f448299b528aa240c462921126623404b468a99319e243c0738c6f229230cc5cc8c1f16d62a0c93291571e863cfc93d902303364f4ca0397351f5e2d549f699b528aa66145aa890315062d7cb70910f16163c641aa91092c423e1c86653eda7da4a34b808ea1318662cc98694f0a6632314323884f0f6e1274b0b9330a9e333b465691cb2ab234846378c7730ba629cabb94f12a8a51a46418c8aad1b24142fd98c52d194fb6488889d0f06198c9f68f7ea2e7243c48380e722e6241c9fa905318de2e64541926516aa68e49469701301662cc690890119da571c5b68b752a0a66d45aa9a392b8e2db45ba8ced1222240c44e905318de45246198b99183e2a0c93299a91e7e49ec811928d2e02602cc598d211202400c3d3946d152e51543c186632afa0f7c7f2890d1a02412c58e91c321e65904bf28b0b261a4d1463b97c930ba4a7464193b8aa0b32b4a82904b1f8a2432a82cc6f20a645246198c1f15064994cd48f3f24f6408c8e595591202240c8e18fc52fca34049868c7730ba629cabb8d111a265194a828835331238028b9c90b055e47227daca991f6a2c745858a8322e63c649a2564192020da448199b528aa344cb2094630746426c71899f51f8e17fca0695a8a4f318ac93c50f3907e0d543c1866321e6502c9af56e19e722d545af5053a0a666d448796e1266603a448195a3266a513c48292bd344e62fc2ea83a90f165154b4397311c225e7484f91a52b7e0bcccfb544fb2a21754a2798caa13f240c1d4878b0baa5e74cda945503ea3844c7a96fd28855b86d1389032b4662fc2ea83a90f1666d4a2a890b25be5bd4bce95bf915e56fa829da271222240cad198bf336a5154829890f266a490c7ee890d25c65b8484f8900a0a7689c48889032b4666d4a2a890b25be5bd4d1a55a3ab46689ccda890720a604e448794552b025d7c48655a392164cd44835053920e243c0738905266a414cc67890ab45711848f552f5a5ea68aa969c3a9115e4b4cad15a27b44e243ab56d6ad207149e6312935eb44f240cd1389070baa49e448499b528aa53940f593832dea45f489582f326665004cd78f8526ce03a41658905316e460c95e9887120217d40db887110f2219c46c825327023d34af694fd23a64e541498e7aa257689c483890924f25394b7a89030baa66d4a2a917d03d644ac9c18cad1a422e5c6378c1f150649944858ced33862d54cd48f3f1e460384ca88b1d2c9662dcc6596b5335e655c4808a9916da602c16582bf2dfa094cb95949f2bda08ec811907b2fce309caf095d71216243448199b51d4e559c3db887126926522791da27172e307c5419265336a49e4484890729ca4e0c48599c316aa66a479f813d19da24340f5912b2dea32b469089030baa31bca2a990b1e462db4ca6920904a65cacd0f8b1d2c9657b411d8ebb2d6a66bc841976b32ae602c16596fd293e41ec81197e7184e5784cd599b516aa240c48385d5172e2424a2a8c1f150667c4d078b0b1c1e5cdcaec989505da5b54a9990a0b3572a64aeb890b120666d47539349335565364849279344e241ca72890b1e462db45cb8c1f15064994cda938316aa66a479f928d19da5bd448185d528aa24346568d2118de240454b9a3928da65342f999f12e02568458598e930163cf4613949f2bc2408cc4e8e0f312a4d14cdc8b1cabaf383cb9b989505da5b54bf097869e4766d49c199c3121a5bd40f589030baa51542f688cb093a3c8c12995d72bda56ec1ce8fd532ae5e7496998c89e47243424e88cb0bda2404ad093e91e466322ce1c90d12061754cda9455120a670cc3e85ed1196127448095bb344953964819a2724f22424cda924329ca04fc6da96ab03e265fa6dac903344e49e448383eb0baa66d4a2a917d29ca4e0c486890b1c5a40044848db52eb21e0c47088db32de07ac3b7876d32ae4c146f0839d1fb24d1ca6f99a32dee5bbc8f7863f0d161f2c90087291e05))) (q (ReplayFast.packedGroup 6 0x320cbef591b921e240ccfc92df121645cc71bc3eb1c6d67e6cfc890eaf6f48f443c97b6b3f345cc4829053323217b4ae3890330de07ac8ab8a8324ca2dac7a185d5229230cccda9455183e67e43318661195a3484c8d98390c8e232c427849d30fa0edca2b92ef200252b44858cef2c2e0bcc157953f27ea45fc64199af25862e5cc65964b1e7e5594d05927b24665acc1398e4719fe6334bef91d3316668b4637591ba0a667e46908663195a19848b98905323217b4ae3890330de07ac8ab8a8324ca2dac7a185d5229230cccda9455183e243482599af2c96573cc8d9a0b24ea527cb598e47284a0bcc15793f327ea50bc976952f172e4844c5b98cb1532526c24b94a906c23acc81a86612936571c0f593ff0f2226c42ea847f2ae618ac3e887cd0d2a101ca935035ab2a40d4c618c27261a4a1ca9e8879284e3e4c5858b55331950968299149183e240c4829157150649945b58f4333f245ccc8c890d2096592cae7991b24ea66d4d05949f18665acc72399af1a02571c33085ed287261bc2ea9455121633b4b329629284a542cca898cb2936320c24b94a906c24c9aa85d91920a645cc481986f120a571c2f699f9121a3404cda8a8324ca455c825964b3416452460f8b6b1e86573cc8d9275293e30ccb598e47121633b4b3281eb2c5250945cb8b1d27fe1e446908663195a26c4cac950b1be23c641a89807279236849ce8a9918de2c2cc7498b31e824c34be48c773125542e6568c1f22fe518c759862b0d2a0d54c748c27261a54f4a855425a0a645cccd7913f209607ac9ff87910cc250e448185d5336a51549598c83264e0d44bce9425073a4bbc87653279a42198c656917f28c656fcbef8c6f316567e6cfc82af2b5e414c4818905336a51548b9991933f207ac179942f242261bc15785ed2b8e1754c7992ed295a4472cfcd91922e6241482985ed2b8e240cc3781eb0baa66d4a2a890b2c5247be8f7908732b2679c97694ab1e5b4474c7951efa3de3cb2c8cc905120645cc2ea99b528aa2444c8c890f122245cca1c99f9120a240cb32890b118a66d4a2a9327109e1274c3e8f7d281e0abc1438fbd298e649c9cb8fcf31cd4c9ecda94551206241448888c5242245ccc379157150649945b58f4320a645246198c1f264e2e5c79f927b2bce0f7454c980d2046391c63796b3284e602c78c93c931aa443cae7580da2e6241448893271a422e5c6809053287267e4481966512163ff46778e6f195a455c5b58c33183e2a0c9329735206a592c5ba98c32b9e646ca148c272d666032c8cc9090f160ea4a7498bf2f56227ca478e431ead639ec7391cd23a5579e82991491866240c4829157150649945b58f43183e4c9c5cb8f3f24f624446908d0122e650e4cfc9665121661bc7fe8cef0bda571c7378cad2bce2c2c15795951e724be48a795cf32362a64929980b31865acc6138e4730194c9e4889173120a240cb3293f51215582645798f4abdf451ccab95ee9c9b1214a1c85d5113a66dc4878e4d29be48f4b04581b920645cc2ea981ab26766d4a2a9053120645cc2ea96ff2dfa213c8009933260a3acc1ce83612f3a4c9c9db879127fe24026e3d0f91b8d485623b9942b36f66dc4855173b36a241c8b98139242a240c8049455120a241c9fa9919121e241c07389052b8e4fd4b35890b1bb64ef48e492df230a506c0c382a903d642ccd1191e1244966364858ffd19de2424637998d18ee3cf4b518d0118de472cc2e8e012ab255dc9e55215a42a4fd448354278f16509a90ad053120e66d48b989030272515448592df242a63649698663290a68b49fd99aea90b241ccda91730272571c4825215921631bc90a948522e6240c96f866303d6243ccda890702722414073935b00fa3ca49de8255319e532c176927ea6b766d448391730272571c482548598de52148298903120e45cc487890b25be039c9ad81eb2bc601f47dd8fe52b1a5f6a9adc907336a45cc09c95c712094b4e48798d901ce1e2c96f89051fca4b4c7b281eb2bc64d6c45792df120a47cc1db915f26c6105c480978d345a4fecb5b535ba6b656369be913f2d6d521690a9053229230cc5cc8c1f1506499448399b522e62d54cd48f3f24f6240c09c928d31aa602cb598e4712164b7cc5991cb1a4233b4482915716d651546f68df5290a45fc88085e1161663a49868c772b1a476cbe496d525ea484465688cb30c1476e8e5985d2516243c48380e71a424a74c6d91db03d601f48e499af34464ef415482b526aa682297aca8325e95ab6c2e957723964a2c94e8e012d59563648399b522e604e4ae38904a42b242c82999b522e60b748a48c331732307c5419265120e2d54cd48f3f24f6240c09c928d31aa602cb598e4725be62cc8e58d21121e33b4482945501ce4854ac68663239266bc65682b5227e5564ae3807d1e52688c9de8c8304aa42848ba93912aee4cc448380e7209a641c4868f1309da491a998d64b319e4cc4a9290d11a024c34a849826a42b22749548905118a241c1d18581290a4d4490a95b3224a11fc8c895b9210201f448087a7088e52e2ac6d5c700fa65647dd97daa90b0e8ca425173921e66d4483917312221ba4481889f28aa039c14d83a90f16421c80f82af06a2242c317958d306a3d928b9c90722e601f4484891120a644748c7890722e601f49e9890f01ce) (q (ReplayFast.packedGroup 6 0x4434aef8b0aaefb50e4d10890b055e24447e289011ec3242c460884f0c8e5154a48920b335e472413a82711b863ef47a794c725763d848bc8fcf2ef93baeb759173120650e4d108eeb12154e3e82996eb0c8e240c8b985d5336a51547d993b7248e1e647bd991d271d3bae15792c29c47240c8b985d51c455baecda890320a645cc48796eb31c22434775900f29d62a0cb25926516aa4a34c90970f16be2c7448492df121645246198139172e307ccd48f3f24f6257469093f3055e66bcca896872b5e0b0c15e8ec31c22487c9d3927912022a641778cad2fc249546e354eb92120ea43c592df0baa515416c8efd29d644a41a894c7203e479a807ceeb12064b7c485973512193baeb759173336a63844ae81eb28723bac90f900f121666bcb368c6f2f2e3d649a0566da0a6452461999b531c25bac09c8b97183e2a0c9328b5533523cfc93d966d2c964a34c90970f2d66391cc5991cb12ba45cc0f58eeb201e33b4481921f2166242c7d298e9261a31dcc2e928b1a4266bc89f9279195a5ac293cc90322e6175482999b528aa0facb7e962c9f4b1754a2a83550976121c7d292791d864c4c285879112024ffc8664eeba2e6414c7378cad2dd607ac48698e1121e66d416c9149186604e45cb8c1f150649945aa99a91e7e49ecb36964b251a6484b8796b31c8e2c7409f8d211a02240ca2a99af227e0b0c15e8eeb2e5608ec119907b2b8648f49f982af341e4bac54c92bb1b96320c13794c923a643d4967914f2cca581c08080f925022db47978c6f16162cbc7fd930d316631dc94e8e0124ba4e44c6d9111291d570e82991732dd607ac487890d31c266d4737966d120644fc775972b04760af4161823320f632b48a48c3302722e5c60f8a8324ca2d54cd48f3f24f6592c94699212e1e5acc7239439163a34846809455121633b4ae1966525522c2cc748b6d341e309c9868fb5153254f4be491cb18f25564c2e95772dbe53bcaa68f19279247ec77686e91de13bb682991491866307c5418c6f1dda499c950554da2e6414cb369439163a66d4c7096eb16aa04e45cb8d211a0224348a48c331206515460f8a8322fe56fc637929d1c0255349509553253e4964b3e548f9db64a82933cc8324cd49666d49258acdb243c48680e120995bae486890322e61754cda9455122250e4b75890925be3bf4b36878b0752227c485835107c61084a478e1509865cd4a758e431c8246ac2d48f0cabbf0d5448191730baa66d4a2a878b0752227caef96f130466834b7756eba2e6414c4888e6f121e243448191491866307c54192652dd65cd415794a5163a592cae78b5524e22d7cc90927524f63e5c82991491866307c541926522e6244448696eb2e6a592cae7927131c2243c48194a516aa648493a927b16be525c1578e6f195a348468099b528aa5994954889d16da2dd4cb191c927ea482ccd78dc3172e683c7a782bd30164ffcb598791047608cc723907b2cfe309c986953d24f23ed4be48c792c8e533cd1a59639506414c8b98911121a5bacb9a964b31c2243c4818b5516be59945b68b75113a4aa48a48c33183e4994ae79271324249d493d8b1d287239bc6568d211a0266d4a2a99631e5a2c2c5cb9a0f2bb2602c7da974d2d665f24613930d1c8e31e4a9e997c9f2f56548a793f5172e4be4c058a992d6649547cb8e47214949e61aa883f2ef649e47f956eba2e6414c4888e6f195a348468091491866240ccda9455183e2a0c485966525522db4b758b1d2c9637e4b5a927524f6646c58595d929c65bac58e8a832c96646c58595d920a645246198c1f122245cc481890b2cca37e4b5a927524f663b45b68ced287239bc6568d21121e340448698e1336a51540b8816f256668fc8e48b55346a421c15482b516be31bc5ba8db120465accc59924d292e093cc9f907b30be512454c900325564b5a926c91120a645cc481966516da39bc6568a8312022a5ca36924d327d538e5cb9a0f30162a64b5997b11c8e2dd4ba68c27261a54f4a71591b922245cc4819439336a5154ae1c90b113a570cbbd92aaadd7243c48682c7335d570e485889d2b865dec93c58ed922245cc481890b113a34844878d0131da412c48658edb2c63cb458e8a831616576482991491866307c48891731206242cb328df92c965ad493a927b16da22749548ced1cde32b4cda9455172e683cc058a992d665ec47238b752e9a63b2cbed6470f163f94adf4f2d920645cc2ea9053336a51540b8816f25665bf47fc8f2cb2c70d5425d8fa50a16658c86652d79206242c44e917307ba400ca2b847f2e264b5c337997cb1c3240c8b9986f20a6638448199b528aa45cc48285ed2602232c9089105093a213cb758647323632b4c8c8d2133f24b7c677890b12125eacc5f915307521e2c6369157150649945b58f43229230cc60f93f5345a2e5cb25981b1e7e682c76c953f1eca3acc93d98b30dce18a4b7691ff2046320c2aa97df272e1fbc67f5a2d921e0abc07091c8add76384cfc9919120645cc2ea95652cd96386c8d90533232240ccfc92df1212454c636890522ae2a0c9328b6b1e8666d4c709173120a17b4486890f120667e496f890b12125eac8299919336a515491e889f260a4bbcb7558e1921624347fe8d01195a34844878cef229230cc60f926527ea63845cb964b1e7e682c93d98b32046) (ReplayFast.packedGroup 6 0x414ca3098e1921e414ca5184c731c166de48887010f7a409a79bc90728c2414a9f0c08127c1659e488852732cd550eaa18f36b36b414c3488dd4b1c30adc8e459a9a8c2414e487905333526384cda99b72dd6240c8b994551c9a57bc896890931ea3844b4393f2abdf213ca1c890b25be121440c81eb2bde655cb9294df25a1393609c85d5109e124c72691e510f23c4acd4c90f336a240c829917331c25baccdb890d1c9a2574a2a99a934020abc48491c9315e63d2cd4cd21336e2434cda890320a645ccc7096eb1c9a4eb46809149186604e45cb8c1f150649945aa99a91e7e49eca4485d528aa242c67692df34764f54b0481eb161663a463799571e72309c986902318ee506cd05904d16da669458e91cb30ba576494597f5251e5b5488a97c9253962beb438e10a53b346494e98af2dbd3936a2a82dd1c9a54ec487890b12120abc90599af257a4aec0db826f2ce9413648680e1209966deb75890322e6175482999b528aa2444cdb9567121e50e442784932a5252949fa8fad122248547e7890f2ace0abc4279a2109265cd4a6391c91b866544b2980e91e9e24444608647335e09d495d92eb22f23adc88e8f7d33be1af43a2940f11b2237c74d4fad9f5a5d6c1f196809d373a6c7e459b7921e45cc48196eb122266d4a2a99b718de227cc7a59b7a2e6240cb7599b7055e414c48894a5121a37cc6f7953f1a0239bc65698e1229230cc54192651a425cd49fa8b1d2c962e5c97c8b552b9e49ac54c8b5f324249ecc0590233166629c44e999729be5432c53ccef314e31dc986998129b243e2cdbd6eb22e6240ca1c89110baa66d4a2a890b090a2274cdb56eb921e6384cda96eb22e6240c8298eeb2a5204f448483a90f163f14480884f0c8e175471b911906a20d84a18979d20f2108492386612b724bbca2b8e1508c60894814849909fe00f47b451199a42446471b8cad336a240c82991732dd63baca9498e125be242ca759455055e4b0c641945aa233240c77592df12163ff488c89031dd64b7c677890922a631b48299149186666d4c7096eb22e654a409c8b97183e2a0c9328b5533523cfc93d902328aa510c6fa98bd16da4a34a8890fd301662cc9418e37195a55648808fc51532592cbc397e72daa4c34be48c77253a6264c6d95091c5138de4818eeb25be242c71b91729c5366d4481905322e65bac775952925be242ca75890919de454c6368cad2a9e33cc71493dd22363454951929f19064a6a775c90f20a6452461999b531c23bac09c8b97183e2a0c9328b5533523cfc93d928d22e607ac4ae96eb1f8a2404a1c89030baa5154c6b9233121633b4800971d0cc619849ff9457195a3484a4d8791073a388cbce83552b7e49e458598e918de3ce4986902332425c3cc598e0eae3b240c8b996eb20a63bac0f599b531c22574c6b92331216400409f8fc51202213c32385d528aa50c493c971d07463c9471d8dd32b72526c75d92bd25d64e3c7dd836b23b2411a93cd053229230cccda98e11dd604e45cb8c1f150649945aa99a91e7e49eca2a890322e607ac4ae98d72466242ca1c95bf18de408c8bf8ced251a5bac7e28a991202213c90f995705e20bb469092791f4a32b458598e9292e3ce498699af2e56412cc908c77057a08cc58e970f12365f84c59989724965f24b5658d7a0a645cc77581eb336a638409c96eb1f8a240442789030baa515473788c131ae55948f2886710f25cacb7e87912c265bfc82991731dd607acb758fc5120239bccda98e12e5608cc11d879128aa04e448185d52aca66bc8f2887b10f2219c4ae9497298e0af413b9665200254341ce918d1c463c94b0696f72f3a5a3c7cf867b1f9a46f4b6d99c7123641bc0b48ddcadff66d4a2a98e11dd6414c48191730baa5bacab2813923ca219cb7f887b118239bc7e28901109e50e4323943126fe4edc7b090532dd6213ccda945531c23bac48191730baa559409c91e510ce5bfc9db81eb1f8a2404737972b0f225bf446f88d910f22304323996f23de13ac4084f6192160abc7b08f011f9e242c2ea9455292247248128dc32b7252ac8bc84eb036e4432b09d61332660e7486f890a9dd745cc8298eeb0cc22444cda96eb120650e4d1094c70baa584c1ce94551d6e242c15791c927ea370c07492eb1e9e06dc95d8dd12f66373c0a490191e2d531e48582af24164724cd78dc304ea09c47a792bb1f7a4baca638eb73286515a775ca8324ca3bacb2595cf24e22c74b75891120a645cc7378903287268847e28a991202213c32398e1229230cccda9455183e50c4bbe8cff1e023f3c6909985172e3cfc93d96cd16aa2d7cc90980b2d66391c7f783e322fe24447378cad292a509c6378c832d213fbe7be8fad1fde584ccef983d1f06134c5b6981d0c3a236446f8c6f2cf62cc45ba8eb32a2262ccbc398891d7e4c3490c56cda0a645246198a8324ca3bacb2595cf24e2307ccda96eb122245cc73789032efa3c04cc28b971e7e49eca2a8d2119fe191c4279431163a3f1454c93b72d9a1b0475f98bd220254445aa8b6d2d6a5d2492a90f92f0e602c613930d2d6654f47239218a21b3eb41ce9495319a5ecacc2cfc51202213ccc25219a3962d548b99053122239bc65696eb120650e4d108cef12163f1454c91491866307c54196d52f9231e4c2e98a724325f7494e8da918de))))) (q (q (q (ReplayFast.packedGroup 6 0x5f369e497cd2eed39c6cf191751ce24f92762cec534115a168a497eaaea7244437897532d0a552ace0d5772ab267029d9c90f276624341639322a76764549d9963d121d4ece9d9983b12015fb68a48c6f2fda5a9aabed57d12215d4e48886f12ea54ecec8a93b2aafb2274abe596792222314cb3554b8a6a677aa46c4931032141c79953e1921e414c73493e129196676b2890529c1359448294e0d8f32573c3238e0d1c120e74b6e5075a0ea573abb6d76d12113dc67b882c533395db67b2947eb3835b7ca8499c09b3f30ccc818d9eab3350e4484878b0752227c2ea95cf20a65664bb186932ed9453eabb97eb229d3f5e8118c8b27225564aa798db1c3a3f5ace0d28524c667027ebd26f1fae33fc7fe954aa29f322caa78edb24dd3f5e7958fd6a4df4444949929731a24984942958f24de4f32caac9070a5e65527ebd297250a3f5abf2ca832c965f9ca4497e4ad9355dc8b4d6df250949be9378ceead175e4cb4555419dce5a2a78dd8b92d155e4ebc998b8a48b4b74c5c551faa3e4912c00cc8330015c069c8985d22a65c02c00d80130ba322c78d57bb8f365eea783d5cf1e0e55048b457e59506592c5b6890526ba59fcbf296c9229e5e1a704ce090d6a384c70b5481a9025ecac63c9010f4e631ab1fc7992c7d367e8a49280a65b30ccbf8932cad9741ecb3f500b9202111c8054f6792123d9c7b296caa2e73d4c3b09776af8f30ccbe355cfab9e240448691731b3e24148299403120e66a4b218ec3225e07dc0fa9010a807594482959a99206414c48782b72b9e2404cd4890725da649289ccf650a2e5e42996d1491ea95c0663797ea9b3f573cae3514da6ca3acc248857aae8f320cba3524b96aa6482badd75b12196066c0c924b18524532779cded1de536666cc8d9eaf274994bc9964aa5bb5a4cc2d92dcab1f346cac752639a32498a7d0cd191f414a1668c958ea5c330a49704dc59a42371294bcd21252d497e690925e9c8f391c9425747ae8e4a12811d02325094a067239280a4a7494cb8057f9aff25c02c00d80118f14ff69fe8902b28b651448658bd8a4262f2a94d52922e541968328910b0b3616448853e991964fa27eecfdd121d4ae616292b89cd336747345273a4e64cb2935d26b2659573eae791732272414cc5689032ca2490a8d1c2112d8d573e8299139121a573c48291a3120e240cb21940331c136ee487890b2af603a4c4358e1ab9e24148b99139121a243ca8791a3120e5154829813f12066384c56879907d65a0c15b95ef239207c496081030c921dbc6dd95fcb1c330cc4869139121e45ccae789052346241ca87945520a604f409f89030baa6384c5683eb2c86460c541926516aa4a34b418b9716da348458598e9056e504ccd795ef1e722c747da82bd058636740f881b32582522c7488c292986621cb9b98451906602cade92e129ea5abc67682ed05e2472cbf087990c92414c0d9913f16162a648b9890d15061dbc3b695f31c1a3fdc96a84d918de2cc463b985d19164a2c810929b20fe3feaae7d0532b9e414ca30917320a6240c89c98ad2c866152ae7d461120d500e89c890d22e6414ca0189070baa07ac11c96f52ab6632c03d981512095de648488af2ef144e689c90532ca2241a89cd1392ca2414a89cca8324ca44e4b2595cf16aa64845af90c7120614848ab85ed163a24348b9890f1a4231b44848d0120a62e5cc05926b2bb212ec8b894d11d4a56ac95298b7195a242c67783e707c656c454c8fe31ffa42f4bcc8c83057a0b0c99697b722a6408cbef94192cfe612c92a8aaf155a61a4aa155d9950644e4b2592652b9e2d545cb926b3242602c48185d5218e148448483a9163a34844878c6d22e63404486905316164e0c15b95d9265a408c87c89030baa431c29089090752628445794ad2c86414aa56d8cb29361b9ca5650f9921633bc7fe90f92c86414a87cd855319662dc65695b115323f8c64190f92392454ca0c96872fbe5e543749672a95b45cc48790532c86431c2f6890912060adccd783a90baa47249b494ad2d0e5e5289cc90d121e038489c574f921222bc377974ea1f32d545418b0b1e722d7c87c8902a18f431c4839173120a04e4b6258919eb257a6a4d95e8a18f24248b990c7120a240c48685d528aa243c829813f2bde0adc8e499af07525a1c96f98911215431e4869173121e241418490c71212240c7ad913120a60adc1d485d52ca266bc8e496871ee263c4921972b0f1a4da4b9795852afe5e74485923d2935431e829890d218e42f448550c7a5be240ac4bcb2f1662625c863517392062a0c9329053121a45cc789890b259a592cae79271163a42f47fe8cef1e6e244429785d51c9a638454c912d1212454c6368b971a425bac680920b2152320cbd88f131216414c4879173121a482cb7590a919060ab485e95af15064b34b258b1d1e6e590c7fe8cef122214bc2ea8e4d31c22a648968909113e0ea4374915318da2e5c6908d0124ca45c482a91dd1d22602c9969023250238cc71f9255336a51fc1aa8f1930663d92bd8cb0b2bb25ec4b80980b24e64cb481192811c662d5487c5055918a17b4c0890552f7d3c4e96f912da0a645ccb7582392e5607a40f695ef921e0adc97591c89c9b518482957bf8dd251c49f78f65269a1ea4bdf5173922239bc79b56eb92023cdc48885d50a5e) (ReplayFast.packedGroup 6 0x3f74ae4554b918a149c1de954aae832434ae4974101ce243ab4cc7a92d3157269fa95c91202376cacd890f2ace2444b619a40ab935e6c6ed857f2b36243c07393b32b92448cb1b4ddb921e039c9f98ddab0732424290884f093a232c323983920364c0490894310afa160c7fb8feb2fb21e5c3d2872f103a5f4c874902c9bb75e6c4858ddb319d448ea2a85b12245376e485979b2b36243c0738075030a376c8a3924712223f1448096c31216213c24e88cb0c8e503c9078817076e0eec759961728622424332866132b25752923d79b2b36230c293890b228e213c24e890f01ce01d40c28ddb281e3f1440b89011fd6585c1b092472139566e48780e727e6566c96f890aab37243c07393f32b36243c9fb92b320125e6c9a596c330dd566e80481eb047a243cbcd80e727ee4acc485934b27fe566cb148ff931e54276485909d00ea62141145009a012243c07382af23914026bcd93f71222599448553f7af36243c03a93f7201224349fb93f512164b7c48780e7239266bc16180752476515495f979b030a376cb0281eb1ff258b42c09211203650bc24b82ed28664ef4d1190a0a1d71e147a953f7921e01d495f93f721d6039c15798c51212459c9fd8911113e389a9fbd8c527ed6216485890928c2243c07391c90dd2421cc42509da8c224243178663213a1dec1d38f7b083a1a729fbd2df1215631648780752476515495f979b01ce06146ed98c5047a2434a30914918662e6460f93b3163a5e6c8ab890f00ea4afc5b592691e7e49ec9fb8d0101ce63649de819d2e2a198c8e48cad215a540c15782b5014643446768a992d2649145aa992126ba602cb3f99c0ae2b243c03a923b28aa4afcbcd8911118a4844073911d1ff263cac6cd5c72f3543aea3090eb12124fd4c6c890aa29f4f5c8a750eb9222243c03a93f701ce0614bcd823d2b8e43ac33182292392025c157810f011e242c76897152f4943ae487807527ee4eccbcd8185121a518495f923b28aa2444ae3819d01ce4ef46ed98c5118a48447bd8c83229230cc5cc8c1f163a455c5b592691e7e49ec68090eb220658647fe8e712c5a4edc7038cad06c22a64b49924516aa63549ae980b2cfe4f5c8a799c118de33bca7487c92fb143ae9d98075121e5e6c0c29461257e48eca2a8911047a231490880e71bb663148a48c331732307c58e915716d649a479f927b1a02242c676883f21d61e643d3998f195a2a643829693248a659c5aa98d526ba602cb3f8f733381453e8a497c131664e448a750eb9ef663cc7fb897d0c7643ac7cd93e306a6106c8f4543392024d2ca1983690ee264eaa9bc66310921b14a9b579b921e5e6c48296a72f0e5574073990b266a242c96f8139030a01d4073817f032e06340f59873286e418c12690b92ccd5e6eaae890f2f0e2414b618fc51201488e427864725121c8c1b08fb2aabb2414bc381392d4e243c03a93b3121a0c240c280e727065b0c0bf91252aba543c9118909216624043d38369121e3fe4cac93f31f66242c320863b0c5e5894c6397f72f3657aaaaec90f2f0e2414b61890d27065a9caae89092766039ccac93f32556242aaaed6a70a5e5e1c487890d27064ecc48296c312020da409c80e700ea06140bf9125047a55740f592b31e22242c84d889d12020da407396051ff2198c7a4970b0b3a4ff2bc3d6a72f0e243c48880e700ea56d4cb4933312155e1e4869787121e0b14cd75885a55a2424317889f310a38e41d094c0af0f243cbc3890b01ce0abc8e45787af0e242448886e92e854aae31792a9120217cc1b487a7255e589495583f30cca3fe4b8852aba5565c4c7575787ad4e241448797871f8a240475a890b01ce0abc8e45067a0ce50aa75ac91120c6688475a993caf0f08f461996a7122214bc9d98b1d1bf22db4482890f00ea2434680978722924ea4585818528c24acc60f8f0b292e2d548e482af056a0aa44858ced255249d448892a9113a01d488e92b30a5e4ecc2f983692bfe1bec3318f351ff254d42ce92ef27fa40c47bd4f3586d2198c9ef8f34abff0614aff95a7211d49d654c9693316a5ad49ae927524f64ddc7378910a6ef32b49bb95ff2a06423c382907b005650acaed942921ba0254a2999c1011e617c2ea8ed12fea3b4cc01903126093c2e78596a72f0e52da785d3f512153cd6488852f11c61bec8d78f351e163f04b1154b79202243c95987a7276617cc1b491890772244495492ef213652dc8e49087055e51cc70a9a30a8e751cc7fc9648a8e73acc7cd862b29831994a609456a7535a9c4889787120a243c8e482af00ea447411e890b2752061408792b3011e39bcaff9473012a510484754739202113ca395787921e01d407a80f329625a9c7378910ad4f24144878075257d42e685c89109b6f4e446db97009f5724047fc8fab2e214e6e48083f727353c169d697cca7f34fe478259c1ad664f5cce053658f3a0da442786472dba1aface0cc831eaa5c04ba399c0a8a74344a29818321b950cea1989009daf3b5c9b252b5909e451c95a5107a20e3aba991d8cf1209669e8039824a427484c484537ba6f624229cec353273952fe8009657297d448648087a122416906487890530de40240349a41334d552e6fb8df31bde17ec8a65009830a039c91d8ddb20114f96a8e90312091484e3bd9212a6a722bc3bd862f26a5)) (q (ReplayFast.packedGroup 6 0xda4331914133f664ead02da05120d585eb0b890b2f36241cb9784c727e5669e48486e51faa66bc28099a72d8d5cbebcd8907322a5cbcc82961712165dd486182af12121b943bd806b04a647e4a8b94011faa66bcaad91631c220afc11b99751df65c140c8976933e20ea49b45975af36241cc8a972f320a585c48597752186458ccba94fb07fa0ffcab2973705d65c14a5a8191205263e41b590171f1a4d3a861c6470cc61e6442786bd0d8a1b0c483890929c20d84bdd95171c22484c24996531e1a397472d90c3120e22e47b78fc90bae521a861d2052186236c92d978ea187191c3318799109e1af43628907121253841b097bb27e65a1c9d08e11290e587c90985d71f9244cc86188b930f1669e8039791311d5dd6b0b890b2f362434184972f27e65a1cbba5617b20a4b7abbac9070baa63c4a4351a3a3465b1c0ff9736a2c7068c8b15237a46e5b1a960d2c103e257bac82d79b120e01acce586630f32641426384c509865dd4bdd94e12c2e191ccd384df099a3fdca2e88e311b65ef4861890b27ca47547c0545d920e669cbdd951d0cc651743c086890d0e1a148619375120e14bcc9693f312154dd6bde890b27ca47549ba5775af36241c26284c32a3a131cce5879903d601ac486977511c6264477d97bd2166242ccd7962d1d7619048339814ac5b4bbc81894df2c595dd6bcd8907098a130cbba5905b3961e6433181eb00d65cbcbcd8907322a6414bdd963f2c2e213c3238ff70d821b14cd3997511c6236c3b697bd2186242c80093e51c5a41249be92cb2d42124cb298f3320fa655c45c8e1b1c316416b97979b120e2434afa85d5290d47569658f32ac5b67ecb164e1b9c361ceacd3d56507fa5ef4be9c90b1cdf4004824523da55248f4485572fae5e242c737979b120e17cc89297692fa5474648591d1334e4752bb4d76904a601aca7b91f92a2e66bcaa899051df60afc11b98f905d65c14cbf94b5031261acb228eb0afa75cbc48597d3121244947379769249e5e6c483899d0be6094c03594f723f2545ccd793f32aa2641470882bf046e63e4975986b1d623b0490998db12121b943bd89070a5e5594460889129ba57c4afc8f7cb1b75cdc1759705296a0624b22c15f2c894a2e94598daae5f4b7cbe9d9cb1cdd621ea0098869d3f198c3cc8f7b1d3d5da616597689cdf5e6c48385e7249e191ca7086630f323fdc36186c506c258fc2fa8e6f12121dec37297d30baa54c41d485a52e5d39bebcd8907249e179c427864729c213ac33187991fee1b0c3628e6f1d3a242c2fa97bd0c8e1e64427890711c6479437d9593200a175c74d4e9da35e3a749844e6f9cde5e6c483924f0bce198c3cc86471fee1b0c362963f12121b948a388db2155451ebcd9531121139bebcd89070bce17d4927884f29c213ac33187990c8e3fdc36186c51cde451c8d79015281d415e16299aea49f24349c1924e9cdf242cbcd89071cde5ef2927d24f121a5e6c48385f50bce46bc82b88af26a65a5c0f5890727421b9478e85971df666bcba891a29e3b241c9d0899d1e39415e48481eb1212415cbcd890711c65aac676890d1df60bb4cab8b552a1e16942cb991531ee657c63791af1906198c3cc9149163a17b46fc8b970be62a64b4996b5301649cc6198d0116da17d42f3899d00d6525c3b395fd183e62cccd79a2320460af4c4b907b2fce4f5cb80928b2fea20fc2438355262660ccd0c57f5961662d4bfa96d52f926004b6f92931b8a6344cc18fe5250a38acc279462a49f242ca8b979b120e493c372890b0cc61e644868f6d1c224e84be182af2b5e63d4c795517ad0e4fca927c90903d624244868f6daf36241c4ce830912160bcc17494551df63c72b4bc62f0dca198c3cc97092d2e3f247b687472f22212441c8ec9249e63ca960c035056e091caf792c12a2d415ebcd8907121a24244ce95f51e3957f601a90112bfa4b0696086c920ad43b6480835d21da4cf2ba6cb6d18664d74ba693d72d0954e62909538ac572314bcd8907322a17b49f7962b2e8138161b38e052ae14446af093d727225facabb8c8b22215ebe4868d011ffa5eba815d5772055593e483964330a93cae48796872af54446aa79110aaf355e448755318f32241c1f597ad0cd654c2bf9d28b1916636e94798db2fe5503e74e940e9daf213c482849d0bda148480d8ed72f772384bdd51119db64444795964eaf5f4a3cbf9d6df2c9f3714b27525fa4be5fccc68502b9916553cb1d50abb2563a74855564fa50a660cc6859f1920e0fdc2f984bb0ba667c4b278f6f236e40acbd7913f1bee5ed2b1dce1d1daa3714c689983250a563c688963b27994b1637292c52d8e46da962c907258a4004b1f9106b1bf637c80850eb921243acbe6516d9bea62f2c7cd8f900ba45b2b34c3692cd1535e7b2845522655d064848f652e824d32ae4c7a90f3237faba0c6e9113e0e9ca3f579baf365d0424e890f119657242bf80e729ae148488293e912025b0c48893332acd5726ae48ddb12224674ce5933525be242a8cecddb12225e6cba0890f2b922404c1d919d1ee24cd4c67890a9bb7376c99a979b121e01d4ae4974133aa56d4485996727065b0c9914ddba66a24046ed979b27665d04779983b0bf6243c03a95b50a4e232c24e890b113a1edca6a96c132ce3acc1ae963d2aca16f4ab0933c9bb7) (q (ReplayFast.packedGroup 6 0x17b474f8cad172e681cae68ded22d957366778c8312165ef4636914918662c74b498f1b183e3cfc93d97c12ab249144868cff20664a3c6e298d133064a14b6f9577272262ccc058b55324140ce42785ed2066382c26393f2b40f191c465806b2b920ab4ba29973340e07e4ae6595daf56242c9d090e72f36241cc8a98550bda148474f806b32ba3b04248857f23f24fccca880e901c65a1c78698153152384494c93a70a2a3954afb814f029a4384cd78f5d2b6646ecd04595daf36241cc8a8b1d21ce5eac4858e9f16aa550477397bd18da33bc9d0915330aa320c8a48c33195a2e5ccae8c1f1e7e49ecbe095592a1237b46fa98bd2f5e55dc9c898b33016492ca769692aa136574bcd8907322a2c7487397ab12163a7c5aa8ee72f7a31b49d0915330aa320c6568b972a1255dc9c898b33016492cb498a99300e510aa84ce9f195a5eac6778c832742454c48590e72f7a31b48a48c332f36241cc8a8b1d16aa55045cb995d183e3cfc93d97c12ab23ff4c2a95092f5e371442798d133064a1470e954f19165fac9eb98e92f36241cc8a84bb3022510ac74d8e927e65a1c897595d9d3e406abd5d2df1d3e01acb02539d9be220fc9ce53a19d3e01acb028908a1cf5e6c48398550a42439c44f98f521ce48f4c2a93a12f36241cc8a86e90bda14842ea8efd2f560ea43c5930532ba0d84977982f2182125c2be914b11be5e4428153a19d3e01acb0250e792123a7c0359604b0ab3a7cc2a90e72742243467f925f2762320c8a9914918665e6c48399151f8a2a64c2d8b972d263a4493d8e9f120a5ef463697c1163a5ad4c0598b3272232b4abb8edb183e2db496f8cef2dbe3b546e298d133064a14ac78d111a264f3441482952a9e51bc64597eb27ae59fc5aa935ca7633cacba2525fa7422434323979b120e64544279855113e230492f84932762393ca9094db240a0d9c7be8e59263d497ebcd890727422434c2a923d24be1ba4780889f0a5e50e41d4878b31224c1491190c0a4bf3a7c0359604a743439cc2a91532f36241cc8a8b1d1bf22db44828e9f00d6320c8a48c33195a2e5c7fe94972c0a31b48fc901b16aa307c7738f3f24f65f049d08e9f2036307c8738b55055e01acb028c6d30aa454c5b68c83229230cc656979b120e64545cb923d22f64d7492f954f19165fac9eb967f29125bcc37496071dfa0ea43c58ebd21465dfc8e8525f9d3e32b4641985522a6406c03590e72c0a31b4bcd8b97120e645458e923d22f65ad4c0598b3272255dc44f86e9229230cc6fc8c1f1e7e49ecbe08ffd24be3a7c035960525bd497e67795592a123874942925f1a2a4f346809565329e227c29785d32026544c7578eff26b20e84a029222b29f0ea43c59369335d4e869f980e901c65a1cc0a98a91c224a649d09737274e66bc15e994f341241ec0c490fd301662cc9c895771db652cc0c880fd2376058c1d48ef4a96763a49eb91112fd6340464582752a9e47b4a59963aa2f7241c2979693153241b48bd50e792164b7c74f806b2c09406eabc9744b0ab3a7c035960512113a7e487979b120e645474f98553076240448285ed0a42127480d987d21ce672cbdd84c7098a4cccbe957bb8afa127448397bb29a217b429094870bae669ac2ac90d2706439e74f90e72f36615448250e7af36241c482951b0f32198c48285ed0a424bbc3208ff721ce406c27084df32753a7e4878e9f2a2e5e6c48399152c2e24047548e510a5e14ac2969077235e0fdc74f97bd2ede1b949b385f32e6e66b49a194552f961e743bd8ebb0c463e2cc128f9f1da25004983997ea6875a849a1836324263f54862576fa70624328d7ce9f2f36241c728852f2f7a242274fd79b120e6454b0b8ea91ca23a7c48588af0c5e1dec8d7852b0a5a41dc48083f70be61b94bb788e10b5e5c24295852d20ee24041fb877b2ede16bc470890b0dca22bc31791af0a5e51542f995f5121a580c824997b06c63d7c73297912b0e152cb009087246e46dab84d70933de4a9c9c1890d20925804cbd836310723a3c7b14e9fac2e24043ce89092f36241c4858e510a5614b4297945507ee6454a87890d20921314cbd90b706c638bc42796491d3d3946754979b120e6454b0b8e51297e240491a89070be60fdcad582af0ef61b949f99383335e4bb4c4392f7121a44fcb63948721da236c47090070b9e4dec24999a6a97f242cbcd89072c2e24047549383297e2432728d79b2c2e24044848e51246a5ef2c43d33301d2621a91ac9070be64d9c91a4e51af36241c48599152c2e3aa448389010be60fdc3318e510772415c486884f1cde191c26298829d535e6c48399152c2e3aa415789010be60fdc890866327e66544a8a96689d535e6c483961712023aa448599150be60fdc890970d0f42198c9cd987f121a0c24ae0945531e216bcb4382231f55570648383f730fe238437295c1115e18bc8d795370be656acc4791a3335d623ec4796972e121d242e78e6327f212148704ea99212585cbcd8907322a4e6c48695f518664524bcd8907322a585c54b969330b62e5c480836907ee3aa4748927b163a5ad4c05939b121a340448485f331ee39441dc8c8318de242c8d78ced2e1a1e8433195372b562c2cc5a914111c62384a87954916aa04fcc7492c12832307c811974d1916617494599e322ea656c76299aea283) (ReplayFast.packedGroup 6 0x5666acc8e09120d5666acc890f2b96242cb8195172e615c0e2ea97032b32589c48490532b96242c7048e3d22fa4d9cc18890121525c6c75d9870ab974b7cb81c90f2b32589c71e90532dea5c0cc5695cb12025f3cca882b703be4712b13d62712121b941f58e3d2b32414c7049a052e46242cc388623283e3caccd65723a5be589e829890f056e0fac2ea8e3d2c4e5c8c704890f32a24fcc48595cf098a0fac71e8e2d2f595c8e7049722ac4f2414b1391b8ae4738f42ea83eb2b325c8cb409a052f9e3b948f3852b0a5a240482993832152573c0f5978920ee582c0d9938109e213acc029308ac17573cb0590489c7b38f470489069c7b566482990a91c7a5b74b9883dd03ea5c6c48056ddadba56648298e3d201624243a68e091bda37d4ae78df3317a24142ea83a31c3e5b74acc8e3d20164b7a70fc90b1e564d9c7088e1f04a65024349969e9c3f0e8c4808e1f121237b46f98901088e5db4cbd8f58a017414cb7a98ad2b961ea48054e3dadba26442ea83a32b9e1d9c3b4876d084e38f47178f88adbb5b7448483a92b32414c70489070baa60ec485944f33ca3fc44c8877f2f393fc679597311fe1513eb6e90532b323824483890f3076242c9f9944f120a4d9c7f185d512120ea47958e11288663d42d28f091caa5d92a21d6dd2b323824483890f3076242c9f9944f28862412b9bc90f1c12241c2ea89090752414c7958e112e6e4da4c1085a51e0d3d9e48486e50efe0ea4829890f056e3d947b391f1020268527f8d72b0f225e72b8dd053121e5c6c7f896872225679648083dd33c960ee96f96dda0a6243c15b95992b9e5b74c568f4512025944adc983b120e17542f9987712163f2cbde5877a0a6566448796dd2b960adcc3b995103be4712c3bd5992dba414c7a29651120e573cc3b9001315a56e4480983b27063b0cc5b852d328a573c48085f32b423acc31f884f28ae620ab6ed59920a65b7485499af20a65e240ee9478adbb5b74acc95cf120260ec47191e725a2414c48782b72c4d4b4696892af2cad4b4670495992b9e2404c1d8ec311c6479c9c1994512020f7c829959930ee243cae7983b11c6479cc5b852d18de4b44a369887200217ccad088e111b64e0ccd895b711721f7474a93c6ab6f573c480983b1d860f7c3ce88db11c217ccbff95a11d6666c4adb88b91d2a5a84310920703d642eaa36ce0920a65664c3b95cf120260eca368a9715062c74bc996d91616494c48788e3310e479c80083df0f3a236c47085f32ffe56842ea93892c9649945cb98a3316e3a44c058ee316da14b4ade92d1236a45642428eb31d024d928acd46d1506414cc3b8b1d2f26494cc05890f2b9e60ecc438ced21164e0c67f91592366229c2a7854716aa2e0cb7b8c8328921134a1193451ea6211c97098192e4a62c4ba397eb1b6e45fcbf956dd9c12241ab2bd5cf2cae39ba74ac9010be6573ccbd836328463a547af52d1ab322404c5b852d2b9e60ec47191e72cae4b42b6cc90f2b9e2404c1d88e3310e414cc3b95cf12025b6425d85f309920da47af56d9a0a6566448796d912020f7cae7879d11b62384c1d88e323ce17ccbff95a11c1212ecae79001316e14b4b6e95cf21b64b44cf691b31d66151ca46578983d65e228f3c90f20a6242c156957b037a0bcc8f38dc11b7566c6cd895ceab3356647048906ab33573c48888c120a614bcacc957d1c12687aabec90b2afa65a444e99b703de1c0c11c82272e5667a4d098900b43f687c48089110baa14bc1ee91f720a6243c15695cf118245f4d0794a30be62364322905d0f82598c97e8e7d23fa41d426f933cb43f382448892432b32414c7349401343d5666488852f2b9e2424c1e87c32b316156c2a96052b8e2412b02d85512023f1448696052f36241cc2a89010a5e48f4d075605ac0a638c9f980e901c6654476198a8b1c74b7c4854ef9acfe3be2b02d79b120e645448083690f4e17cc74f81eb2c0a638cad8982d228a3aecb1299af227e66fc31d98c6b0ab320c8a48c331d3e32b4bcd8907322a2c745cb806b30aa455c29085ed21ce4e848a997ab121633bccae8b6b30de49a493e979b120e645458e985522ae65745b5926930de5eac677890b2742454c8738521190645246198e9f195a2e5c80d8c1f1e7e49ecc038ded1bea4844c5e95b7340231b4be095592f5e55dc9c898b330166354a769244b00f406cbcd8907322a6574c3793a130aa17b42908e9f1ef6601c465884f0c8e61f4882983900d65812c1cd8390cc2515c9778e0b25e63d9475986ab1f8618a48ff81f90fde4ffcb0d92ad0aaa154c8655807a29230ccbcd8907322a2c74c2a915732ba2dac9348b97183e3cfc93d986f2f5633bc48593a122a6439c2908c831d3e32b4c038e9f00d65812c03cc6d2f825564bd79577272262ccc0598d5248a2a643d38369255e0ea43c5980734264cdc7398f9aa4fb243467f88cb24fa681c9a88a99183e40cc9228f3f31aa49ecc0596b3250255649478dc531a2660c94296df2aee4e44c59960518d9406e74f901ab2bb5eac48593a122a6439cc2a8c83229230cc74f8cad2f36241cc8a8b1d172e5ef4636995d121a33fc93e8a992d264914ae68def1be64eb49f7953f27622c2c60f98b516aa5fe4a8f926b3016367c88855cdb0aa4e84cae890d24fa2a64bd5890b22a6439cbcd8907322a)))) (q (q (ReplayFast.packedGroup 6 0x545c75998fb1f623b7cc9590892266155c2a9920caacb421c48688c12c864f44317963511361ba43db8fd3120e55944808903322a5f0c7518e4b255e2364cd785f331163f5495c8eb321da0d749b392ef267a63eca6b905aac6b240c88e985527a24474c8a86e9210e24347e989072c863a8c29781eb047a5c843db9565339608bc48087a9118258d4c4593cf255e17cc46c8fd526424bbc32297ff240140ee48085f311820ed481d95d3216e4caa9e8d3d1322a240a9e8d11d2e4224240f5823d2c863f4c48393d1339608bc8a187a933cd4f4688e98551205450e7e98907210e2434b219565120217cc486884f0f6e2304c0998c6ae433e6448154958a865252b21d643322a240ab21d643335e421c4868fd3120e5594b908901228623042f99529227e4f447e288c133925a6c0ef81f90df64512b21c90b1fa64d9c4835721921654a44818e9f30aa545c9b74f999d3e62b2843d383210d5e16460884d2f09421e84398551205450e43c88812285679e480836925525892877c9090e9243ba7f3cfe712213d4e7048906a4873a7ca79542ba27e66bacc3c0e90056661ca155173aa5245cc48889032f36490a8b9d5291d3e240acd9d9b31221414e82991730ebe3d4a8b9d05322e53826481979b1c11421ec568902ad333d94b4c4fd3aa525e6c4815547920224141de9547216e3f4aaa3c901120a0ef485b9546a7b351c49ec5659a73e37c4b2c8eb3210e679c7cc4ecf91be21544648ecea07b0b1481e5915b22a62b28a7cc33183e49ec8a7544d9b325132829c75b0eba5ddaa94d8ad12056456bcd9915120d447648198adb15a447448495291c12414c48397212c86573c42798df119614842f68e0b2af2573c8f390531eb2243c7f1827304e20ab4b909643109e62b4ab285d5223a24241d495b92f2a487c87290b327864ad47b29480b1bf414c48389052af24396ae791e720a63d647f18275315a559487298de9eb362b41f3911d12120ea4adc90532b9e242c800949b1eb25de4abc9794ae43243c8f3972120a5479e88e8909315a54a470491e6aa532444374889f2a52573c48888c107c60f9c7be55299c12241a7becf7d204d479e48791e72a5262b478787a92a2e6472787d11d1212479c48790531e1e5ba44839529055a4bb4ae7884f0baa0ea432393bf11961484c67849d0bda65cc70592050a02633472e97b3212607e40e8972aa77f447448498ad121e414c64196e916aa2e5c48395291fc6573c1ee95650baa0ea448293bf200233bcbc995852a2e3842bc9d11d1212454c6368a83163a5e4cb2599212b3249acbe091e7195a55645b6890530162a647878f2f1f6a5064be3939120554efe482890f120e54a4c5683e7223a24241d4949b1eb24efc736878b2132545c70853bfb15a241ca4d911d12120f9c7ac95cf0c8e4efaa94d11d25be242ab74d6e920a53c3ec56890107ba3824483511da23a3c3c480952912163d148f38fbd27c2241a787d8ad07ba3824483511d9c12241cc5683e31e8a2444ae783e71efa414ca94890b037a479cadc88c10c8e447478781ef1ef24734ccc884f240267847db8361274954a6a9495cf1e8a2444c5695b923ce414cae89968aa5338244834f45b15a56e48f38f4520a562b6c568e09120d6786829890f055a573c427864733c162b6acc98ad2a5262b4488999d2b9e414c48792e312160ab48f392ed259a5454cf282391cd25cac0f69010b3cb1ba4ae788c112026794b24962eb33b667448498ad1f7a62b4488890120a6243c15b91c928c26544c924fbda3ce414c11c89110a5e573c46085d5121e5cac0f7996912160ab40de91c9236e09c47de97b3227637041ce90272d7a62aacced1e720a6242411c999d1cd25cac0f69010b33b566448087a7315a244429785d52b9e667442799e5216a0da4b40998b2eb63aca9d2d5cf2b32191c35a93a51ef562b6c569753120962b670485d520a6590cc655753aea662b448483a9121e479c2ea90532cc25a847f195171c225cacac1879126d226cc34990caad4362b496f890aacc362b448483a90baa5982ba9d5992b9e3f1448058adab32573c82991e7315a3f1448051e7a3ce0fac7048906a3cf479c48495cf2ea65a84ba7890b2b9e479c484877f22ee5664b1f86e520a6659470495312c9e2414921957b1fc60ea42ea979d2c86213c7b38df31bee5cdab50ce09120d5d4e488975311c63824483574fae9e3824483574fa3ce242437288af2e9e5664ae7963f2d425cb28f3d1e707d6382448351e7a3ce3824c3e51e792223824921587dab32573c42789070baa61f492191e71b36490c48395cf20025384a8d98cf31ba3aeca8754e1ab32366ca7083691532241c2ea95cf109e4004706963f2a3a422c5418b1d2d164e6cb259243172e414c48782b70c8e30cc5b696b5301649cc7378eb71bd20e74818852d2596521cb2a901d027a2d548e499af20225f9407481f1036647b4c2c971933464b1413a8ced1f6a1214637990319fe5fc499697c722fe5d1cc2e9501251539beacc89072b9e58fc737587d920a61f4c6598090986236c70694571dad521e26f84eb290d543e829950f027e57baa70d59929c2573a6cdc9072b32573c42787990c8e366c33186b2aa03320c6455719ab9e4b2c4839001109e191cb8c96a11d5e13ac1ce96552a01366e4878d9b1fd1) (q (ReplayFast.packedGroup 6 0x3a4cb0f57e99fee1b0436286c32fd266cc7a3884333762c2cb598ead250238fcaac93d732863ff2a3ec64130aa3f3c8a48c3324f634044859173195a5e6c48394f3315a46aca3e91a122c265c46378fc916aa3fdc76790a70e4232648a759439eaa5c04abb59dfaf36241ca7999d733be650c7e74f01b15a08f4c2a890d1e0245a4cef58b1af36241c2ea98b118de3ec47c88e431eae2442940d2811c8e454c7335539a2e632b2cbbd39132ed587ec56979b120e53ccb41840b0baa6554b0f9539234e66cc89a8905224a3d1cad288431d6200c46d994ccb2ef5564abb8ffcb287242c3238f77109e5e6c4838f0127a2650c24c9976a2d362b490e8fcf331e45aa7feccef121624346808ffd22d13b3e76795651b9a454458e8b97121e24347fe95cf1a0231bc4848ead161655b415783dd0822102c48097b9120a2db4a4b935d120664c4b3f8cef2b2a4f14a449817259e320cbe09559251e371494296df2aee4e44c5981bd2da2079c0f2907b03160bec9154ecfaada5a0c4815151b22a240a6e6d79b12053ab675698b4aacb320cab28cef1b9a307c481979b29e62e5ca8f91512cfe4d745b68ecf2c723a8cc174ecf9d9e3b7c5988b2f0a32147c6d4890f055a24240de95cf048e2434cec959733b6474c8b09971226a36b402b82871f921e5cbf491e31d0618ec3aa91fe9b9b30ccb598dccaacb240ca799087255246acab299949b9b37344868ffd1a0231bc5cb951f1b5236bc9b697c12ab24a3c9b6890d1ffa3404637914931624e44abb96df250a4982b64d5592d9145a69479168ad934a3cb645169a2d23712b64d6c91b89596eab4965b2b2d488e9118efe9e0b3c144845495ac720f8ca4a89109bdb37b49ce517baf3664548bd5855921e6154c565243a4863e647c75261a4c23e849314dc5a4c2371494b54a5a94a2442cc3c067330d380e7018e04b47f68fc4885665acca2442a13d4271221683ebcd9a0f12214c6e98d890e9d9f17c4767503da07a243aa8bd517121d3bf677e89109b9b5e6c4815a13af36684accad79b332a2442ce5d9cb22396556bcd995512216446bcd991112213d1e7a38910b24b5e6cc928910ac3f5e6cb0f58cbaf36632a8a5d79b229624426eacdd512215a0ebcd9682aacf559c4885243a48662b27dccfb93159466ec56919b1221378e6f19529121607d476f81e912123734c68992b3022243c9fa99af055e45cc483913f27f64bb4bb385ed2b2e51c40fa992b2b2e5c842f68ecf1dbe07a448484911e1a144c72d85111cba44cc765947f1f9263048748797082a3b1aa38d47106c213e4b2d8fa6a8e351c475986292d316046c0884bb1c12241ac08c1e9121207d4a3895291dbe6344c9599af227e60449a687a90f321e943cb90a704521e34b2c915b1eca4e7c82f8ef6a69b2424a38913f30223b7c9a6915ba7de241cbcd8902a0bf1aac82f84ff22b643bc7ff5659a8e23b7c24884972cb2515c1dd8ef71eca604435486a52719378e6f19589322a240a6f1d8ad120556260f4890903ea562476f8ebb3256378c7ed91ad32d60eec9648ef712061d241dd95891dbe467cbcd9867120e17b42dc914d06c266bc89f965bacb617b4b9084fd218a44e26f1c66506ce378c0f4890926963d4c48781f51d1a66bc97185ed227e243486282c528e9378e6e681e912123d4c0fa8de30cca0d9c8928eef27e220fc1a793d89ddf449448799af227e4fec77790c5288e51d27a9c4c51ea551d69db94711ef5378e6f08de328ae243c0fa934b1dbe64aca3a8241224a4d2c0fa81e912126344cc19651120e65b426297fd28e20d9c972913f335d51d6a3a96232b3e241a9a5d34b1c12241a9a5c9010bde07d475d934b2bd6243c99f93d11c9239144869575335d4cfe0fa81e912123b7c99f8902b1a33a2ca94806b2695498693098d0b25707e490e59838f521da41145643a27e46dabcdd79b315955065aa8903322a2c74aa04ee796aa240cc8a8b1d1dcd49869309643330541468288910ad335a644885941b2822442767cecf12214f669ec8910af0b5e144884edf918a24428bdd17b122158aeb158910aa97552c4884dc5ac8637127d0d6431f41485690a89109f973f2c4884f1f9e3e2442b07d60f122168a6d148910a71b4e3448850fba1f62442bded6432f794aa69548910aadb55b44885593ab262442bb1d76312213c067808910ab3f567c4885997b32e2442a38d4711221650eca18910b26364c44884dd79bae24427d8c6e9122163ee3748910ad2b5a544885767aece2442b92c6e912215ee6bdc8910ac0f581c48855d3aba6244289ad135122141b68368910a00b40144885013a02624427e7cfcf12213f6e7ed89109fc33f844884e4b916e2442751c70112213f563e08910b2e3225448850ef91262442beac6e9122158e63818910a2c32264488515b912e24429b7c8bd122161963db8910aacb1efc4885087913a2442b90c8d9122158d646f8910a7a31f0c48853798a822442853c7a7214e5722828d1332b253a2ead88085120d590eb21890ea78324049e08904a0d72424314906b1d161e148285699918a5a649bc594180d637fc3d49940ac87590c88e98551205590eb2193d1223a18bcb1a889b0dd25c84843890d0f6e3f4c483956530ca5afc9b7879122b64584b1c81f72faa43bccb889031faa3a8c725972511b2) (ReplayFast.packedGroup 6 0x2a649578dd50c46684a9d6d915163a4eb496e98b92f36241cbfc96b52a964fbc54c92b0a0a75a0c63698b3229230ccbcd8b97183e645458e93ad25ba3c6c79f927b2f824e44abb94512e863ff2813cc1f2faa5a0c484981f2a7231b4bcd8b97120e4524c8a8b1d1866213c9d196352e42409c82992dd1e364c1479f93d724f65faccfe8df31bee4854ab382af22a64b8c677969528ae4bb477f87470e9663bc64196b527563f5ab4ad79b120e53ccb418909307a1fbc249981f204e4e8cb9096352d2a2424bcd8907322a0e8477f87470e966304c725695af36241ca799683121260f47bb9695322a213c97791992ca60d9cb6793df29ce1b0c8998dd6b3fb5a0cbea99fd2f36241c484981f204e53cc79d96832faa5e6c4838909294a4e8a79dd47f074260f49e8919928ae5b3aa52d79b120e5c84b1a884f29e660f47b291390ffe0d84a5259fd9212607cbe18f7aa5bb645458e979b25ba67f454c8f3b20da2c2a829c909165e2cc49d690530a3251fc1d397771ef641acbeb5305ad062424c0f9305074251fcbcd89072d0624246f08de72d0624241d0979b120e607cbea9027315a01ac5cb9915163a3e7c7108fc5055e52427e2cfc515323ecc1b59183224a17b48178e3f017262d4ce28b0a9f67213c3918fb29bcf4b8c4854de1921237846f3979b120e5a54a7995e8a60b5a0c4849695303e5e6c5cb8907322a4c14ce493d1202661ec71f5305ad062424b4a979b260a241ace2c78b3389460ebcd890729e617548c1502790061ff481357d5ad062424bcd8907121a5f549d192430b4e16e42cd922330ca242c1578fcaa4475e6c483890d2d062424a79983ca4875e6c483890d2d062424a79983d2f36241c486968312125f549d197212c6a5a54c8a884f27a2490c48693d12f36241cb4189092faa4e8cb909635322a213cc0f94f328ae0e84a3f86470e8e1d2c911890d2f36241cc8a84932ca641cc8025223a512488c89c836133ae4d62921d24306d217ccaf597f732221feca3b9755287a10c421b9228a4872434c32890b27a25e6c483968312125f549d197212c6a62b4921806b2d2a64544278cff303e54e432397c3286253fc9479915121a213cbcd89070bda1274c6e90691e1a3974944528fa51e6504ae496531fee1b14828528faf362e5cc8a8b1d15325a4cb5a980b2d0624248a98f1b30ca33bc63691491866307c79f927b3166555caac928f1b8a4a14b6f957719064e42c77d79b120e64542f698eeafab5a0cbea8908b3af16a47af54a5af36241cc8a84fb0b4e13fa809ca992f36241cc8a8b1d316a2c2c80993049d33243c1578d991d315a0ec56823d2f36241cc2a94f32d065294ceb92a9341e24040358def0c761b04cc18ff69bdf6154a5292a92f36241ca1c8def2f36241c2ea94f3292a421cbcd9997120d5256759949507463abc7698910b32f665ca6f8eae9bdf645458e93c9294a5e6c4838ded16163ceccfe86c706a20d846f88def33ae6154b4197212c6a50e48b98cad29e62e5cc569a2125525994d0793df276e5dcc68096b51d222a6489f980b316a320c71f8e691fca656c20d90ceb2b745247f2914f0f1631ba867d0cf32b539a6734944cb3af6154a529087322a5e6c4839439121e62b48b9823d195a53cc5cb9149163a30cc3308d9933ae01ac9ff8c83347e07a4d10966522f6683c127825525d634044828b6d1bf25ad454c91c92bde602c93982b505520abc60f907b19da5acc94095591d72243c8b998ad1b3208f4ceb93ff03d24bacbcd890730aa5294c8a9439344247241578ced195a45246418b1d2cca37e45cb866122f65ad4c059273186657bc60f96b3250255640359a3f049e095415a8905055241eca799a0f15322db46809739287e37b458598b52cee325c8ba81fb12360624cc34eb9a9623ae4a2b8b5529be5deca4a935d161659fcc5a93d71eaa5c04abb926f2fda454cb3b9426a87f50fc9478dc5250a5b7cabb99df27ae59fc5aa935cacef5e6c5cb9915163a615448394a5315a45ccceb96651bf219848bd96b5301659dc6cc823d27fe07a4a1c9a212bde243c97591c91a02320c656914927920d4471f914f305631bacebc6612f36241cc2a94f3341e2402a52c90f121662b4c2a979b120e45cca52806b33ae03a407194b0b3af242c48782af239165debe098b332ed5a0ebcd9855121e241ca1c94f32d060f8cceb890b32aa0abca9791c8b3bf3d54b805955b0aa243cc8a979b120e50e4a79968307c645cccaa99d712160abccef8f01210a33bc6418a992d26616cad88cad172e452458e8c330bda5ad4748980b24f64f1475c920b183e5acc94095591ffa55dc7678477259e62c49c84ecfa2e632b4c2a890f322a5e6c483943929e65a0c1f1995533ae242c15799df19de45246418c33172e2a64b49985b0bda3a4493d8b1d2d6a602cad893c51d72482c60f96b3250255647fe95770baa2d54767973b12213b3e7678c6f27ae5064b80520ba4163d429e2d14918665e6c5cb991530aa655454c969330b6241c2f68e9124f62c74b5a980b0bce17d4487943929e65a0c1f198ad22e6675c48582af33be102c2ea8f01278a42146778c83195a3abc7e794571d761904a3e8e6d2fd25e6c483899d0bea50e4a79968307c6675c48582af315a104c20795b1047a1ea43cb998f214e07b47f9869d25d6))) (q (ReplayFast.packedGroup 6 0x53cca7b97dd04a668fcab4983d19de4e8c7ea93d12c1e5afcb4497fd26ce4c6ca4d8c6d0486022460f98cb28f6527c5b6805d26ba66bc80b82cb2d964faac14cfdd121957868b995291202242411e96beb47f45ccd1f53ebaa520b1467f93eb2bc2307c0eb81b530514fae9f5955722a65b228dbd52922e60abc8db914503b24aec74c5725af36240a9f5d17319593b7e76f979b12053b7ea9489051dbe241c8b993eb2e4a4874c7d8909047a5aec6ec98d12c723a8caa34dd9aa52241c4828dd922e64facb92921d31f62424b5d89011f463c84d145725920a4fac4838dd9121e3e8c76f97252a52376448289071f463b7cb1185ed22e64fac11e96f531a25afc9e05725ae4a2422c68d8d133054fae95789029bb337649f59529120a243c48391731bb2242c15785ed1f464c6424e933332a2634411480891e3e240487d96431c494cce999890aa7d73f744864dd9a55e240ad14c90534523762b92d72527d6243416299ae9b3b54a46ce8da3296140ee48385db09763f827e9cfd3207624427bbcfd31eed3cfe7e98f3ea7a33f4c9e857859fa65e1276fcfd31dbd588e7e99622b47f3f4cd1f4f1f9fa63c7ad10cfd33441583e7e9960eb4533f4cd1459699fa665a2c1ecfd3307943ee7e990faa5533f4c9544dd99fa63762c92cfd332495d8e7e99762a3573f4c8d553a39fa64e8ac7dcfd331f5452e7e9914aae4b3f4cb9256079fa6581aae9cfd32ba548767e9921ca7d73f4c9f54fe79fa63f9a7f0cfd31fc13a8e7e98ea29fab3f4c7ea51999fa64662c0fcfd3303d58e67e996389f473f4c7d155699fa655a2c32cfd330c9421e7e99086ae433f4cb9056359fa658d29bccfd326f153cea798fd39fa64abc4814fd39fa6242c7cc911d2a2e45140ef99aeb393213c48087a70be60da4ce495eb2c4a631a7e9cfd325be240a7cccf9912053f4e88e8fd31d3e240a7e9cfd333964abc4814fd383d644747e989071202240cc8a92af30e60da42f98e8b228a4a543d481df120a4624c8997bd0772242c9c19001109e515cc7f5383a55e4e0c4865017a802405a8a9d15330d94c6612993191201555e8a995569e7f5e6c5cb8f3f2336307a957c90f255e1984c569855204d4abec2a98ad255e62b4480979b120e5a0c48483691bd63794a158fbea55f5e6cb4189091202241ca7992af3425409eb4189092f36241ca798901255e684ac56d8552d062424ab49915163a5a0cc5690272faa5e6c8b9917b317201ac6ff87a9056e2e5c8e499512a725e6c48394f32d062424c8a884f2746564cc1e916b2c6a5c84a5287470e961fbc8cc96952ca663041d089b10cf219f476491eaaa7354e4c058b55324154e681382b72a724524619979b120e3ee493d91c932a25a0cc56917322f631b4641890922a65f04c0f97c300d637fc3d49745172e6454a288b6d1bc65934b2195ef2eee3adc2ea98cb1c064194677962b2ab22c2c7fe98b52aee4e44a0c8b552a3d514681382b72a724524619979b120e3ee493d91c932a25a0c63698ad22e6320c48491532f82607cbe1806b1bfe1ea4ba28b97322a51448ab8de32c9a590c80897771d6e1754c658e0320ca33bcb15955916163ff4c5a95772fc63be2a28d6831212454c3d48c8318da5144abb939128325a0c484981f2f865e6c5cb89071baa17543c586750d221a4c78295af31e638fcc198b0b31695146b418c6d19064524619979b120e3ee493d890922a65f04a2897431ff945ee484917b0c463752813d027183e5a0c484981f2a7231b4bcd8b97120e4524c8a8b1d1866454c9d693b72f3650e448353b7a76e37a49448eff22f60d8478d8f3f24f64bb489f99aea5db4bb4b419742a5db242c67782af25da596cb5a980b190665da9dbd3ad2d062424bcd8907303e5f0c9db866128ae4bbcc5998b51616174c23d8eb306a6142c26586711ba962cec8a8b1d276e19848bd98b92f362e5cc59980b16aa6482c59d14918665e6c5cb8c1f322a2c749db866122f63c6c79f927b275a5a0c484890722a6409ca79953918da62ccaab936f2cbe65ac67795591ffa55dc64193909d6724247598f650c5250729b7d68318da4524bcd8b97183e645458e866122f63c6c79f890922a6607cbe18d011dbe4dbc72590eb1c7e320c8a750eb921243ac3c48f04a76f4eb4b418909204e607ca9c93b712fa3dec6fc8721075251fa7bdd915276e25f489f93ad2d062424c0f97c31ef6454cbcd8907204e307ca79953918da2e5c8a48b1d1866597c8cf996b2e42242c67782af1dd23e6cb41979b322a409c60f8c6d172e452458e8c330f4e2a64b4992451fee62ccc058b5532413fdebcd8b97322a2c7454c96931e363cfc93d890729e62424b2f996b19de454ca9c8c6d2aae55647fe957719064e427cdcf9b1fee4f2432092dd1d5e3c6cc5c8e451e7e49ecbfc8df1322a25f442488551212607cbe1979b120e62b4c5a8b0b06a6142cccf91e90bce106c20a9a2aaff35fe4c0598b32aae55647fe957719064e426fcd14918665e6c5cb8c1f322a2c7476f8df91e7e49ecb418909303e5f0c8a98d0118da241c7cd93c925ba320cb5a97c1301662cc8a793911c7e55dcc5a9451161637b47fe53b7a75a5a0c484981f2f863dec9db83611df94eb6b4189092f362e5c9d6980b22a6409ca9c8c8320a562d6bcd890729e62424c8a8b1d316a) (q (ReplayFast.packedGroup 4 0x54a44818909307a242cc7d9742aa5354a48b9890f1b3266bc975823d2d7e5e6cc32903d120e60f4485890d1eee6454954884f30266722cd7d79b30ca66bc481952922e624340f496bb1d76241c81285f3307a242c80095eb29e65c84b1a91450f5265a4d108fd32ffd53ce483983d29e6242abffd7ff216d53cea799087235566be48782c5335d6196487983d1216619448682c5335d5e6ebcd8902b07b240cbcd8907204a243cc1e890d2cc66492c1ed83d2e4a241ac1ec903307a2424a0091732a52367474c5401aa5260f4484890f00e650047a791b6b07b53ccc8a890f055e40942f9983d1faa4f448a59025098a5f428a5d14b2a2a4becbe8583da9e660f297dd2fb2f096456c8a89029fa73ddc1da8fd3216e574c7f357ffaffe3e52bc2d7850be63ddcab483631ebe44e482c87f30ff66102812c90f2a5245cc480825300d6409476f83e707c62424bb193791fba46644865763aa52242420583e707c65d8cc0f8902a3334664c1e89029dbf3b7caa891251202065481d9a3f22e654a4484890b055e581cb5f808b011a0444ca88fe10baa240ad1fd5291202094c0359a3f12055546a94890104a601acaa8890b347e240aaa8d1732a523b7c4819915120201acaa88b552a823cfcbcd8b971dce2a64b49992130165784c14890f0baa) (ReplayFast.packedGroup 0 0x903255e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000080a000000080002000000004000004084004000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000080a000000080002000000004000004084004000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000080a000000080002000000004000004084004000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 74, 86, 91, 98, 122, 157, 175, 205, 207, 215, 234] 0x4000080a000000080002000000004000004084004000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
