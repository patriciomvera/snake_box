import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21642a819) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3344684d)) (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546685d)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2e45a835) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e3346584b)) (.fork (leaf 0xc21742681d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1722d41c835)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11b806)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1101c7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec39863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x19e32c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c6785f)) (.fork (leaf 0x18624c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1da3ac728e3)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x10f1cb)) (.fork (leaf 0x10815f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x72064)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc05792f0)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x1b617c2d853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de344678cb)) (.fork (leaf 0xd219c23827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be35c678c7)) (.fork (leaf 0x16e29c4b837) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2744d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc48831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x87)) (.fork (leaf 0x1c22844e891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea15429845) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232462889)) (.fork (leaf 0xfa1742d855) (leaf 0x123816))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb355f2bc)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x10218428821) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13625c49883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c434851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c31847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1722dc598a7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63d479873)) (.fork (leaf 0x1722844c889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba15426845)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x20238460881)) (.fork (leaf 0x14227c48821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb956b236)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232463889)) (.fork (leaf 0xc21742d855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x111195) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc5388f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x116a2b)) (.fork (leaf 0x19224444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb155b2b4)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021842f851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa25449815) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61d439853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1bc33847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac2682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5702e)) (.fork (leaf 0x14e29451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11d80a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x19623c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5563234)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619c31823) (leaf 0x12789e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744a88d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746a89d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11f88e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642a819) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d638c5586b)) (.fork (leaf 0x13625449883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a163) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6334658c3)) (.fork (leaf 0xba1542681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f470881)) (.fork (leaf 0x1822844f891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19a2344580d) (leaf 0x125643274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8569236)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19231c62889)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde19c17827)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be2844f89b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc758e3)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba344668cb)) (.fork (leaf 0x10aa13) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d88b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1101e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b616c2984b) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c63897)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x20220438861) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3ac668cb)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4f01e)) (.fork (leaf 0x1822844e821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d234464889)) (.fork (leaf 0xfa1742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5388f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14227c4e899) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x15623445883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb4561234)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2744d81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d632c5586b)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1a433827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394668c5)) (.fork (leaf 0x16e2cc53897) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c457831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x85)) (.fork (leaf 0x1c22844f821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xba56d236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0xc21742d81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb255d2b8)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1021842e851) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63b47586b)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae33c63847)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61dc39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1422741081d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d636c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x6704e)) (.fork (leaf 0x16629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbf57723a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x114a27)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6565234)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52835) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1322240c809)) (.fork (leaf 0x1111a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc6d8623e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21e42c855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d638c6586b)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d875) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2d452835) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023f478881)) (.fork (leaf 0x14227c4c821) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb7d68236)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151c7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39853) (leaf 0x131832))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a2334658c5)) (.fork (leaf 0x10915f) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023c440871)) (.fork (leaf 0x1762d459833) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x73066)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e324638c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c668cb)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e22c457831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x4e01c)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0x123896))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2fc578a7) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11a804)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3446688d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11620c05803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b61742d84b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16625c49883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c428831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c31827) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2dc59837) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d63346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22844c889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde19c27847)) (.fork (leaf 0x1822c457891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5)) (.fork (leaf 0x1822844f821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d232463889)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc758cf)) (.fork (leaf 0x114195) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846e8a1)) (.fork (leaf 0x15226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842f821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc59893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63b4758cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1be36c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1b235c6a8d3)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d636c658c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x134838))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6604c)) (.fork (leaf 0x16629451883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11d88a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1121ef)) (.fork (leaf 0x1ae27c4b817) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15626c45883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5d64234)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346284d)) (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x107145) (leaf 0x12222408809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc658523e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa334648c5)) (.fork (leaf 0xf617c2e85b) (leaf 0x120810))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x16625449883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b22644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x20230440841)) (.fork (leaf 0x1e22c4578a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844f891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8d6a236)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10f195) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5588f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb0d5a2b2)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a23346584d)) (.fork (leaf 0x10c15f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e80c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc5588b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xce18c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1161f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x20220430841) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac678cb)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d633c6588b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5602c)) (.fork (leaf 0x1c22844e821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbdd742e6)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d236464889)) (.fork (leaf 0xba16c2681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0x19623445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4d62234)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3446684d)) (.fork (leaf 0xd619c31843) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d459835) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11f80e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xf617c2d853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1a433827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xc217c2d84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2744d893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c457891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1101d1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11218d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0xba16c2a84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2c45788f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc758db)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1922a444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021842c821) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61dc39853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de33c6584f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc6d8d3)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x1da1b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x6a054)) (.fork (leaf 0x1c629c51883) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba15422815) (leaf 0xbfd782ee)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e3346588b)) (.fork (leaf 0xc21742a81d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023c4778e9)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844f899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x13a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb6d66234)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1c61cc33863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758723e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112640c88a2887f25fc4c48adf0776107212ecd5b04ba3572218cadd114a2e4c45143fd87fa2b7a214cadd07122d2c1c2438987122b7220cc2d10abd105e22a8adc88270c8c18e8274812302443118ade864f0cbc193440f853607ac146440d95a6023414d80c6881722d4458827e881311d4203c5510a550fee49383fa880710dc20e8401878a0f1c13a43fd846a24041fdc92b04fd0fe656c89e90e790c9e193827487ef154404d824081fb03ec07e827c87eb2d043c343f391a6235c13c424b84962c9c12343f191522b7211acadf11fa08d448043b9877a0ee413a43ed95a6111404180c287d3154457143e595a6111404880c287c70f0c1e0827487bf0e3c1ca827c87bb3e047c842fb85f636f21edc2fb1b750f6617d8db887af0bec6db43d585f636d216bc2d719ad0f4e16b8cd487a30b5c66943cd85ae33421e5c2d7199d0b7616e8cc8876b0b7466343a585ba33121c6c2dd19850de616e8cc085c30b84656436f85c232aa1a5c2e119510d1e1708ca686830b84652433b8016327217cc2f918950cce17c8c4886370be4623431985f23112171c2e318550ba61748c1a862f0ba460c42ef85de303216fc2ef18150b665fe82d905be2fba18ac2d917d50c4e568881e86232b34312430f959a172a04fcacf013d01665678058861b2044570430b885e1072184cad90e862dc43a043078d8a1b1c578404f809e012c02686a70fda2b6217ec2850c2e237c30742fb9b6200046d942f3929a10f421041b983722b62173c08300f10b966118c25012718840498ade85c3328414e8ca285bb32f465f814b82962b8a0b9ccd919b605cc56b42d799960a9c66642d5991a322c6308b1d18c5002e627800b05ee0be464382d51876312c62d800b05f20b8c64382d5191231bc6388c6118c6315c62482fb18710b5663c8c7718622c6c619400b85fa0c1c17c8c4d05ee30fc1798c2f05d2308417382d705ba0b8417282d500163e3c7c68bb08017002c5df42d585aa2f32172c2e517ad0b861708be485bb0b745fa42d785ae3012173c2e718250c1e6278c5e85fb0be417b82e318e631d46308c63189e316c6258c3d05f730ac6118b1518490b6616c8bd905062f6a16cc2d917b90be662082a518850bde17182f318590b8e17b82f905c60b7c16c8bff18022fe45f68bef17d22f740a78bda85f30bbc60742f785d23072179c2f305de0b9c60842f385d2307a177cc0700063022174cc15050a305a173c2d705c6300a16bc2dd05ae2fca16ec2e105ba2f8a170c2e505c22f52172c2e505ce3e347c58bae85cf002c5de42e585aa2f2a171c2d705be2fc216bc2dd05ae2f8216ec2e105ba2f4a170c2e105c63e2c7c48bac85c7002c5dd42e185aa2f2216fc2d705b22f7a16bc2dd05ae2f4216ec2dd05be3e247c38baa85bf002c5dc42dd85aa2f1a16cc2d7179e0b6416e8f851f062e9a16ec00b17690b6616a8bc285af0b5c16c8f871f0a2ea216cc00b176d0b5e5e282d5959e2f02005cacb176500260048b6900150b4e0048b6700150b460048b6500150b360048b6300150ac60048b5d0015001e0048b47001500160028b01000d0a9e0028aff000d0a960028afd000d000e0028afb000d00060008af900050a760008af700050a160008af500050a0e0008af3000509fe5688acd15d909f65678acb15d509e65668ad115d109d65658acf15cd09c654d800a84c72914005425f9486002a12dca41001509664d5800a848720dc003423b906a001a11cc833000d08de4188006846b20bc003422d9056001a115c829000d087e4138006842f1fec00142118ff2000a107c7f50015081e3868006840b1c2400341fb8e0e001a0f8c705000d07463808006838b1bfc00341c38dbe000a0e0c6dd000506f636c8002833f192c003419d8c92001a0cdc647000d06663228006832f190c00341958c82001a0c8c63f000d063631e80068317182400141898c0e000a0c3c5ff000d06062fe800682f317ec003415f8bf2001a0aec5f7000d056e2fa800682b317cc00341578be2001a0aac5ef000d054e2f6800682a316cc001414f8b62000a0a6c0070b5e00120a1c0070b5a001209fc0070b56001209ec0070b52001209cc0070b4e001209bc0070b4a001209ac0030b460002093c0030b420002092c0030b3e0002091c0030b3a0002090c0030b36000208fc0030b320002088c0090b2e002a087c591001104362c780088217163400441098b16002207cc557001103de285800881eb141c00440f38a0a0022077c503001103a6238800881c711b400440e188d6002206ec469001103061888004816f0c3c00240b585c60002059c2e1000102c616e8000815f0b5c00440ad85a60022055c2d1001102a60ae8004814f056400240a582ae0012050c1550009022e0a9800481130544002407f829e001203bc123000101d608f800080e302dc002406f81660012036c0b1000901ae057800480d302b4002406781520012032c0a50009018e03b800080c301d4000405d80e2001202dc06f000900fe0368004806b01a4002402780ce0012012c0630009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x129457142cd859a14320ddc1bb15b106ae0d58ad68d5b069456b4073800601ca0d0c1a115ad06a60d48ad68d57052c56886fa8d530a7437242db800e0b6a1c1c38315b90d761ae8ada86b70d6c56d435786ae2b6a353c9d115c11a7e4e98ae08d3b220c56d469b93aa2b8234ac88515b51a4e1698abc8d1f222456d438b87162b721c0c38115b900260048ac08d1b272c57040f181e22b52296c52d15c91a2e3568ad48d130a1430746838d622b5233ec6a715a919de3578ad48b271aa456a434b8d562b5218dc0090b2500ee01d8ad685df0d2c18d8c95192e323464582d50cee0c6c64a82d51916323464b86bd18f231f46338c4f05dd19de569810318ee31f46338c4f05dd0c6e18d86770cfa0c6c62782ef18d2314418c85b705ca0c5c16f85f1062a2f9c5838be88cfb0c6c6318c67189e0bba33bcc6118ce313c177467583be19ce15f82928a1339dc2848e788347068c56b4659887a25a420f45bd850620fc2f185bc8c97285c5ca8a0e8be317c45fd45bb8b763d52324c5bb1ea50c6e18d8c8285cb0b9461345b78b6e30d202ecadb006e01741ab460186520cb418f8601141d191e56f880d130223f2322c73b15b1190e4438ada810b07a404246419e5e3cc427d8ae28c7f13d42728aee8c7b2b7c21b843d15b6203448243bd9c4a0e5c7134085850a0ef4042463b9ab61e746ae46279cee24b473c40b795b60d5405b83568c4b2b643f385d90e85188e3a881db04fe001413e46219b2e0b0c6ca460d9ad235ac6ad8d5d1a9e2d0c6a3460b9c4a22dc713435986b22b6a277c4ef15c5182620085368bd3014c2f48ad48c0f15dc149460585861f843f18ad915aa13e402881b88c0710845a7841a808b2b7418f8455008918065198adc8bff24a44928af08bfb2364203c40715c917ee56980cb160a031a2fcc24f049117de14f828884070a7c14482018406080413a445788aa115c56a85f58c721a9a25ec4bd15c917ce0b882888a2f04cc28b44a395b6056c0c0888287ff0ffc4968ade870f0e1c56e43a78e421c8c13c437389462b8a19dc2830b790bde38e871504f104ce0998ad685c70dfc1b9841a85c32b6c41e8a2311190b7651189b50b110b5e71283a71c4d002e2f985f505ae0b741748cbb05c2002c62782e318ae0cec16a8c6a80170cec16a82f718de32140058c9e8beb05cc67245f399d233da1b7c17319c50ba61b785f30636321417482f718e117ce64d831b190231dc63c8c99191a2c7c645431b85d231b462782ef85b2314a174c2d905c6316216cc31b0be617d417482ef0be20b622fac2e5185117ce2db8c368be317cc2f88ad517ee17a45fc45f395ba17cc2f88ad517f2179c5fb45f395b22fe402b8bf68be32fdc0298bf88bdf368c0038da48bdb37740028dde8bd737ac2f58deb065a37b22f5cadb0bd637ac19c8dec8bd72b744208dec8b97172c56a8eb108b63aca2e5ceb1134a3aca2e2c5c515c23c9c5148f248b8b2b6c56b8f2509be3c9a2ddcf510a863d3a199cf7105a63dca17ccf7900123dea17bc2e318ba0be42db82f718750b8e19985bb05ca0b8a2ddc5b718710b9661182e515a6023c61245b98b7237446e7830515c516e656e8dcf103a374213bcd5b04ee35722dbcc31013a30ca2dacc8b191a1b4c367827e8b67387c7198e351c4a389c70c8b551c1d021604280788b632b6c42489710b8622122d7c27f054a09f22d6c97d12ee2bc22d5c23b04fd16a650b8b971421169e2be859a8b4b26a441145a3829602743c882408b432b542b6859f8c9e194413c459d907a288c50a459b90a6216420e459995b21cf42c78597830e09fa0cfcae113a22e3c4e9419795aa065c0cf86a88b2b23ec56f459183ba2bba2c7cad90a26074439e458d876e0eb413e458b95b21fb437c85128a470504291458994222e0450c45318a622b922c3cad50cd2160e3f386a6808b2b741ef827d008a10a22c0c9b1136609e22bec83d086e2b6a2b7cad9038a07ec39d45438a862b922b6cad50d5606442b4c6b704fd159e22a841e8acb07840f182748abf2bbc15d824f048d157634e8ad28ab7094409882288ab3078c03c412d84a20784096822880ab214442b827880a701540298ad88aaf134c26b8aee8a9f269456a45479192232c13f454595be24045c7890283232b5435581910d4d14a61448293168a1f2a293c8fd15bd14964e68ae08a47094412440898482091c044852184a609f228fc08d018514764a1894704fd146e56f827f0c220fec481451994462114508451784462c4411345138e722b6202ac0550bd62b72133cd5b04ce3572288c6150d2d142e3a08b6d0e7d142649d893504fd0e161c28adc8a0f344c69445059ab6095c6ae402b80562b5a281cb6f0d6114064828ade89ff24845bc891e89e706340cc86ac89e33ce41668f3a89c72cec1444469857a11a226ac41f16ae106a04ec09d0c762b52268ce491cbd0ac675f82b11d8113267ad84c8899b2d64299447188e23d92264c4711ec512fe3f387f108d112f629a8b390a5512be25786ac89772b6c11b823b110512be5b686ae895b203c570449d8c9e183a24bc817123d11de2a0853088e72b6c4428b93110511c67af82d11ec111be2378ad488db2b542f2846c88df1a9c5bd86a888db2b543f386530d4d11ae40c827888d307e4143443f92e210fa230c1eb0511) (ReplayFast.packedGroup 6 0x81434d47fd850e2cac14645c18b820cea3fdc68316ee0d2a3fccadb144620340afc69502be1b523fbc5c70d6e15723fac3fb04fe201c36d47f395aa1ad4317868a8fe32b940f587ef8a8214b23f5cadf101a2a0429347e98c6a1a223f2c71f0bee2b5a078cad5057e03c23efcadf1502191a17ac30d05ea2b7a3edcadb09b200e41aa4247848a2c8c12347d984f21e8419d47d783fe07f419e47b98dda278434647b783f21d9a3dac11d02362bba3d9cae50a86079429847ab8c5a1ad435947a38b860cea3d0c7170e2609e23cfc16d04e91e763ff88130dbd1e5e15e82928f271614363821f0b31159613a85650f2511fe572847f15c51e56161809d0cf90516097814502511e4e097816102511e4638c8a33141d1e1656f880d0eb51a7e570869b0d3e2024376827e846f1a7c11b85248efb0a6c0ef82928ef7024c569451f95a60aa428f4779805a0594286477795b2073427382cd091606fa3bacae50a8207cc298477383fe07f413a477195a60aa404080c28edf11f423d82748edb068459481a2839706ac0e3c1c7039609f23b3c2bd053e058c149476595ae0aa409781a28ec71984344444b8896260456f433d867a0cfc13a476190321b7a3adcadf12d2149a382cad301962c4c06247039ca639b2380ce531ccd1bfe7158e408dfb37fc70a45ef9bfe386a2f5c5ef0bd51bee6b08d748c5335846bd462388be352a310cd371a9517c669b8d5087970f2c694417382e634122dccced1a090f560b98cfe871b33b467f43178b720c5c1c683d51b8d16e62dc8e00862f171418b87031b1917162d787011aed16be2af86ff1ac5157e22f86fb1a99117e22f85f11a71117e1e585c51a55104e59c853f0a76157a1e5c379079634521bcc17306f23402173c28500260f8c1734173868205cc6774029801e0034141804b082600a21dbc45d08bd0eb61db88bd118a0eb42d745d18e92075431145cb947a17422dbca950df9119654a862888c72aec41042cf9576233a051c2cf0145017e167805e87bb119423142d985b21c12172c2d918fa0b942db8c9286830b641a083dd18fd16ee2e585ba89e313c4310474f8b9618823a6cf031e291d2e7808f148e8f3c0c78947459e023c4a3a1cedb1ddd1d0676d8eec8e7f3a741ec473d9ce63a2a39dce751d111ce67398e888e6b392473047339c96397a396ce211c6d1ca67118e368e4f388c71c472587a2382a17dcd8105f51c466c182fa8e1f35646b6470d9aae35b2385cd591add1c266988d428017002c69047078016347a382cc7d06810b6638282d918a91c166288c6885f33da417c43d39ece0be21dacf691ed90dbe7b38f6c85d30ba4684431585d2341a005c2e90016342a177c31519e10ba6382836f07a60ed417782e919711c1618a8cf48c930c5467942f99ed60be2238cf5d08e116ee7a685ba8c433d2c2dd45ed9e8e1922278cf2309e1172e79084f087b73c741ed43d99d5e0f621ebcead07ad0ac675582b10b963ae2158c2b11d8d0f466e683d0879b372c1e643a59b920e922f5cdc5071916e61ea85eb0bda370c2dc8dd28bdb17b46f045eb8bd637ba17dcd9305f50d1e6c883468633363c18c45ef9b160c5a1eac70307aa17bc6c486211b3117be2f78da68e0735cc380cd5f0dff352437dcd350be3349c2e2cd11079733f41bcc17319d50d0664882e482e716dc0b983cb06f232cc647834082e705cc66e45b798f60f766288c6485bf2fa416f433397ce0b7a17cc3dd05f20ccc7bb42f985f23dfa1eec3dd0b6e0ccc7ba45b785f23df2278c4f11e6e171479644f189e23d021edc3db1e6a171479543db89e23cfa1ecc3d90b963af21ecc2b11d950f5e1eb85cb1d750f5e1588ec887a30f441eb85b91bb50f5e2f68de887a317ac6fb43cd879a0f442dc8dd887a317b46f343cd8bd637d21d2c3a5079a16e46eb43cd8bda37921d2c5eb1be50e361c683a50b7237521d2c5ed1bc50e362f58df085f70bec1c686211b410e362f78dae868f0f6c1a386211b3d0d1e2f78dac86330f6418c86211b390c662f78daa862f0f5c18b86211b350c5e2f78da8862b0c541e882ef196e0e9218ac17319c10b9617283cd071a0d1c65a42e582e6337a16fc3190b6e0b9418b82df062a17c231ecea308723a8222ec9a515aa11744d08adc882f211c426883d082e106a30cc55115c51566142809b0ab1183e219863c8a9f0a1430c860e80f30a14040807888b71bec22d854e8df7252421046f18b52285c27d8adc8ddf0a1404d80788a232b4c32b8510893b0a1424e440988122b92299c74903aa323464586c30d7a188c0898ad2834f0a24597828c834b2b5c0d28b21034d14be572853316b614ba279c4f315a902e615280b88dcf1cf456c46e58e862b62371c53315c914ae2958ae48a6b14d4572449f893e2b8a370c74115b10fae1f58ade8dbf00043fe46dd939e2b822c2c8a315b90b4e1698584818f031c56946978d2e2b4a34cc69915a51936152864c8db7240c56f46d991fe2b7a04fc09d013d0bae00082ea8daf240456f46d5911a2b6a369c88b15b51b464528adc8d8f229c56e4129853a04a21f7c3ef15bd1ac615387108d5f0a1403c40cb81962b4a061c0c315a503160628ad281930324569435586aa2b6a286c283005106fe0df8ad886a70d4c56d44a189422b8a254c4a915c5129e2538ae2894b))) (q (ReplayFast.packedGroup 6 0x22de45b8ade932f099c12e8aee8a43094429049938776150429b498f95ca15440f2852e8c0b23944748278865f051c302431d87820bc418e8864830b0614006832f005e2632257c4af15a926362868274835b04bc0d647a59ab61e946ae498b95ae0a7c3564305860a2b8a496cadb06b22d241ab4419925a10624c4c44115dd261e05b805d04f926167428f0f1d323bf41eb897b927e3ba24bcc8c915c625de0a388908cdb186c13f44a795c613b425344b389662b8a335c66d0cd609e2256c1330d190bd617a84ad15b525d61ef83588ef71f4430f8696811f023c3bd496f95ae13644b749739192000c13e496f8072068a4b5c249163209124b3c12f055208820dcc2cb0371259649c8ae292c7383c56e8e2f1c62182c6fd86fc92af1c6456c495195b600e426d83548fd31b540af823904fd198e33187e89293030c03480c483ab343468781d503b609f22b4c6b50ad102860d180a10d59029611080a50449251e2f2834a8bd303fc0808aee80af015c2f48adc916300c40b781a2903b0f8c3ba4305903a0c1456e489d85aa0d044638c7690530ee441843eb8a820faa39fc2a704fd190656f88b10db10cce1998eff0e9a240c41443cb8c8233e4569889d18c633a41e542ef8c8233ec56c8ad719d2073c1778d031a2d192619988288b770ccc2dd463d8c7a1cfa158c63d056117ae3208648862f20d42f542df8c8220d416f83171c350e9641a83a48b5f190416f85af1af50f3641a83cc8e4b20d439249458c820bba0b9c2df0c8205ca174c64105d1188e32082df0c45157e32082df0abd0f5616f864107a9171632082df0b89250e16f86410b5e35d2415c64105be0f2a1bcc64105be0de21a0c64105be0d0216ac64105be0b5222fc64105be117c6a8470980161c223a7c3330e9d13c619984f087b70ccc1ed474390561d0a3a0c82b0e810f5e31e83d687b318f474f83d8928320ac76b493f90563b6249ec6570cb609e249cc147025124de3e88918926b05dc0bd827492672b4c21b803492630524124492f8ca21c743d141838306061413a49258a0a35a2490ca1d14422bc248dcad5027a17642b647a58f4e1e9413f49198fce1c643e540c981922c0c06349178db22e2c36b4915818209f21d6ce25075a389a489cad3086e00bc06148b792da22da488c325065609d2487c16b0bed242e64686bd1915242656c87e70dc9241615e828e92073c447788ef89203202c13f48ff9e0a232478348fd857e0a321c9c39107262bba1f3c99512c10c361ef83010715024e18683e70126149a47dc08d011e149a479cad3018a2c4406448f1810e094c114451f95a600e4222851e91d7384456e8e331c6a229e1de8e191bf2380a41cc839107e09e243dc29b0aee069a383c4b515c5013e027850c862b288c50c400b8c821c1c18a8cf910ee23ac0054315862a002a43bc1cf19cd20ae766847f1d9d1906657813319610cce3208add15c63cc441588a685bf2b5c43b82df113a2b4c2e4833290ef2b6c199803d05bd20d641a887b15b518f67518ea111de18f443b8ada91df111c56948ed9ede0be2475c2ef05d11fd63fa8ade91cf198c319868891c705bc40448e182e2237627584ce91ab00b406148cf82de1fda465c21f0472247a015c04100561432464c9e113be09fa333c27905ee199a3dcc7b915c1199e33385df0675231e64681031915230e21984269183198c3338278904f2aac413480980961fde016850c848722d4465842882a3055c0bc8592829f05440a7867c845b08b4121469f95c22b6c13f869f10121ade11d86d48d332b4c35b85c70fee2dcc34c48bf8d721aec57847f78fee2b4a45ccadf061a22de30f852691632dd428045db95aa09fc2ed856c915b2b7456c8a330bca0bdc3c9462d95aa1ad4316868a915713b426748a98c661272453ca3315b122965148ae091472b7451985e50b09219618182ea888f21944c4844715b521964c28ade8d8300c428646bf95aa18e4237439d8d821afc57842e5831a219216ccadb081609fc40486d4833b0e7413e407b812e01ea0cac195033a164a0c6c199031a164a16ac2d905aa0b9208ac11505b52276199803b05bd226e7018e1891273c144f08f06806b031c01a80c2839f34340e78d0e90372b7445a881a91232b8c1b98b4b094d22367728ef8911734343a88d0e911334cc69d451d9cee147473c48878a02066c2934885901a288c3ff44fd89fa2b62441c337066209d20fac1f503ee09d20f3c1e703d209d21f8cadd0d8e2e441f848819a1a1d24687487f808606ea43dcdbf095a370243bcea108963a8a436c10b037116962d28a9690cb065c36b42e195b6203417048638c2e09e2048c0910c3e030a08ccc8d1916044c08c827c90b316042ce484d89ce2bba421ce6f1d0901ee03d86ae82b304f409b81590b3120de22a8ad4906b36fc17a8dc08ef301343bc4833886e10741958325040120c6219841c9037206c56e482f9dd220b677e8f0e87ff0ffc13e482b9e5e13f479848298e9e0f6c23885ed06de13241e9482794620022401c819100626c436f48258f3609fa411c14b093d0b1e1638aee904310845a8841c903f34ec6a7481b90262e4456e85dd14660fc240ac64317161a3a409cadd0bba28cc36348118c2e1a22121c243123d203e30e890690032b544cf8ad50c72179433e47ff8a4a) (q (ReplayFast.packedGroup 6 0x2bce3b7853695db2b544cd894695d702a405381aa827706444ea412b827604ac0944ae99c1e26ac7084ae795c63d5c2aa8f58877f38ec1df8e3b11b238f21dfcadf077e38f2568cd550c191b4e56d84a303022e5436941698e3e05a456c4acf95be23444b686d683db348c0f68d24924b351c6a98924959b10dc20e485582422b742f189fe884710dc211484f92f63bf23cfc84f10aa09e20bac1750f3d2b2e37d8316807b00f456b4ac9807a1a5a563c0190a41267669985051a762672562c2bf0ff92b0e15f8171053e15d41494ac1991a322c36686cb15e12afe22a841e8847115421146df84f2181436f49ff93fe0fc255ec3c9083522766278ad518ee242c1bc4341989e0d0444e4abb9a7a353c53f48af8bca267c4574ab99282387255acadf12fe187c2ca4ab3908a212c13c4ab1811e0882557cae114461a6a554c75d0ebe09e2135c3df04d60e4a1a0c34105aa242c63c417d82fa2932553c08f011a1b62550ca1717322852435c577148121a6434886b0d2d2a7e39086a8953b04cc2924a9b889e10b420f4a9982ea05b42004a9795ca11d44c74a95853207ac2f94a438856290a547c5e30cbb19743d1458d9c4a16347134a8d863235946bc473f9c4a1cfc71349a583d615dc144429183be0a4218cc2ad06310c5e1568316868f0ab41a34711855a1c4217dc2ad05f5229632a89a4906b229441a8ada9517257c20e4a89907a2b6c1dd842f0b350126024850c93ab2b744cd879291ef14f4169482f85322932399ce031c3e16cc3938e470e66396c39c8e6f0c7a3a143a28a0b105e19222d9ce1f0b6523d632987d10f9504d609a812515b21794527488993662752383cd690c1a18ec444419b833623dc47a87e8896712cc383827c93b32b6442a89d8950b205c49384fe95072b642f287e70b1d231671288c51c4d29fe2828d6494f73b7477249738e0e25ca400c8010fda2b5247cc53f05a50b5e47c88f70a4906767128e2705ae067253bc13d02861fd2539ca7315bd25ce25989728117022c2544a758c6a19f2539c66d07f9291e56f8927148d26be04c89ae88d309541278aee82ff05fc2344a7184a205044b54a6f95ba0e2c58683868a8f38942a38e2694db13ec25b8a1694d713e456e4a6984a6021c4e5483589be2b5a156cd87055a3612174c83505d2299c68142e985d2346a533cd0d1a1e33ec5998cf889f713ec5714a658cb61e8a418c3bb1061298e14c81710ce9298636186c904fd11e60f084791271297e569829b1291297640c85e104f10bfe17f82ea87c72b941f187ee839b19843328278839307340e48aee94b7185434440b992b60cb420e406580d201b403280b894b315ec0be829294af33a42dc8ad71a2e34640e78cf90719138e14f828b89c60a2a52ac6d7122e294e21c8ada947f0c7c51f4a518532079c1444a4f95b20bdc2894a4d83be1e5a525c7e30ca61a2a02bc99908ba107a029c05700a62b52524c08d0441291e4058640948b0bd41ae4a43886a2bba520c29b051128fe21784248e1f19443878ad2947b2b544cf86be8e1f0a6c144470b8e1e1c2c6ad8d5d1aa62d0c6a34a39853628ae0f58292927f07e447e42718a4a09c435348b38a86263a3a1cc77189e0b523a0c84b15ba22cc51585e107e10f661ec8742874b0f643a0431986320e9241ac2e91a391d0e49f874287a324fc77542b1856239f474b43cd879a20d41e88e0c946b0f347044941879a381a158c2b112810f5e74d83d689fb2b8c27dc4fb15ba28d427e42ad855a2b5a4f2c58113c9278e00a89e28763049c1d849378ca624da4ddc57b053605f43cb490792fe241a48dc139123520ce59f88329007211440147e58e321f923dbc5770f6d05863af86170ec505160b08144881b2b4c219840c85cf0034173492f909624ba474c04913750c7623d831c8cc723a4331473f917a1634462873e922f245c56f4815902a2b6a517c5790a8614c2188c08f062116e62f585b89453217442d8278944f20345118694932b11744ca8420944b03cc5774a1f85d609d2483c61f120d017e02f8466920f2034540890694173a641eb49ff80aa2b724f7c5e50a2527b6026850c93d7137416949e584f20bdc37c875713a9278e3b7886493c32b7416182c515b228cc17b89d98bc61e4a4eac6eb0d5124be2ef892e93a70e4c1ae48ad95b22b7445688a293a32b942bb8530893b185424e48ad903222b24e7c2bf0495273616187fc939707ac4e2c29b044916fe2df833a9387115421349c1853208924dfc5810b1118f631e8740937b37ec70149bb82ca1fda2f3c3791056141c0e78cf8880b10143138ade80af015c2f38ad880cb0194033822493733a044dbc9411d2a0ac24dac0210032148404c824680e32764783406d80da01c4112406980d201bc11249af8042006415f808892071dac3b48278880b39dc2028e78820b008400f8c8d191604640828ad312162b52476cedd1dca3bfc3a6874f08e223b426485ed12060f6a349ca7d0d250ec62c088050dbd0e867138e2507420ec44d6cadd0c162b6a4d5ce2516aa389a4d4cdfb10e237e24d3c5e50d8d26964cd89a192da2582420cad703562c240d446cf82061b3c569433982d605bc13a40c981922b4a196c339065a2b744208ada80d708840358226933b353c6b2489d95a6318c44e482f927e20ba2d9c5b311d5) (ReplayFast.packedGroup 6 0x2f7e4298bbe87a30f4477e4295852a0a4a462cdfb15b62b7470883bd05bd22f67128e27118a22f25eecefd07ae25ea5edc31f15b92eae6748ad713572b6467d81cf1755258e59189ab12c52f6670c8bb0862b11fc18a4bd7977e2b825eac2b703ce0a4a055c293015608a25e9c5051ac920262c08a18826b1be409a47438e860d044048c6097a333ec0db8cf8979f07ac1444bcd866e238a2fcc50703da14cc6864315862a2b8215cc2b90bf12f2e7428e57141639ac1ec89b906652f266be8346978f0e4c1c444b39e0a12cc78345db82ca1592281c5db0ad2140a155c561086a0aaa5e2c76f131d2d5e56d803916ad29ae5358ad88f2b29c43ca4bc3874e160450b4797853215dc3cb4bc19a2e2c721b0c36106a92efe5098ba1141d2ef62c082f7142d2eee0f38128977311a41124bb7825e24e25dac5d11a1d239e30b88e697670cb45ab4bb19c5e2c8a5d7c03913150d861b08352975b0cb441a8b56974735945d143a9875211a25d5c38d0a0d2ea60f781f304e917b656d83230bd92e9e4a08319077d2e96117822893132b6c1c9898906b9239e3ac88e6888311041ae4ba39c3235e418c8e02943328545c18a1896430a1455949858e8a39bc4c2422384462c841124b9f8a0e34f25ceca4306b92e6656a8c771216117a5cbc7e713dd2e56283862097270d3c6fc4b919c0a386257ccaf9048906a673580f59c5e2c8c72b40ef81de03d40d44b8f901a2aba420cad70532058c4204b8d9a1a343c0ea82a50e9126164c28648916322c456b4b8b9df2395c7728e6b13712e266bc8318970f141c69e8d4e80fb01f43574b8598c22b4c56a8c771216188a071c03701c50d761ae8ada93a72b6c18f8a4307260d6a412cadb063e209247ccadb063e274a155c2ab11f1274e52188f913a50d761ae8b0906b52e0629d83928b8b171418b482d8e8a25ec416864896a70a640f58b528c87171c32149a5853226925bdc47f16f316745704b77896e2b4c26287db15ad178678288c91e0d0cee0e682790bc20cea5bac8e908012dce08685e896e30a6c33a4b6f92d2211c4b0437b883a107c200837b0fed2db621b8a2315021f7c30786171566066a5b4c27902c318d40b04b678a86183a5b2cae1101a288c540852496c70ef46fc4a7b95aa2b6456e8a7b0bca267c53a4b6188762bba2a5c54b16bb14ec37142df8dfa0b7a5acc92b122d2d5e56d843706a92d5629f8aee969f356c1328d5c969b2b6456e8ad50bca2dec4cf8b4d0c9e22b25a6c62f0b2512de25b8ad6961b2b544cf86390d151aa637c86a8915711744cc841a8f9720342ca44bf8ed612fa29acab70fc21f2a1e7c3cf07c214d2409c4510856107a261cad902b2204a25bcae5098612dc54a4447888e25b420e48898e2a1be444444c780aa1d8225fc63714b512de57184c309f6131c5728b4d169e2b845aa8719096e0eec1e484c11166291c5318ad5097e2c3225bc4c1096e131426384c311562b8a5aac4c1096e131426384c315b222ac5714b4f969e07ac5724b53858a181a5a7c4c308122b8a5a6cadd098a130425b84c3098e23745714b4987f6186c2a24b478bba2cca5a2c5e306752d0e3b4876b00aa240c2c08b3c9683111c4b6841e967f0acc1494761900a26c43b04b3d900a1d8258dc61f16351cce29d8732967725fc4068694967311a41144a7b94f62b7259bc6150c6a1d8a59aca23107a286a585c1ef0251268e67481ec8013268c004462d91a22c2a170c97f08160b822edc62d0bb52cce5238a729663201429347498e921d4413f4479825e11e2597c42b08d12c1656a87e716092cb62b4891b0bb22ddc3414b2b9452175e4cc89608b7f175c1d385bf04f129ee02a8a7a825304bc0944ae789320baa2aec1550aba054c0ae86e682ab05540bc86e68fdf2b941dd87ee914b214c4524a7b95ba2b642f2899f032222b2512c365083d22ee45d88be8f4717843d148a98eb222a245bc805116d22f645e827e8e672b6c5218aef06ba037421345ed95b600c4286836b06b113262f684c881c70d541ac80e31449179e0798a4315de037420f43bf877e2b9c399433395ce0f4453d833283db07b462785e691db2b9c47646ff95ce0cca1e5cc4f03da0f2a324cae70c910b7e1df86fe855b07b462782ad05bd16be62781ed0b5d1cd61df873489a30efc2684173989e05ca311cc4f03da188a2afcc4f03da157a1eacc4f07a9171662781ed0b89250e62781ed128520ae62781ed10550de6627837885ab313c16a450783da141a22fc1ed189e117a384c1ed0e11002e0f6800b1a623512238cae708e1132657384c896470efc7224b1f83da34ba58ec1ed1a592b261df8e468d2f1a5c56d8ac906b91a5e4bf85c90d2d2c6e4bf87ea9617214c5854a0d941a28243e54b198a061a2a58bcadd133e17842c24b1587f613fa29acae50a6a2cf42964b1395b21f9c2ef8a4e9593111c5644b1188aa106a412ca4313a51e663cc8824805300c40144b0f80620122451c99f11452c3656a8a8316092c2e4b68ab70cbe0f9a583cab70cbe1f2a582cad50ca6267c3f985da8fb72b6c21b87da8ecf07d43b348c989660a94464479582820944291879504892c0e41a86ac960317940c8879295ff09b45774afd95b2179451986e68ba7174c2e04afb8c4218a6314831895f3052c2894af7906a284257acb4d06a5)))) (q (q (ReplayFast.packedGroup 6 0x2b4c2bb8ad703cf11ec24a847f15b613ec0f589c915b21c645df86f103ce2b7454484df07ef0afc1fb867483cf1c645df847d184a2cf442d89530fc2079c5488826968f2b8c2bb8ad714430a640f58c17080e271e0b58c0289bf1c645df885710a20cb456d84bf0fc22d0c02a8bc30b020a7437c8a9f09be293c37489c718362d1a4e4c16316a520764ba8ad68f9f2b6c18f82ab07520e4c5ce41e7943a288423e847b16be11fc38c885d12da00a40f3876f167a0a143f0890314522c1c37c87cf153e17fc4e489c7103a14021f1c71910ba12fc3f0890314522ef42c08b07053a1be45108a1d0f9e0f8c54f85ff1392271c3204bcb9c322a3c5d88e6f179530be6fc8c2e8eb7150c3ad470581960314382808f0fbd30c66998d3b0be22f4a335ce711d09054e1f8815310290f9e33583e680132a4400441d99a1a07646874c2f8bde2ec4404860b1c221bf2615cd330abe14145654a1382ca09d4390c1ff1855085e4bf880d1446192c509847f042e212c5e186150e4130b62a0898e8e43263c45985410a4d11065df8bad10ae1602078c09d01e1082e0f283af12d5072e5698437050a2b5c15480391292030c479808f0ec62b542f481650ede2c2c1d4891104ea082c17f81ca875f2b6c135844108d10ea62a4853b0a5d09ae23483af075109a613582690725026604c8088898f1c8426383a698570b2c1fb4565865a0cac1928761074e0a143b78564985325ac122809d08d9309e09f813714e52f5e56e84e503ca1544538896b008a125404c8413131d12fe32b84be95ff2f5c3908761074e24f425f42779ab6357413b8afe976b2ed468648f982d607823a4c6f9149d184e78289731e0d167e18e83ed04e9157668687491a1d124e7788ce9128a2b8c27c8cf91a063c5c56d8dfb1ae20ba40058ad7090e11f47828ae11dba124c746831f0aee0c2c3fe82c3184a2b5463b82d5071a2a2c6a0870b08e2398c2ae8577159a0f1c5f7455d84ca3d146fd8d3d1aaa18345e489411c9a189c5d384fd1a6617c41df8bd3171113f654084fd15a6187c47c8527100a2b4c56c87570c260bdc4f2859f0bbe15742c78b32984b15dc0148455176f100430148f995b610e458e8b4089272b8c23e849308fe13e456c84e509ea13f456d8ad70aee1ff414c8bcf0e3e05bc550840109be14c429d82b311f12ece73183be967b0afc01483f70edd2c7e029867c944b28941ae4b1d86ca0d724c1cf450dfe260c7724b13853215dc1444865878a2192564c27f07f619322dfc65b023e16fa4f0c123023e2782435c123023e2c4a3d1c83f0ca21e8a388c1eb10d50616008800f03090f3638883cc85f70bec1e647258e221c92238c2fb0e490ed623883b486df11c41b7473595921cd2561cac91cb92a3e5648e5a85d30ba458f43479afe0d1a545cd191639140e2818ad493b3276456e46679452199a0f0c1e1176d29de41e8bb294c7234c59e454b8a962b92525c1f91585228e4518adc90ab047c42a484990922a3a4f1c14d14ed26ee2bf8a8a8af715ec53148e794962b521d8c1230761237e00889e28e1f199438748a983be26ea42fc32d10bd120e23f84829113237c47342ab89ba0aaa3abc7571111184e30988a896372c6c56f4ac780422b1a32ec8490cb91b4e0ad86d294db20d4536405980a60162189c305062517b60b785ec984707ac14c852b078e0f145f146fb84260932014c16f00510c5e37d8316984310cc3ef48af95b22b544cf85e5115e2a0c0c8840a962f2c5c5b44c1f83f22ffa1f3c96907cd2e9e6a38925157635f46bc8347174d175614f8bfe8b8317542e0498981021bba08ccc8d1916262408c4c1982663052587c5430c8e2b82434c3bb0866208233ac299067219d236dc8690db505961958164902307f40ff8910812b18dc408407d812a01f24c1cc19136d1a4e4c18692905f058c417494392860c5a211c31f086e108c5ad8abe82cb059458746978d2e2b4a136cd5b1aba09dc13688248d2f1a5c1ac4c1d9aca18a25fdcbfb1575306e56d843906aa00c4200844687530ea42904c199d02398c7354b2d95b22b543f38a7a930b398c4c249c195aa04f459645af87f61514599808f0c36150c4e0827f000a1482185c3bb06150c662d78318982f07e415f86068ef71dec5694c1595c2288c406852485230a641484c139cc639ba608c29903d60a3a5b7c99916dd303e317864c981b077c562449d8c6a1272605c92b0db5302628385f0980f18845c68506980b0c7c2b34c0382de1002101c3c7078a0ce41014c01857e07e43fe46fb8c46141437d4a3f877628fa4bac5771801064e0c98974965725b432a8b2a980307e45624b238c6a12ba177c2ef1639295e52b8b1c901338c4591472394461c843918ab310112ffe19c867297fb380c5ec45358e3214d25fdcbe51ac92fe60b48aa097ef09d40fa893897eb2444360435387be0d7209acad90fda04d2079c0f306a52fce05680ca97e317643414bef88f60ce42fb45f98a0e17e46874bed90ba216c4f24beb95b600e422684dd06c12fa6162829294b7296c13c4be7854e06725f2c63b1a8d17e667485f915ad26260028a6084cf06ac099852484bb0974133898897c70ce4144426598c22b4c6748ad715aa31dc48581ec84c32b6c18f825d04ce2e746ad8d5d04ca09841ef4bad942e2eb45df4be1956e) (q (ReplayFast.packedGroup 6 0x2b8c27c8ad700122b6c01c843706c2082c56c871909f620d450b89b313620c7c1ae8bbf06ca15dc154841f12ba217451489030c6e153c06140f184ba107c4ae885d14522aa40b080f105f9097656d843715ae0c7c1ae836d1c220ef46fd8ce9128a0ba400583410b7213e467c838d1516350438589250e4a1cb427a8beb09ca09746a38edd071e0e447a28d33133a263c23481e5185a0d1c731853b17ae1f3c726894103ce31dc0ec84d11c3a171418c87391c66231437e8e050bde2a3c38088091cde395c7428e6b074a3a041eb82b106650aee2a0808d0449085e29d85e884072b6c21b8202841707ac0c78ad700122b6c01c8ae30aee10dc388877102d605bc5f78339122210045738c2283cf32343da8c8a831f085c56b800915c615dc0c78ad70012085c571857709f22b6438c8adb007210dc1b088350de211fc18f835d06d60d94467842711f210020c7cadd15b600e427d818f03ce28820c7cad5031e11fc5d684c70f7a12720c7c1eb09f61fbc28185510f6e22cc56c8a470361037e56d803909f6037c23f847b092a11f45d68a1312ad037e0f28adb055610dc27d8407131e152c1e280df177e05a438c81e115b22444474827481bf15441548adb00720cb453b8951083e204c0858aef08260ebc10585e90576037c0a382db04ea063c360426d898e110210bc00909f615dc56b81eb04da07ac56d80090aee2b5c21b8a41063e0d740b5816f06ca085a136cadd148205a40b5816f177e10042d34203863e0d741b2836b084e233c10142178802109a0dbc54916b90026571857715ae2b4c004819309f607ac14c81b703d6085c0b48b12842f07ac27d864b177e11fc4d9832d10ca2acc1428339162506de56e883d177e05a4144419389f625fc40682170e461c6430a8ad909f2079456e883d062a1fbc071c8b30a4d025e14c81eb02d20a22030c8f90aa22b6c155829903d61ff414582b302de10043998608801322946fd8ce9128a0ba40058c61068216e456984df113a2a2c6a0870b04ca34f46aa860d0e4a2b6c31384fb15c63c5c2bb8ad705560f8c23f8b5f092a121c7788edd1e0a0024571847d092a2d7c23f8adb15ae0aac6fd8ce9128a0ba40058c61068216e4569889d1516350438582651a7a3554306872515aa242c63b86271e2e15dc18f84f509f213941de8ad90e3207ac536826d01c611fc27c8ad90e3229b456a87e715a607ac56b829912a6139427a8adb063e11f424a8b5f055617b43b784010a6214ec412824f056609341498061012e156c0c940e39a8e2aec1a389410e521a5c69986210c52380c2d9873501c60db44cf835d165e30a2071ce1115b62b5c15584f509ca09b427c8cf9077a121c7828ef11bf618843148e031c322ec4561873b0bda06da004cadd1c1e18b4746800915aa267c56d82ab0e3207ac413846d185229b430081b1013a095412780050482148408680e280132b6467d81cf09ce13dc5cc8bd3068e250470e872708722b544cf8653097e2bfc3f18639001228f458684c711321ae435d8a17124224a43ba44399a8e14140f28b850c52380c2d98e190e6a248c5d88e2504d60af412443e395ae229456984df09f62b8c2bb8a8709be2b5456988a50ca62b6c27d8ae30aee2b5c18f84f915b21c640f587e70fde0f8c1b6899f15060d7448d843911662cca1f1c6270aee2b8c7318ad309f22b640f587ef1c9a37ec674894505d2002c63083410b72137c44e8a8b1a821c2c1328d3d1aaa18343928adb077a33e456b84f509ca1f3c0ec8b990556044413b8d65068e250439484d10e723b7427d88a50e322efc56a87e7121631dc7a28f171c2238747198a8f1cde3a141d28a910c4e15dc5718e6315a613e456c81eb0fde39346fd8ce9128a0ba40058c61068216e426f889d1516350438582651a7a3554306872515b60ef467c8ad709ea13943e781d917320aac08882771aca0d1c4a0872909a21ce476e8e1d1c662a3c7378e85074a229456a87e70e32242c63b8f451e2e0f8c7468a0b12f623b44db8e811cd6395c5d88e191c0618a42af89531a652a466a38b850c52380c70c8bb11cae39ac74083d712f623b44c182b11d1a1c0442d885d118a17145488d32950f2b7428188b3185a15440f28407148e0f141e381b115b22c942ed879692473d14561873b0c7a1d143248f0f1dfa25ec5058e851cc639ba3baca8712451a5e3f3871915b60c7c56986530fa2187c0b088f50d2e1d742f6836516562eda0c9c193045106de56d8ad7055609b476e847d16be3d14674876f08021dd42988e4d0a76395c4128e7103b23a142e283a5118a1d1438186491d022f7478741b195aa267c27d871908da2c1404e8a83036e06c4120450395aa267c32984bf15fe1f8c31c8a8500aa140c37ac9b30ed21ba437a8a9e95232aa447a49538eaa23d21f1c4fb09f22b643f38009097e1c645df81eb1656216c4d983e314da17b2452cad703d6254c56b8ae303d63b7414c8d711bf633a44a282e9001631841a085b915a6137c44e8a8b1a821c2c1328d3d1aaa18343928ad51e8a189c78b857715222d7c23d848708fa124c5e78ef11e0a2b740b78339114a209c20087751d1a39347318ba695232b5c14c81eb15c615dc20383c5078e0ce4144495395b2058c589482795aa17943f68a3c903b33e45e881631821137e5718b47103a) (ReplayFast.packedGroup 6 0x10721f1c6870a8903462108911010201e406880cc875f2b6c2118ad90fc2044456e8437078e1004488828316ae107c2c0883508ba286402a86f9153e144c37488991629080e56d8061086e2b5c01c84fb0aee080c1d7897515ad0ebe0f58add15aa267c14f85f70ffa069c1b5816905862b642d384c30bca228c2c78793102e0fec0c68191032a18bc5a6864d07232984062436d9c3a0d867198a8e84c3100450f41b18776025e217841c80c307ac6fd8ce9128a0ba463083410b722b4c130889d151635041328d3d1aaa18341b08d4715760d1c4a0800b0e161c940308ae30aa200243138f170aee2b5c2828097156e2ab45528e8d1e8a097476e8e4d0362121c7788f0503662b6467d81cf170a18a473183be836315dc57183610aa22b5c569806104c2025c12e8add116614ac52383c5078e06c456c8b250bb61e5a0d9cad50ca62b744cf84fb036217943f38817148e0d2c3688a791175025e2a88add15aa267c27d8097053206cc56c85e506da11ec5e7836b06721ff43d982c308de027431780850d5e1e4c523808f0b36166452a890d0da10db614c840706d70f141e38be286c32b4c1308ad700c22b744138ad902c61e5a199c401080d0c560b18b1284c32b8c2bb831508f612545af8ad7057e19d41e38260862b2b8c2bb8a2115ad09de04d86ae84c3026c2ac86fb0a6109761dd847683973bc41df411195ba17740ac85130df227fa030cce918c20d042dc8ad31bf62b6c3138ae31e2e15dc4a282e900162b5c27a84f909ca0ef418f8ad919f20e345458d410e16072c56a82651a7a3554306872504ba0c5472680610fce3d140888b5f092a121c7788edd1e0a0dac6a38abb068e250439484d106c238441b6899f18520d7421a842b08d104460308ad70aee097418a8e4d1d1a2b8c27c81cb15a62b643138f1704c22b5c2bb825d062a39346fd8ce9128a0ba40058c61068216e457184f919f20e345458d410e16072c1328d3d1aaa18343928adb077a2b6456988271c221cb4268831f00c23d1456a87e71d1a242c63b84e509ea189c78b82ab0f9e398c76e811103b21ce413b8b990c7a35941a389411c3a38cc5478e6f1d0a282c4bd86ff1dca26dc7408e6b1cae2ec470c8e030c52157c27e8d3284c3351c2a888b3148e06c47088e6315b60ef46fd8ce9128a0ba463083410b7213e467c838d151635041328d3d1aaa183455d8347128238747198a8f1cde3a14005870b0e4a1ca4268873914160f6427a8ad709ca09843e78edd03b225ec5c2833313050dae18a8e4d15aa2b6456d831f077a2b4c6fd8627104e384439684d106c213f461843619d1a0ef41a389411c3a38cc547873b0c7a1d143248f0f1dfa25ec5058c131d090cce3148bfd1cad018656b857715c6124c3fe82b30aa22b6c18f84e509ea0aac14c806111f20a24584816f13a614ec304431595b60c7c51f842f16390bf629d863e84bb2b8c004857715ae2adc24985511845072e5718adb0aee2b5c0e5825d08fa309216dcad910a20154450874884bb139427a8adb184a05ac56d8029063e219414c8bd50f9d072e57184e509ea00242bb8ad7156e124c3fe82b70f9d06ce0b1890481572b540558ad8832714fc22689ea81bf387471987350e722f2a055c761100204d44604009836613ec06f80ab15ba20f45df871915ae2b643db8008831f2dd420e40ab836615dc57184fb0012037c27c8ad90e32192c5df89b3065a211c55980ab02c2185c16d40ab99d2251457184f919f2340c2bb81b301be064c6318341071a2a2c00484fb15b21c645df8e63108e3a343258ef1107a0cb423f86271e2e34cc17e8ae309f215dc0d980df0326002427d8ad90e322efc32589b315662b5c3b5863709f613e456c8719177e211c1968a9b0552192c4d98ab3050a11fc43289b109ca13d40c781eb14720ea40e58ad5039a153c055837b04ea10ec016825c85fb351c4ce8a9b04d90b6e56a8c21157d09b6674894505d213e467c8d0306820e345458d411a763554306800b0e160d1c1e68c2d1c9a263c29f8edd03ca0ea428285511a8e384427284f51e8a2b5c234863f03b2141c3108629146a387439388eb09a22a3c39c8e6f0c7a3a14505897b1dfa1d343248f0f1e0a1234159824884bb2fcc31f40ab83d60aa4097896701562d52105c039086e030a0e5cabf056e2d820d9cad715c613ec00480df0e22063e0b4864b177e11fc4d9832d107a2acc56e80f1850a219419c40df8416063c56b800915c615dc07880df09f6002456b8adb0072082c0788add04da047c0c78ae30aee2d0c31b81ca81bf079456d82ab0aa213ec01c8add04da049c1428125086e23cc06f81690e322b6427384f7164a159415c835d075e03a41248aef03660ea4360876e81bf079456d82ab0aa22b7421b803909f62efc5f08bad065a037c23f895106ba107c56a83a901d2042c0e68aef165a2c9415c41cb95b62b5c12e81690e322b6427384f7164a072a12ecadb15ae0aac1548437007213ec5df8be1175a0cb423f80c50186107c4a8808f02161d8c56a85e903d60ea20e5cad705560aa414284370072031406181cb011e1d8c56a85e902ca152429d84010ede07bc37140f195b6002421b820b031e318c56b80390c4e13ec5718f170aee13e418f836115b20d7441a871906ca0dac50b8bbf08fe26c44d980f1031e))) (q (q (ReplayFast.packedGroup 6 0x14fc17e415795b221144068ad312fe12fc55986f9153e293c37081330dd2055c1fd8ad30c8203cc36d412b943204ac0d3847f14422b5a0d3c1a703d611fc1d488f9080e263c200853f02de0cdc3be8a9b056618fa0d3c7b707c504ae23f8ad3097e160451081a68193080c14f8283150213e44348ad916da1704410827f07f60f141e38401000a245c10083390256023c04880c9007603f43ec85df15a9092656a8639133e053c19d423d82962c2a101cad312fe170c3bd419b904214b421b8b0f0a86066c30741db939207ac1d480f1101a13d4272845508462f3410183c5078e100419c8b0b0296126c28986e10a5e055c2a1853f07f617a430781da8407208429682f3161e150c0cd850083b72a9c06441b3901a288c4bf84bf0b02170c34a81a71392108c56c85bd15b9069e56a892f0f4629aa088c0530b15042e40680b90f66112c21d8a9d11f62ce2079c5431561028e030880d1446002427d8ae30aee2b5c2a881f901460a7c271890f0ffa069c0b7836b065a20f44238a01017220a43d98add0c1e191c46f808f04ea0a1455980f30dd60b5a079ca9d01fd028e6748ad7014615dc571800900c225d463b82d50b722b546a38d711446189c27d894505d2002c5698c6104ca22745458d41124a2aec3858bc917120f3451a80f31446154414c8c23051611fc5fc40f381e62c6c483810b07762a04569897f065a28040d983e1182a26ec3768110836707e42a889d082170a640858bce81e707e46b88a2309f63c5c69982990a0a18845658e051c3e1c9c0d9883d1c222b7419682991d1a07e4731836b08360d9471280f28367042c14441a782160a2a088c69907f5042e0fc8169142a0dac23f840681ff2e9435740a383d62b5c0518577053e0dac2fb816900c2288c27d8ae301fe0a7c3fe836b0bee0cb441e8add11be0ce411e807881ff285423f840681bb20f420b8add179a1002068c61d0c621932051c1eb19d225141748c61068216e45698ad70aee2b8c27d800900c2028c068889d151635041328d3d1aaa1834005870b1ae22f241e6897f101a288c78b80dd1bf2250407f86950b86042a086c84b108a20f44f28a6a82170a6451181a705122b640b48827142a0dac56e847f0b02208429687f10c2a2c3a07fc83d1c223874393883d15ba13e456c8e11108a212c19682991d1a35c431382891cc60dac20d88df06ca0ce4712828513ca30c45c48e0301e73d1406f8e4d01e31fbc5af825c81bb2b5c14c857715a62b8c27d800900c2028c06880dd15c6018441e8add09f200245038ad70aee207427d8ad3014603441328c611e2e3d1476e8ad515b21fb44338e2719d2251417483410b7222745458d411a7a3554306800b0e1635c45e483cd107a38443968add108a212c1968ad70532242c31c8c771d1a25fc31382890616398c7268b1b06d61344618860311be1ce45c4845d067218f451a846f050a38742ec82791c661be454786e11cde3a14505897b0dfe3b944db8e811cd6395c5d88e191c0a30ac686888103b616ba06ecad51446069c1448ad902d2209c4978a1515ba11fc2c0831f01e103460f587fd12fe20345118299134a05a40b5836b082e285423f87ef0a5a150c29388870c2a16042e18695184a180c22e89e081572d7c29640a395a6203451184fb12b607ac051829901ba0c5414c8ad5144613ec56c80ab125e2b745a5831f01a22c4a06ec5b101ba2b740d380aa81bb0a6427d8b4b01ba05a40b580d11542220c142858081bb0a6414440d182d22a841b5847f0b020bac14283388147203451184fb014625543fe82c515b20adc08682c312fe203451184fb05560a644d2816915420dac23f84bd0a5a1fc40db84990a86149c44386150b02197442489d900a60c7c22a8bc6814716c44068a23053226940b48aa106d611fc2c087f10a5a18543ad409f863e270a030c1f915ae01843db80d115aa2b5c2bb8adb00c210dc0048203156e044456e8413154a2e0c55684fb15c62b643f385e50a26052c56a8adb086e044456e85e50fce267c2a8803901e60aa4155825d03661dc447989490186028c23e891101fe0d7420f824501ba042c04f40a38a5e152c1098249048a043404e87b50b25027e04f83b70146119a209cad700c21edc068820315ae2b6c030843700122adc27d857702220f8e56c8ad515ba04d4400866107c503a60748aee87c72b5456e8b2d00aa1d840e643af9362298a088cadb063e2892068c1eb01a103fe56d82ab0ee209541278911022103be14f816317d1034606885770012080c55b8adb00c210dc56b803915c61dc447980ef08fa1dbc488841f01aa233a077c0d100c22b6c56b8437007223cc07f8ae30012080c3b882ab0aee2adc0db8111064a244409780ee81e72b6c26d80f281df2b5c1548339147203bc5b9411195b60d7420f810b0bcd03462bb800904062adc56d806115ae13ec57180d10222288456b847b092a0fda0c7c2d507190346068847d028903460b282a9086e00e40c7840101a1044625f8ab715b6108c56e8b8315b21f8408883af053a11f402a87ef0ec224f413c85e30b1e1f641fd869107c50ebe25f82a9156e2b6c21b8423170600e41d78b8315b212fc3f0811115ba2adc3df87691686015409182830bc62154200858f0a261f64210878d0f121a1c340845d11962b221d7c3af01a2) (ReplayFast.packedGroup 6 0x33c2f4824d091a106206ac0d500a6023c56e8ad90fce267c218810101da035c32c80cb0a0219ec337890d0d65040656e899f0862206456c8205107a0bf206acad50676035408081cb083e088c21d846886df17940c8433b811e12dc06542058fce1c4c3d081cd14e9017e56e883d0409016656b8a9911662034323852712fe0aa40888401005a1fdc20f80c501aa0384012805900be0eda102cadd15b2267c2f282fd02c2081421843158aee07e420342fd95ba2b643f3899f0bca1e4a179c5e314c90b5e30e8b58832f065c0c689168523221c3f48500851324ac308891684db04e44e042659d020f5a124c1eb01dd06ce00381b309da2b8a121c2bd052104ee56e8ad915aa1f9c4cd813a847b05c42714233946a3872113ce8307ad06ce0d98ae2842f2f9c2a341ff83fe1bba102c8190f4106ce08680070aee2b5c2758add152a2b6427781b2840700b428680d30e09079e495880e83b705c438841cb8a7e085a0d9c83b14462adc38c8a1b136226cc1f341a785061002095c61b181504460b68478821b2ddc003410b84020a7c14940df95b60ca43ed40dd8eaa1e643c340c9853219ca051c5430a5901861b783d28013185429340078aee3c5c57184fb0012018451180a3156e2ab45c18aa501ba001c50c847f136226cc08585771e2e2b8c03080a300122adc06e800709f6288c50c847f01920eec1e78820819313e456c8ab7170611fc4d889b301be22cc40684fb15ae2c6c064847f16362b4c0fc8407078a0f1c2ea40c995aa05840e687e704f2174c2ef858f07f61b6430e80c88217042c1dd81f9080d042e56e80df1166203427d810b14422b5a085cad502c22c5c0e6899f04f20cec52e874107e221cc280890d0bfe1f7433e40df916615444068ad703ca30b425e83c5078e04346a38ce91a6630b4459880d1446189c27d8ad709f22b6467c80df12fe149c30a82790b86299434a812b111d037e5698c6306820e345108ad518ee1f9c0e685f90c42037c4578a83133e179440b810a81bf14146a38ce9128a0ba46998d3f1aa635a427c8cf91a060d041c68a8b133a0d1c3148a3500161c341e68e63185a39347788f451d1a38441368e1d07421c9c06f8e031bf20c7c54d410d95ba0434569811114422b5a088cad5039a1edc596410d92fe24f4293861504f20a0c2e182750b7a051456c410b86960644025c15504fd001e03080a300122adc2bb832d107a280456e800700962a043758c1480972acc0b0861715aa115426a81b2800f33a44a28ae300c220f456e84f919f2340c56c84e509ea00245008845065a03742a88d4701463d1455b8e8d1706288c31384fb1e2e15dc174800b15ae34cc0f285051a7e03c43868edd1aa639346b4804b15aa31dc3f382d5071a2a2c4ce8347079a044406e85051a8e33a44a282e91a6634fc6a98d6900161c345718061107a2b7427c8cf91a06012c63b82d5071a2a2c4ce8347079a2b640518ad50fce15dc0048ab703ca03c47268edd09ca13d4500832d0aa23d147468aa517062ab451186271e2e2b5c14e810d0552398c54d810b0802001c24385151de23c140d340078552079427284f909ea203451184fb1166152c4c78a9d155e305429f81bd08d218fc3708229000e098c2ff8aa6821b33a44a282e91a7e354c6b4800b0e1a0d1c1e68add09f22b6456a87e71c9a3b74708862715a6099432986210c5228d470e872711d61344547873b0c7a043445984871de23c144c2410d92fe3054374810c82232acc0e682850c6a04440ed82a91cc6072c243847d0ede3bc47828a9b021614540d341cb83ca03c47268edd0a0a3d1440686271166152c4c78aaf182a14fc10281e707f6190428086d9079621bc30886211bf223fc31489410395076e674894505d234fc6a98d6900161c341a383cd15aa3934406862715a609944bf8615166e18844f187a90c52146c2888a35112626a47788bb283671f7c55f41a7836610dc0d38df918c625041df85f915f506ce56b816f06f5069e21d80bf177104364e08b32809715dc57180610146002455b80dd03ca03c441e8add14020cb42a8880d14462b5c025845509ca13d44068abf0552196421d842d08d225ac24a88b3153a23ec114404b95a6069c030883d15ba00240518ab715c603740f28577169628041968ad715a6012c23d849507ed012e4bf829d15ba11540f280f10aa2203451188b3097a305452384010dd229cc20f804b0b8e090c0868388834f25fc55982850c2a149c459847b0ce9066e103868c82af32345308c8a8257014c27c8897063e0e5c56c8429125e20da088cad515b205545f8410d868a1a7206ec00901462b8c0308a2309f615dc56b87c30f92037404a810d14321f243e180950b02080c4d989b108fe04343dd8ab7170606cc08884fb09f22b6409586f7144221ac56a412b89f22adc0f587ef05061eec5c18a2309f6076c0cd8ad5078a0f1c200886b067208f2088cadd1442092206ec00901462b8c0308ab71706288c27d857715ae04ac55b81eb01e22b5c14c87bb0f921f0c3d88b83101a288c27d832d107a280456e84f509f213940ab8a9b02220cb441e8add15360a640f580dd0ace2f3400b847d02d610ec1d48bd50c7d044656a86390aa2042c1e283c706721df411982b3034e0cb42a188b313961dbc2a788cf02222aca0d3ca9d044e)) (q (ReplayFast.packedGroup 6 0x1b7e23f84b915ed011e56e83df09f2011c18646db87be0c041c3401f8046007c56b8131038e2102352c61b0d49089611282290a863062368cb3b15b50d4e56d813106a50d5641a854f06a91aee5168a1d1541192642986488d4f1a6c5bf86a68c53188c28286288d731fec56a413b95ba2b642f2813a8d5b27bc56c46a58d6a24ac60745c38b86289a34bc4750d2d012e541804a8c1b343c6868d5b1aba2d3c3d385d0830306441a5818104fd00c656b8adb006218344c386ac8d47395c10b8bb0862b2b544cf83148b7b16f456b42f195ae0a641784597840e1a7425d859681a31e641fd80d104fd159e1968847107a159c56e44d5805e135234ccad50c7226643f186690d150b4e0f5887a85470a8c169450984f2206436f43ff82de138a001c50900060ffa32ecae515c615d40fc85510cb91a5e26c832111b91a465198690814b023405246918b022cd2233c32908cd19de1948acc8cbb11d44c94649956e1e4231dc6d90c82023c0614637813a18e4122430d861a09f22fbc3390bed053e31c814e875f21441d740ab95ca02ac298463380a61b02318c299145512c61dd84b08b172b6c2c586d4807b00f456d461783da2b5a2aac55515c5184652a82f506a9183656b8031014118260a1813f118e055c56a460195aa19544cc84ae8bf309e42ef87d88bdb0ba467489448bd32b8c2aa8a92861f2b4c01d830e83ef2db456f40ff83ee03fa067c0cf09250e3e18f838e84032b7c4bf82008193077c06445e791a22caa22fc82b08bd135600884d4875720ac1d54435886a2b7a06ec14d01b90dae5ad836a85b7227c16d45bf91a22dba1fbc1230b7d0f5e1fb8ae487730ee4569431587ae2b52179c47506290abe38b82f283270abc0c9420b84162b4a04ac8d70129097612e8ae481e303c457241b7836e2b92095c12b15bd0a261448ade81ab035456f42058eaa08122f1c7e312a517760a18c268bb7150458745d789f628da0fec47d03fa24e2266cae5099a14aa11cc3c30471106620c8ad48bab0cdc3bc41e383c62622101c47b040512fe46b84be82c3235c0b0445b887a116a1ffc3ff1ced17064d38adc803b007400c81d48b7b00e43b240998076030a013c38b004e0e02022ca7108f2026402242f18eda2b5a051c2f505e2149c0f580a28b6730bc56d45b194f229f457845af93462b5a2cccad508de18bc2cc44a995c612a459384a487ff39e420283fe8b372b542b4827f0c5e19da2c1cad50bbe19942c1458b96d61a3a080c8d102010ae60f282b88acb2ca40dd454f94462b5c01c8ada820719f408186b28a972b5c26c83888473020c0ff422b845608e4368451b94461622045c08b093d144614d854103d62922052c1eb0a8202921d9cae30aa225da17fc2ed05fd0eae22f8b8884d70944129826b07560ecc13e450395ba29c427ec27d07be0c045374399873211a2277c2a91491137e56984451291135649a89ec898f34ec4928d550e0d131622e89990841130e4c08a5289832e3c570445f868217ac6818bc11a7a117c5fd8492896310cc4e144a78dd6218a067c55f019d12766a38942867f37e419f449b88fe305221ec43d11dd07560ea8ad689330a6c0ef88fc89270d042f58d0317820e342838c311a66157c2828628891b136447044798032006c00e804488ef117422a87f287632acc1d8827888cf05d426c84ce889b0204065444b91a2175a220cad30552082a21cc4d10e710e3e21b8401138509a61c7839504d10e7e64681570d4a1a8c11642c78a420e7c234426f856a0b1a134c26f04d110d64498b4911fd10b6180827c80cb1484032827c883319dc5be8592870b2b8c0a484a6808f011c1c24413896212ac57741a9936e06a474041e791a2079a139c3f316d109be139826f04f90fde23a81b6828b07bc0a2407180e23c120f9c1f300f10fc654088b887cf2adc514896080cb021c03243e380a6014433e42418aa2052412043e18aa224c21ebc7e30be90f4e2bc8ae4868f35941a343cf86860d3420e436d92820db206ec1390dda03721dfc7c50f92283a1d3c3a717c10ee601c843701890ed65cd8ab4875338cc39a43a1959618ec61543978c1637ea1c4cbaf15ad0dee56b82a912dd0cfe56e8e0f0c160b7a19dcadb101a25fc56d8a23142a1a542e185808633023c065431588fe2de217ecadb12fe170c23942f996f614aa16bc2c30ff908f640c88a284030804539422395ba38441de8bd8812f0ee404b42058fc21c64086420386622192100c8070c81072e56a8c770bf106ce1da82f8821b1f445834101956e19a45b740ed840203ba02ccad915aa17944cf82051002162c0e64007800e01642768ae280b3001c260805881af18cc33e4059800e016425b8ad280b3016457140d595020b5a067c62917ca0c6202fc3470799016656b8577000e06cc56c810d101a22cc02c892b0c1e017c459892b0c1e13ac56e8551101a1f5c4c9833f125608f44438917011e0444200833d08b6156456a87e70bca065a02fc8311256245c320808f0552044420e88d50801016600381b30aee016441885510fae264a02cc00709d606cc45984e909c22b5c2bb823d021a203427783151532131402c808f055207940888401005a1fdc06a87f7005a079415488b30aa213a427084eb047a13bc58d80910e0a017c216843b0c1e2b5423481cb0406) (ReplayFast.packedGroup 6 0x39c0b884d904121c3456b817106f6086c26c803904121c1414f817714ae0b5463c8c770526036c21b80cc82ef2b5c0b8829f0e0a35c4674894505d21ac45b886ef0e62318c0e5838d02fa33e2073c01f093211c439287051ae22b9438d87e114661c640738853156e28cc38c877881cf07b41028a5705aa0d040bb8c7901ce318c3e485e5133e1acc11587ab0095081638d8ce9128a0ba456b8d4115a21edc1028b7102de05ac1d0420599f21d546748ad5040a17943e48314849334cc69f84c705de295c16a834118f231dc63186750ca617945728a330aee1c6456b824916e21c8c0b7816b0a6a0e822a9c55308e21c943a189251ae233a44a282e915ae35041778a5705aa0d0463c8c7718c61f9c2f187971ae1178e49b83d30bc51d0e6998d3f06451c36674894505d22b5c56c82ef01de1c32398cad50bca35c43f08a3c8e3733a44a282e915ae2b6417782490e1b1ac463b82d513551c162bb8ae4893333a44a282e900162b5c26a870b05de295c69f82d51a6631dc37784990aee2b92377c2d518f21fb41a08c6318ee1d542f183d3126d178e5b8871b02de05ac47a8ab707422b920bdc6ef15b10126017817b06560122162c2d50bd505de16a834118f2178c63140e7886e31e463b82c5147205ec0bb84010806108448880e703e51ac66a08d3d15a1159649a8a4c8743100c2008788803f2b7400f81ed15c90c8e6a385050e09081656a8c77126e0b546318a57071a072c69e41ed863e0c8c2bb840315ae05ac09781fd15c5007e2b28ce9128a0ba400f8add06460a6c15f81df0e1a2b9200fcc7705aa295c26a8d410e4a131c56889251a6634f45728bab0eaa31dc16a8ad50cd22adc10285350e322b5c631851f0f061f343c087d303da072c56f83a1071a222467c801f105e2b8408c857517da2efc37b8a310e621ac2386c5770c0e0e3c0b58ad68d4b1e6c352456599d225141748d7108e2135452b82d518ee2b5c4ba8ae48aa7351c00585050e1914a604e86bd0c0113560058d410e150c8e00683230aa611c426a8cf915b235c439285290bda10dc0178ad7179a05bc4678ad518ee1d0c0298a571a82131c4928ad11a6634f42b28a5f079618245da850719d20e322b2c7550fce194c2af83d3126d157e22b841e8aa72b5c19185ed00161c2c6a08011001a0ce43cc45298a52154c29485eb05d2002c1918ad7001a35c426a88cf00522b640298ad50cd2295c6a0870b0e4a17d4492455388e217ac174800b0e16295c6a0452986462b5c16a88e318ed13be5c98dfa893b0a7c0fc852888c30a6423041318abe04c219fc33f15b50e8664686cd19150c6e21b8329083d04c61d0849c81fb13bc154813104fa03f43ba40fb822603ec36741b98aa60c6a028cad909f205240dc82cb00a215923d6cad9059621fa3d4ca810f95037e17a880d01bd1e3e3c78ae48a5f2b940f5852e839f2b542ef87e70d7100766868d0f003a178456b8751039e2b62111c22312c62ec2103c1fb040e067a148c7ff0521054e56e8adb116a054a1cdcadd07360e2a29bc5410ae611d429b46fd9762202457486fc8f4f10dc4e147a389ea0c6a0dccad900a213e40dc47138e2623d22facad5133217d23d0cad3010211023cccad70e86295a3cbc2a915ca292c3e187bd0f6e305c2bb8ad902de05ac51984010b4e2efc570473f81021abc0f1809d08311b1e1948573099d120643788750d8d04a624081288ab70aa42ad46cf96462b5213bcc8d19160414367873e83eb07d413b47918ede0cca3c7c4750dc11e367088add0e4e1cb45b189408f170cb418f851b15b51e260f189108efb0e6c1cc477b85862bb211ec05504791dd601980cc8ceb295c16a8c77068231845728ad70aee0bbc3ba8577078a0f1c33a47758eea28cc3d887ad0b4e1de65df8ae08d6717943f686b28c871794321477594ae0b5463b857b15ad1dce0b8828a8edb131c5e4476985322f8a394cb9715b116be21e882089d31dcc20342b7856e0a52270c4e109d22bba2b1c769153d13762d7862085430a842b184dd11ed051623e81448e4f1c9c3948ae91c3912c644184b08ec7251c56a46ff886e00e4201841f08ba013a358c6ff0d611d861a0838c8eb72b7456c85e50fda1eac3c946b38c72190e4cf86b28b0b154425e40dd8fa2187c54080dc8ac315842b58aee8893058402a844885b30b6456d422b95ba205c115858509fe0f242d3440b8cb6195c4f241d583aa141a16cc40b0c860b620dccad9029206e23a6c1cb0a0e318c3f9855c841b29fc5c44209841208340d1474991a2268206bcad5039a035c13c46a78d4e2b823a0c47f142211d4571473395ca0eec4e847238f161e3c28946ad95b62b4c01c844509be261a31dcadf0a02130c31d4247848e2be21c2c2b305822bba1b9c38515c612a41b9814b0d5907760ee8ad68893112456e46ad89f613ac3568adc8893267c22482728e2f2b7c4688500829f214c4238a2915ba2b6c14e831d04e9048e0918ad50fda199c4cc814e8e0f28cc5ef47059aa635a237fc9d713b62bc21aaca2306a91bee56e8e0f0c162f622facad50fda17d2378c5690bb21aca377ca330d591bb669985050b890d562a7883506aa2b6a36ec83509b22a82349caa50faa1a4a33fcae1136606f436e46798cfe19e42a2435595ea0d52370cae50aa21332199c33315c9))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c22640eb913e225436a403d8b9200f205ec20917822a2c5338760815f15dc03cc42315c60cac2008911063e2b74408843715ae00e403c808103c60aa43b88193013a2b5406680eb133e1af416187e70fc61cfc56c805302920f8412a80af0c5a2b7c07840af884203840578b2910da0722057cad508ba02f435e80e101d6239c16183e1037602bc27b884c81d72b5406180cd0ca61af4075442388460b4c56c442395ae204419285770fca0c7c56e8a330656100421b899512220a14196876712ea1ff456a82c3114617942e088ad043e163c31785990b262984569829f07710fde2a18530879726dc0018e80876b0fbc01a891487472b5463b890b07a90e865e088770165090e0b1824287332b8c27584a8858f0b1c1d18520858f0e64163438d8aa2079429b437b9a8e14146a7834681a72b5433480d2816702cc5e08a8b14ce063a1a1c2c51a062a2c674818e86832b7c4068a81076a2c6a073c70901cd05ce1628172862b38d4547430d9c6a2b0a17dce350e690bbe7198ac285d328d439342d5946a387a157c9410e4d0a864a08e1e84e717b46a0425f85d234fa124c2e91a81002e174800a847f185c2f8422b8c2e188210dc6171a7908261a085b8840b0d042f540b385aa16e2051c0b3016a028a0fbc43303ed07d622f862883db0c3456e41d58eba1c4a0e8c4e915c9072e00681f483231e7c2844185839a17e2067c45f019d05f6395825f03a2175c35585b7147505b63d48ade82530cd43c5410b863e1e9a081c16d025103b609083f681d72c6456a40e580a60b0c075834a81b30b0c04e80e50d05025622182a080c720fc157405f8eb20252024cad715c6007c6fd804901da0f4c3e3806300be2b64572886907762b744198a3305e61b8202fcce9003e37ec572804901da10dc0318cf90bda2b6414f80390f761f241e98adf012203645198add08460c7c4108c77083e0f2416a845d14ae0e3426a8d410216233c029855f1a8e249402f8abb03961d340818c628217018c0768ae515b2007c6fd804901b228cc56e83d3086e0c7c56f8821078e0f244f389f300720a7c048840302161dbc43c897f15c21a9c4a480d512e60eca081c43f13c5036600f8dfb009203b457284370f8e0f4c06c816f02d60a04200882115ba0bcc19940d980720a7c21b8adf0122007c6fd8ae500920f4c06c886f021602e206cc039053e03b421b8adf012233a400f8dfb0092018c0818ae519f22b643e387bb0f920f4c06c8423063e208456a8c77078a0f1c16a8a57071a05f402985df131a042c14e887d04e62b844d88a1882fb17b46a084d5083e11742af86e70b1e19f41a581911a8e24940bc8551013a09fc0fc805f048e001455d8ac703a9036601c829f086e2b7c56c8ae502fa25fc105818506860f3c20f83c501b1061610d81a282fb2b9456e82f300720a7c21b8adf012205f4192832b021613a20bec039053e10dc56f8091083a0f243f58ae082770644025410b87921fac570410395ca10dc56c829f00721f0c3d887bb0f920f4c0b88a0d13f619dc18d832907760f241e28adf01222b8c34b80d90fd62b8206cc45d086e0a7c01c887512fe12042e080c50c662b5406c810a81db2adc02440d382762b52031c7b715c901260248ad70f6e2b92024cad915ca007c6fd806315ba012456a8ad714961c64519883d177e2b82024c0d315be012428f8ad681a7018c56e804918c60d042f582e919f2295c6a084d515b2007c6fd80d30536058431c899f15c22b5c2f287e70772040c38c86650d21034e6a3892500be2aec56b80d315ca37ec525810101d9034e63b83cb020a18245da850719d20e32031c04918c60d042f582e914ae1354572801f1bf62b5c031817d030a012463180d318ee2b6456b834119f20f2c0828609176a141c674838c830b1ac402f8abb0a3e351c56f85bf053e10dc2bb831f04161e84410821b078a18e419c86ff03fa2b8a069cae501a62b5a0becad715ca034c56a406395ae2b94031866901a62b52031c7c515ae0a7c01c804918c60d042f582e919f2295c26a8ad915ca007c6fd8423086e15dc105882110d2023c03183c9078a0ce40fc829319d20e340e586b100be2aec6a3821b043a08fc57081a30a5e1fac43786de81a700a414f8577182e05ac1c7404995ca01242ba843706522b5c01c829f09b205c44b780d300922b5c0b8829f12de00e45728575003e37ec194843f086e194c1048ad90e3224dc49782050eba2aa44388a4b02fa07b2069cad503d60a4c3b2821b019a03640698427030a1002104cad70f6e2b92102c65315ae05c414f85750fa212743bf821b0d4203be35e80cc80932b9400f80490f6e2b5a024c0490fa22b946fd8ad901de2b5448c892f0ebe1d745548ab302fa07b62bb8437165a208443483c916362b820becad512e22664472896081df03b456b8ae50aee1c6414f8c1702de05ac1c78add0e0e2b82076c4371bf62b942bb85670e32108c56e8a33177e2b82024cae51bf6197c3e286530cae196c56a84370aee301456e817d15ca197c3298ad50aee012407680490aee0a7456b8401106603ba076c93d000203b456b417d95b21a4457040e78e16039a0bbc29f0ee5039e3b682fa81b728cc2ce401f803e33a44a282e90aa633a44a282e9003e126423887251ae2092456b849908e21c9401c801f0e0a) (q (ReplayFast.packedGroup 6 0x1aac31682ab002a0ca426c8ad900422b8c23a8573104e04d41eb817110260adc27086c6826b07ac572401595ca15dc00a40c98e3228cc0318858802b2b7456c802115c62b4c355862d104e005472684bf026a31e438c8a3315ca383c6998c61019206745728ad915c615440f2850505561f8469984431a76081412f84c719f20d1c14c82bf182e05ac0b7840106661dbc05586030ab2026c29d845908a2084c126814b061233a43b08c09050e0774686419d8bd6151c1798dfb157209dc1b040c995ba1aac0108ad30c5a2b64571882715ca3bc473180151c9a3a3438c8a331e2e189c7078d3318c2110c102825f098e002c2a382f31bf61c94572847b08fa3b742a881e5019205bc13d8223080207a404d81cb0156084c12681410916067478284988a8f2b940f28add15b200845718ad3104e101c1e283c7044504d656c871915ba28cc329899f026a17ca24cc5470b65088e14c8bfe80432b5c5698ae300422b942b981e508ea10241e283c7096e119a010cae50aee398c56b8ce90d56189c63082051a66097c22184c7001634ec1bd83cd072e2b940f28ad315ba18b4571855104ba393426887391de23b747468ad90e3228cc78b8d471a9e14147078cf90ec2008467c8c610ec22b940f28ad315ba1aac3168ae30aa209747268e8d1e2e34cc2218d3b1a8e353c282820504be131c1bd862715c2383c56c8f051e0e224c00e89df172a2c142da8c1d0562088c2eb85c4804316cc2f58021183a2ae424c8dfb18f220f42f286530fce267c3218792804317ac01083608baf31e44d786530fce190c3094021983a00842eb8c068ddf2b5463b890b09b91b7e28283468d6b267c09d42e185c22b6a359cad504fe18bc4e6846e84030fec10041b18a8215441dd8af2802b2b9400a81b08d63194c3f38642893331845698499172909de6748ad719f22b6401085d704ee2e3406746438c5e1ad43214499910208ac24c81430b691aae56f8ae503d615dc0788ae28d4f0a6414546a38a0e33a40f7468995b22b745808ad48be701543ad459b9de21d2a2b8c2990be510c656e883d14662b542f2899f0862206c40b859a875b09cc49241b988a615c40dc42df875a0b7a2e4c84f1e2e1a220d4c5c903511a4618283b0860f0c1c13f46779e2e0f6a25ace77080a1a421e5cedd11190ac673183151086282c1ec8e5705610c36493849685df0bbc1e5830c85f70ea417d83cb8c1626f2158cedd044f398c7788e6b0cbe282c427874b079619da001cef115c6089c427874b0c66018426483db1e1e3c447828f0711263be425a8ee500060ac21e5cef115c63c3c7888f051e0e224c77c84b507951a8626481b28cef18cc33b469f9cd6178c07a4173816621dc0b94691887e380c32d8e190c7a1d14319806109920f6c787884f1416210c32b8e791cd624ec35145b38e72210c31e85b28d1318cc78786778cee0182341c9e9102919de1ed84c8872f383c56e872d072e0aba158ce81056119d64bd87468cbf39c4743465b9cde1cf232bce6f1d0d002e005870a8c673d143a744f19e8a13c2264cf45099118a604786888bf310f42bf894d08410dc61b885f881ab035456f413b82762b6228fc00f17750fae0068bf4858f147c56a423f87d62b7a0eac77d058d048e3f381d4823f047c0908122837706ec56a41ef843608fa081c1ef020503b642b80ec817315fc05c4315862a17aa10dc0bd04350056195801482e705cc5e0462195ae1edc57246178ffe1a7a302c83506ad17e62d48369106a288c1ab45f189a21cea2f7cad50c7210622f6cadb1bf217b2218cadd133e10c206ac92b0c3a03540b688d90b5d16de302880304f111c60a4872080e301c423883070b6d0db66fc8adb15ba383c305836c8bdb380c37d45199e0a3c1c44984b50231108e4d88518861b0bbc211830c89531c645198bbe802b005425445eb9c1e2b7411985b88bcf0bd41ae42679606099a111ce051c32088a16fcdfb05bd008e6ae82571ab5008601180210339178e09b81390899175e0a1814d0899172600c801b033916e61b08397087d16de7828f0700e223fc4ee839c8b67282c7a2882c89db202c31d416789da11d40b344cd88fe13320b3c16708bd16365fa876e8adb2adc2f3407980f210722b3c1650801154e37e8e568743340c1d045099a8e14222a6c2bd052515265cf837a812f2b9423a85730665005600b80151222025a2a3c72d09a114de511858114210c561198314887f380c21f453580f2100a284cb9f0a1114ce5cf8c088a6314e4298443f85aa10fa265cbc515c905a623f81690996283a25cc47f097220d42d4451f8fce1d8a0ddc34319f22b6463b8ad318c2242c1ea81ba87970f2c772431586c2229c18a45099a9e141e2828a8c89ef15342a48aee89d3088c2d943eb811a0faa26ac54301550a8670182a089532b945d480f0894b38142f7449d95c612845af84a4893308ac5ca8105176907a60f4807c82772b542f2813b0ec5120656a86530ad906ee5cf8d0f1a1a2b5463b8533037511c678289dd1e0d117e26c86c6889b151c45e8adb077a2b720cec19d0b1a26b217dc3a908460bea221cce901790d0e67c8342887f0d8418a842395d238621c3caa70ffe0fea1c1c38716a20e0a143c99715de0d1c0ec8c08841305c414c829283c70b0c3f38286837733a410d419395a6) (ReplayFast.packedGroup 6 0x117a010cae50aee2b9401081f9158a2b5a010c00915ca011456e802115c611c4570855103ca26d40a482b90596010c1f0409f87e624f452d404384aa2b8c0a4855115ae059c0b282ab028a04143b7827512220bfc29081c7006e010c04f85790ad609ac03981070ac2139c26d849f0f5a02c409a8358813f2b5c0a281e50665008657281f915ae0114001809f15ca2b8c0dd847b057e008404d83c70396085412541bb813e2b945718407078e0f14111409f8aee2b92028c5430dc5011656b8ae5001207ec0228ab7063e07e419e404595c21154004831f15c6014457281fb0e32154415581e50af600a415f833d0c621c1c3d1804502d611e40dd840109ca027c215846912d6273c24a809b05fe088a0fdc57715c907666868d0f03b216420a9c31f0856054a0f4c315087e384406d8dfa82bf2b5c16b8299063e13e40af816300020c0c1478279036a177c22b838083bf184436c41bb935e140a0b9c85110ae1f844f282db0005057e026816314a104ae190848c822310144dc400983be0024572402795ba3c1447f85e1091211dc01340ff8436353a079c15f0c2d03ae565860d062d02f609b81430d6500262bb800915b62b84569834101e22b8a00ac385052a2bba004c57715a62b6c1008adf12fe2b844068ae3001203ac07f801515ae27241008e4d15b603ac56e860b1c1e37e463082051a6607a412f8ad315be2b8467480bd098e1c9439684d10c4e34ec07f8ae302560dec1b6873b1a8e353c3168e8d107a25fc406850514462b5463b890b045630742f68e570cd6282c1ec81fb1dba0f241488543152e3c5c11340eb95a62b6c1008adf12fe2b844068ae300122b5c56d80eb01e60cb4423833c81e72b8c56b80eb15a62b8410081fb078e0f14111400988fe06ec45985fd001103ae5718ad315c22b5c07f82011dba2b7c56d897f101a39342828a2318c2081469981e904be37e456a81730ca604045688e8d0e4a03ac41e825b0fce09b416c83c91cc610d40798d4706f6353c15784d10222307416e8f1708ea22cc19442dd9c223bc418442d995a603fc56a865304b61f9c1368adb01d620f47088df918c2081469981e904be2b5c0b98ad10e4a080456f81011d1a242c63b8ae30aa22b8476e897f101a39342828a2308121ecc78b82b10ffe23fc22683fb1de21cb42ca84d1011e0a64674822503de094c4178347176a33e473180cf0611096e56b882f15b103ae6fc8c61040a34cc0f4825f15ae05cc568872501fe2b6c1008adf15aa04047468ad30ca6242c63b8ae315c23b744bf880d1c9a141451187f90b1607ec67483c903de398c1488435068e150c4598a7914fa0abc54b84d11e2e2864075825b1c220b6455688bf05ba1f9c35c8ef10e6e1cbc1848cf91a1e124a16ec82f15b10b665708adb05ba20bc56c420195c603c2095cadf15b6288c40682fd107a25fc25f83af04f21bd416c812b05620f2426a40f395be25fc406812b125e1c6425f88451566240c37a82990d52080407987f483f72b6c56f880d144602ac2a187ff05f613020cdc1fb03350ac656f892b05610cf658889c705e50ca63ff8200861337e456d843f096a16ca079c13301e50bce14c867281ff2b5c56d8ae115a6288c179816f15c603c456f880d12fe0a641b580ab0a8603c456f840708fe1dbc54e87fd01fe023c2ca8b9b0a4d0bee56d8adf12fe203451187f90daa0fec11d866d0b290bce2308ad683772b6c4bf89b1136609e455985c282e72b4c56a890b18ee318469d817303750bbe69986a285bf2b544cc87f28563186c2ca4105828a159a023c10503dd006e1ca83828033006400d8046850f2b7436d827c84ef13f456e404d82c60c7c02686c0846719542df41e984be002a034c06904f900fe01f81a0833b07ac0784153889e107a088cc610dde2b4a04bcc6107462b4a010c1df0445000e572857718c20814699825f088600546b880e7098e2f241cb86ab1c1e2b7469d8ad915a62b84313802115aa31dc413890b1a8e14146a784dd151a2b2c11982fb1c0a386427482ef0e76025c0018ae503d615c456b400395a62b5432a8add104e267c2f2862715ca07ac7078f1715c63bc42a880f10f2a393476e8e570cd60e947318e6b04ca000c42787010b360cfc319806109920f6c787889308620b7a04bce0f18c20814699825f0886131c00a8d71179234ec56c8ad315ba00844138d471a9e1414546823301ce0e5c17d86ab0c4e31dc56a890b09ba2b2c5708ae503d6025c5718409078e0f140c186a715ad03260a58636812f3a3456e8e0f0466381470c84e905de1cec57281eb1e2e2b8c0788e4d0561018e5a4827e804300546068ad6802b2b9456e8ad915c2005456d802107a615cc09a402195a62b743558ae1002a2b6c56c80210fc212fc0648ad915c62b9423a8ad715b620344bf81e5081204442fe86e111662a641e38097067a14045118a3308e600f42e3850d07f6014c37b86450ade066a010c01515b62b743558c6115a62b841028d3304be110c263800b1bf21c94707860b0e5a20344bf8ad900c62b9469d837b03ca2ae41d48ae301e23b74726836d1cc6008423a85fd116614042938a230c2a11cc2e383fb0b021ffa010c62715b625fc56e8f17019228cc3168a23107a235c7788e8d02a6008209ac83d0951008621a85b2802b2b5c5728ad315ba))) (q (ReplayFast.packedGroup 6 0x2b5c708831f077a2b947788ae3055611840f5829902c60dac67c841b088e02ac229853b03b20eac10e8c2b0eae187c4f283f30041003e569801715aa01343f6826d15ae2b7c572805f0792003c54086a503d60a64523827f01ba0daa007c01715aa2b4c56f8ae500be398c1e483c5078e003c746804d0fda09b46308205121631dc221824919d205cc56b88271c22002404d831f0c4e393411583bd00163bc45718d33003235c425f81eb05320ce403188ff044e0f343c684391dba18f43a281cb00c213240ef884f1416210c1b08ab91bf624bc03380530d820524200812f1271019e6fd831f08ae157c277834506920d340d1800702660e2c0228690803334cc00b8ad515a62b7c731800f1d1a01343f6826d18c208144858c77088609246748173104e38443138e4d0456002404d83bd1de22f2417780e70f1a0c5421c8843043a282c00c83d90e8a072c03084c903be3b74427406395be04fc0a184771682018a02fc00f1d1a2b4c00b8ad5009a1fb41368c61040a242c63b8443049233a40b988271c22002404d8adf063e189c726822b077a002c5728ef115c6019c05881070eae2a0402f8b1b03d6291c6fd8edd04fe15743928e6301ba1cb421c8d7102be18f45e48cf915720eac1b081c8820f2b4c00b8ad5009a1fb4136809b04562b7c004831f001e019c05888ff1d1a3184102890b18ee110c1248ce902e62b5c4138e110c4e39340058ae51de22b8c6998227079a1e340f580ab1dba398c2a18439148e18f42ae87450396018426481df109e282c4218315092620bc67c40b195be04fc0a1847700c6130c2124067801e005c56a804d0fda002404d8adf0456235c469806713ca177c22b860280cf08ac5718ae503d602ac2a1801715aa2b4c56f8edd15ae0a6404d804d00120c7c0078e6311ae234c17b8b9b1d1a1fb41368c61040a242c63b8443049233a40b988271c22189c72683bd00163bc469980b107e6160414e860308ee23fc11383cd0f1a10e431e87450396018426481df109e282c42181e906c2086c55c8d711bf6011420e8447101a0f3c1a783490266165417882031162023c67c827504521abc2498067176902c600b8ad5013608ac0268009001e1fb42ef84570c050066004831f15a6005c56a890b18ee2b8c630801d11fe17846158477003233e2007cad3002e2b5402687ed04da2b7c4b688d105be047c2fa843500a602c4115801715aa2b4c56f804d1cc625b456b8ae515c600240f58233078e0f1419c800f020e1da2119cadf0c4e3934630820515a6005c56a890b18ee110c1248ce902e6002c0268ad71a66089c1e688270f1a10e457281eb11a23844115800901360ef47788ae301563b742a18a47049615746b882ef062a210c1d287450396018426481df109e099473580f511362e446fd8c2b0466093467c40b195be017c05889e484b72ae41b08843074a1d140e580610992077c4278a0b04ca3a347358ab701ea35c45d142559cd61d1413285c8843b07741b0884314160f645c880f51cd626e410e424d956e058c115846115c908761e8874b03960874030404d809a2b5a0e4c89b037f03d4088404d849a2b640b1801715aa18e41158ae508c208ac04d801715aa2b94571800915a6194c56c804d028a10040f580ab0a760aac0b184f90fc6180c0a9863108ba114c15a826f07c607241c984db059a06fc3bb848f0a55093656b8ad915c2002404d8ad3002e01341158ae515c62b7c0b188d1028a07ac20080ab0a86291c230824b91a22b544cc896d0caa1a6425f83e70dea15a2115c57715c9089e0f786de83f718f450581fa8447213c0ef421d89920f2c100421b9a661a8a013cf05090e009a0fdc84f0cea07ec0ef86a081372b745698017104e026a088ce6b0cbe282c427859b0396018426481df0402184c088888c842b033c0988e05055906e627a82c10371084e1a182c507410806788867683f73c3c27841df9e1e19da0eece0505a9072e78b8632838f3c5c2dd41bb89a2196a0d8c3a90e7105d61d4873a82e7086c5684165973e2b4204cc09915a5052623e858c820b07940d84079886e01e2076c91703bd03462ba80d0801f003c1f5409b95b22b9456b8163053215dc0f5854c80fb15043b483c30155005e03e801715ca2b8c0f580f0812705d434b407d8aee2b92022c9b30df2158a014c8d11579008656f8a811661005e56b800915ca0aac00b8add063e115457180ed13920a6408281eb0042011456f88d100122b8c57280ed002e2b7418f845515a62d0423c802903d62b842a882f3057e05ac200833301561ecc23d876f039601f404d821301260934003814104ed01165888045180a054c1e283c708fa05ac3b48719036e0adc19786070a3e18fc164814b14860e4c26d842914de014c24886e503ba0b32083c6390caa1fb44cc8adf11a212fc2b6829d0dea10040558543148e1bc4599410595ca2b644e48ad681db15dc572406380c62b7a068c475025502c656f8a8111b622da00bcae50aee02c456b8c0d15be2b94571800915a618b44e48003063e011400b847d02d6051c28f40b195ca15dc56b8ae513922b846068adf075e2b6457281eb15a6008457184bf0e32102c06e817313ca0a0c0768b4501620f24055821d0b0a11ec0e5876e81632b7c1fd8a81148e19e4068404580521004588404382e2) (q (ReplayFast.packedGroup 6 0x865198a82802f26e425285531cd5003e505884f0e96072c03084c903be08042f081a91119000e570804d002e2b545728ad3004e17944cf8ad700422b7c1d7800305ee18d40fc8577007a11ba001cad315ca005c56a804d0006009c2bb80371c1e003c0fc8c61040a242c63b8443049224940058021068237ec3928adf1502187c3138e4d15ae28cc4cf85e515c615446a38ef1007a11bc04e862f0c6a091c05e858f0f2605ec226885300aa1cb474686eb03820fd467487d101fe047c6b8820d0bd6226c76e85f101ea18f47318110807b041c56a4037802e2b54569804d004e17944cf800915c62b940078ad7000600841a0803708de18bc04e83bd1bf62b7c1d78a810c3e189c7268a33121631dc7788c61017a33e42c78097007a04f4445826d0b42195467489b31d1a398c76e80631a8e188c102844304922494005872517920abc28482a103d203ac0d88843094a154c50583d90221018e5828d70807b2b7c13f83fb148e202c56788d90b5e165201bc2c30fce02c2010cad7004e0134007801715aa2b945718ad300c62b9456b804d002e2b540048ad3063e0084004831f085e2b941dd8ad7002e2b54013899f009a1794571855115a61c6438e87150e3e019c0fc85770e6602540f184270ffa133429c846f089e0da41c2863509b616dc5228190804300840338655006d0086572857715c62b941dd8ad3009a005c56a81f915ae009c519899f0bca154405583f705f214f429c802108de18bc31a809d00122b8c572801715aa003c02680210aa22b4c0fc84cd063e10bc1dd8a330bca02f41858a89084e163c0bd86dd0e0e113c1bb836906fa09fc0a585a312b20e14496835d093a1e7401e82f5095619fc333406381361c6438a80630c9e07e42bb817f020e29ea04dc57715aa07e4519899f0bca2a2445185c1102e041c2378599013a026a083c2c30fce1ff205ec1f901370af412040638e2a08f417b405f827e02f2013cad3009a005c56a81070fce194c1368ae50aee07e402f8adf00122b7418f8ae30136009c47f85fd00c5026e02f8adf0c4e38440048add077a31841028ad3002e2b544858c770886092400789250016000c1a08dfb0e4a1cb47268ae5009a026c2bb8e6308722b5c7468ef11dba18f43a281cb00c213240ef884f1416210c1b08ab919d2047e1028443049224946a3837901fe15243068346820f2b5c04d8e8d1c22002456e83bd18c2081456980170886092400789250016000c02f83411bf61c943968adf0c4e39345728ef11ae215dc5e48e63157210e41b0884314160f6405882bd19f2025c083874b0396018426481df040200742848edd11362ec45c541079dba213a058c57703f21ff204dc05f15be000c026801715aa2b4c039800915ca003c56e8ad30006017c1a0801715aa013456f88d1150225b42ee861f046a2b5c76e81f90aba15dc32a8e11077a31841028443049224940058dfb0e4a1cb43138e4d1a8e3bc46b887fd17920b0c15e8ab904da33e41b084350f4a398c04b8175170e142400c4073956e0584091856c8033096c00c40678aee0c2a02fcae503f22b8c2a8857704b900de13680218fce15dc0fc82c30ff9000e572857700122b945698ae3002e2b54007804d0042194c3f381e50aa2097456f805f133e11b41638ad705561c642f28a33013a091c12986bd0f2a18b43588299105e000c3948afd02760c7c1ef81b902a6168c2e8800508d209ec29084db005600dc03981ad08020b8a02fcad700122b741de800f1a8e3184569801715aa242c63b84431a66207c1028249124a14141a3800b079a1e347088ae503ca2b8c2a8825d15be189c7268edd15c23bc44178cf909ba307418a85f100be003c6a38c6115a6005c56a890b18ee110c699881f040a09244928505068e002c1e6878d15ca0794571855104ba2b7c3138e4d1c22008426e8c1d062a17c456e8009077a3b74329804d0fce09b45708ef1156e25b446884351cc6006202fce8d0c7a398c421821d1416213c3a581cb00c213240ef801d19d21bb2010cae50aee31841028ad3002e2b544858c770886092400789250016351c699881f0a0a0d1c1e68d71151a0ba457281e515c2013457185511de2002476e825d15be393431380210bca267c5198ad7048633e400184dd077a2b2c0ee85b90be2017c746863d1cc6210c505884f0e96072c03084c903be007444980bd022203d4674821480bf0a6412181e50aa2097456f8ad50caa25b446887fd08c20b0c38f826d0b1e0dac3d98b3280432b9400781e515c6154412e8adf0c4e393476e8c61040a2b4c00b8ad5121631dc2218249124a002c6a38d33103e14141a383cd1ae22a341748ae1009a3bc40048add1c220ef418a85f115ae13745658b9101ea19ac1d2805f053207942a8825d15be189c7268edd15aa19544b688d10ffa1184161816b02de09b41b58333086a1ecc23f87451666072c4428061118a1324381802080bf3a34731821c809b2b942bb8ad9105e2b5a010c2650445006631385bf089637ec429843f1c22210c44d83a501ea0952007c22b0136003c5718ae508ea00240958ad6801f2b8c572800f04560672007cae115be189c04d822b001e398c7268c61040a2b4c00b8ad5121631dc221824919d205cc00586531ae22f241e6804d104e1e3421c86551d1a00240a986510c9e) (ReplayFast.packedGroup 6 0x252203dcae10c422b5c14f803d15ca015403c806707920eec1e38e63078a0ce460f81f915c62b7c2a8800915b610dc01c80491dba2b64068809100e63a3418f841f009a224c440845d1bf60a4c63b8ad50c4e393407a89490ca601ec0a4836701ca0d7434283f080f70d0c67c83ad1dba0ef47788ad90e32050c708872d087218f43a281cb00c213240ef884f1416210c1b08ab90a9233a40c7404d88ba2b8c56d80d1077a37ec2a88ef119f231dc026834315be2b540b08ad90e3201ec09b813d11161764031815709021f243328c63077225242c083d50d92184c1b881650bde38446a385490e5a01f467481f480f72b6c18f8ae315be0fec31d82f510160d6c13f836706ca0d8c152814901160f7a039cae115b60c7c56f8ad502c21c642088ab70cd21c1c031807b054e01cc1dc894901ea0f7c4d98429145200945df84fb03d901ee56a8669156e2b7c1fd83fd159e18ec076894b0772202c41a89bf14c2073a031cad50bb209b403186b880cf2b8c570803d00ce208421b8adb0106035456f8a810b5e2b940fc807b11a62e6c2fe80f302da126c14184a680f7020c56f8ae1150200f40338821086e2b6c572813108fe126c44286eb03ed019e0418adf11a2020c5728ad7053e019c5708ae301062b7c572800900aa2adc03c862115b21c6401e8ad7053e2b6c21b8039063e042c0688091084e2b5404a807b026205bc3fb847f06ce03d4053835d1292252c1f8409595b60c7c213845d15c62b7c069847f0261020e02a803d15ca21a455b862115b207e4571855101062b8442384cd0136146a041c03d15ca21a402a84330c422b6455b8ae10aa207e4266812913862b5433488c3089e11741fb81b900f21c6456b829f15b600e404a808301a20a4c0a086bb020e217442d8aa9021a24641f684df07ca02c43e98663106a136c36e814f04f2005451887f70dd60b44072823701ea0452083cad715ca2b6c04a8039007a188456c805510d22adc26681290b1220d449683930a6101e63108ad915ca00f456b80550fce2b545e6829f182e05ac1c7840100f208e4258407995be2b8456d8ae300ce16bc06a80f280cf2b7c08340638d920ee202ac06715c22b9401e8ad7053e07e460083ff02ee243c146836b058604ac3108ad915ca07e456b829f051630045708067007a21a403c805515c6154404184cd00c504ae09581070b5e14d406a80f315c504ae5728adb0a6a01ec57140f395c2288c4068a81026211fc24d876f01e61bac590410795c20d0454088d100aa1e14571808f0262082c23f806280f72b6c21b803d063e109c56b829f0072024456a84c50c422b6457281f90fca2b84540813108fe1dbc03d80d301eb2b6c15383df06ba0d5c17a88350ffd034e35d88d115b60c7c56a8a8101a6029c4ae894b07fa08d42ec891b07221ae2069c8d115aa2a04555894d12be2a8c09582350dae176449481150d71019e56b8adf00ce2b8a053cadb027625242c4883506ae0f7c1b180a680f321a414f828b180207e456d808315c500f656b8ae501a60f141e3833907762b7c3108ad900f21c6456e8a33053e07e460f816905262b54196883d0afa214c428885705861794394899f15b62aa401e814b00720a741f481c3037a024429a800901ea215c4288aa9107a2b6c56a832d1412136449b8949006103d607a87c90f6219f41fa863681eb1c642d48937106a03d2069cadd0b4e188403c8ae515ae0a7c069810715be058c0b4cad90e322b7451981f9182e0a4c56a82c30bca1ca44cf88a302c222b4344818d103206543e087af039a06f4004878682c701e41408ad702de05ac0b880d315ba188456c871915ca28cc29a8adb05f21544571410795ba169c310807915ca2b5c14f8433132a041c60b8ad90e322b745198ad502c61ca4451865d0cca0efc33081c308d5041e572862115b201e456b817102d605bc140871915ba28cc29a8adb15c216741f484cc81a72b742d3862115b201e438c8ae514662b5c14f80d3182e2b742d3862115b201e438c8add14662adc56b8171177e2b8203ccae50c422b6456e8ad7180207e40bb84e307fe2b543f2890f0802041c2d3840115aa2b6456e8a33133e1a24571855106660be40b48adb12be01e20b1cad915aa1f9c344409795ba2b642f28a3310a6025c4ea415f87f61b142ff414395b228cc1be837710461ca209dc9990275050614b8b3e827719543a4413183f2101a095cadf07f625341fe87170c3a2402091c03b023f0fec31d409795aa179404b894f05c902a656c8ad50fce1ad2053cae30282028438f8bbf09f6127405380a9034104561ce830682232b8c4488399028210b2058cad7053e0284356898a81070c7456a8039053e11140b5816f0672167c04182e70a520332023ca8d008e02c454640ff853e104c46482b3049e075c08a40b1808602c40f740f5929200c2075c327130d01f6726843f00fa06ec0fd407d9c9a10fc44d8e4d15be210c32b869f0a39019e57281eb00ce0f0403e40b18c122ed204dcae503f21e3a04bcad513360dba033cae50a8207ac055406395b6288c4238a8115b625a440680f2801f226c0f48843001d01565408969101a079a00bc131002d01361098272808714cc283403d88922b7201bc5430561009e2858ad880132a04570400395ae000c5728ae308ea002456984b70085)))) (q (q (ReplayFast.packedGroup 6 0x30413e80350e220b4c56c8601013a021419c8ad680a3000c024857715ba01441698095081d014600280030c922b643db8ad6809b000c0048adf077601e428880b500ee10cc2a081eb000a01242bb886908421ccc5af810909060edc1ee8484804f2b7c0f5857700e6264a002c003001207ac14d8069009a2b8c0028add004e2b6c0688ad6809b2b7c1dd854108660aec04680a5081a01e403783b4804f2b840028add15c611d42bb8a23066a022c0348003001207ac14d804915aa01341e283c703061c4446e80511166009a026c57715c611d4098402795b204041e483bb15c2203419a802707f62a9c307863b006a031c20f809906a2117403a804d14060a2431a868f04fe087c48f40758d36149411288c9026601bc110850f0221009e0cd87ff140a27dc01381f1038a1a32028c8a90005001600281eb0aee10245714005800a1544571400595c2012400181eb0116029c1e383c5030602a402883c900922b544cf8069000600240f5829b0aee00144058a85061a249c04e8619018a037401a80c30a4209141148075080200b456b40518e220f241dd80930aee01442bb8003078e0f140c181eb00922b5404580a715b22b840548711079228cc06e83fb0fca2a0a028c05115aa267c56c85e501be09fc152819700f5037e56a8ad914661f9454140dd8c1e150c29740c5954e150c37140a988ea2b8a053c8a90005022e00188a9000607ac2bb8ad90fca2b5c071804915aa2b642ec813d0272024c03480e5014e1b9c1fc8ae301a227f404580e50126012456a8ad90bb2029c57180d115b60cd42bb847511c2135c26980030dca052c08186e709f6076c0b880a900d20a6c32e866915be2a6c06e84c30cb216bc20087f7005a0dd4062849f015a13da045c6b90302056c53088150115029e001817115b205743a8818715c2152c56d865d15be2b8c07580e300922b5456c85d90006076c0bc857701ca024c1a5866915c2197456f80df02e207ac38787510a962b6c14d847501ba288c4598845014e16ba075ca231029039600181db02e2038c0248ad515b2176409b809315ba03ac0ae8751030e05e40a88ae10a960b1c56d865d03162b7c06f8ae308ea039441c89f11466144c0e181bd11661492075c04915aa024c57e40e58d061e4a071c00308ba012456a8577133e266456e831b066a21a420f8adf087a037656d804915aa2b642ec809315c2288c3fc880d13fa0564373815d0d3902a60f5857704122b5a049c00303d60a6c0248ad50aee0b0c0588a5915b101a6001806911522b62034c04915aa01a40018577016209b432981db15ad01a65708003012622a456c405b80120234219829b125a033402d80688127038c04980a901b9038e1dd838d15c503762bb81eb15c6101a054c47515c5024e56b800303d601240ed8577078a0f241e380e315c611d40a68adf01be2b5432987e501ba2b6c049846702ce2b7427d80a881c70f2456b800315be037c1fd864115c611d445940dd95be25fc49780d30b02185407140d391662212058c2c30fce103a024c00300120a6c0f580b100922b7c03c8541086602341f7806d018203f456b404980922b644e48ad6809302c4024808103fd01260f5857701622b8c024847f080d01262bb80b115c2012406981eb0fca105c57180ab0a8603744068a2301b6146c56e810b08aa17e41488029066e0cc43b781d081bb07ac2bb80f0809315dc57180b115b60374566804881bb034c0f585770fca02c456d810b15ba169c5708a33177e0a6c55b893e81a7034c56b40d58aee14fc21d82a281a715dc0b88b7081630f141e380b106722b5a058c57716e1029e2ec8661039a160414e8525080206f401689090ea2099a04dc15d0b2d02563bd8ad881232b6c6fd83bd003e1cb2045c40d15bd01fe57581ab00fe1282041cae115b62034148403f95ae0aa4019803f11e501f62e5830e80f72b5c1548adb007213642de80a101d60692023cce9008e2b5a03ccadf086608fa039c55115c5019e180839a80c32b5456c85d902aa1ae202ccad914660ebc02c405595b21c640a1836909720d5a024c811015e11f4203403d80c215fc0d94009801215dc572400980922b9403383bb15be002402a8ad7078a0a7c1e38c1f15aa058401e8ae11446203403988850f7211fc2c083b3034d01ce5708ae500ce0eec56f8ad7078a0a7c1e38c1f15aa0154024810115c600240b08339079200f43108ad9009a2d9409986eb03fa220c039803d15ca019c1dd8adf15ae0f1414f83c7183e2b5402a804902022b8c19c8b65026607f44418a9b03f20a4c160814100f2188456c871908ba01ec571855109d611d426786e30aae03e41d9837308020dd43fb407b80922b9403383bb15be2b844068ae30012015456b83c5053e0f1c60f8ad502c20ce41e480790c422b645b281330dd607f455984010a360a0c01687f70f920ec431d8053121a19f2039c1f7083d013656f880d0e3226cc4d88581156607340c285d30245012656b829f15b610dc572806707762b7c01c8091007a2b8c068805500920c7c00483c5078e307c56a81610672398c1e480790c422b6438c8ae11dba01cc746841f009a01ec09f8139083e2b8456d8ae30aa20a7c60f8ad506722b6423f8ba10b020a0c2ef840317ee163c0a3897909f6127c25683630bcd01ee07a807b01ba) (q (ReplayFast.packedGroup 6 0xf1c56b83c5067200ec00289f9065a005c5528aad0aee000c012804915aa040400481eb0fca2b8406d8add10d200a451180b10536150c53c8047005a233c2ea80530d721b9c107804d0266067c13185b1117e04542d686cd0632278a026cad7035601ac3a9839d0ba100d631d8aa7005a00d447c8400808f0f1c56b83c506722b8c0f584010ede04bc4b2404381722d9c055403b800a000c0f585770fca2b8406d8add15c62b5c012803b0baa051444280d308022d7c517403b93f20cb45718ad7000607ac2bb87e500922b540588ae1004a163c2a88053110a28bc4678543078e132a014c0251736234c46b83c915ae2b8440680051446005c0248ad50202000c00481eb0aee1f945718ef101e202ac72685430a7e14ec76e803b0ca61f2433281cd18c604d429b858115ba0cb43ff8c15098216bc54d802911562b340de859508a637e40ec8043004a2b844068a23000607ac2bb87e500922b540588017026e176425185930bde027405e809b0c49010e021819904fe0c4425d807d0c55010e00180091a66012463b82c504be33a405984c700161c9400b8ae1000a04d47088ad7004a2b540808e8d03d615dc3f286271cc632340f786df0f1a10e431e800f09261edc67c403b800600242bb83c9004a07ac055853f0a8603c45cd88d715c220340028a23002e012456a81010fca02c414d8043008e15dc024800303d6009400b8ae1079202ac2a188d311ae2b5c4068a2315aa0484141884b125e073c0c2803b0bfa11fc3b787ff09821e843b8819314c210f435b404787e6160437480db09822b7441085af086e16540478225008e176425186b8808f002456a8047065a22ac279827f09761a1c187831108ca173a023cadd15aa1a5450c86d50d0e28b411d830f04fe173427982cf132206e40ea88cc80870f240558543093617f201fc8f906720ccc44187f6806f203423f8387006b203423f849b0ffe04cc1fd82210c1e14544104033804a235c2bb8003002e012456a810110d218d41428ae101620624323813115ae0f1447c8339110609d43fb8057163d006646780530031009e48f891d045a0c4c2d285e880470f244688820803b10dc00e4017802e2b8200cc66f0cf61ae200bcad70006002414d81eb0aee0dac0248c7705a633e4674818f002e009c7268d711a660b1412f8343098e2f24073800515b21f9420782c3004a2b543138033003215dc024800303d60b4c20782c3002e2b5c14d836b0066009401a8711106a288c2a780d515b610dc18f882106aa109c1ab88d1021e008c047808101460ce2011c003001209a421b81eb053603344e280ad1701006600c8139026e178c445826d0086193c32a865105d23a344108581086e07a46fc82e10be2384476e863d1cc6226c77881be803315dc00181eb15ae0a6c1b58ae3003211fc2034019800a000c00481eb0aee0b4c56c87e5006e3bc457180251cc6012420782c3002e2b5c14d836b006600d431380271c9a35c46998c77058a097c1a184c71792039c5508a331c221e3421c801911a202ac2a188851665006656d8dfb086e0c7c15583bd084e043c22785770092000c00481eb000a0094169840f0586005c56b829b06d600d401388d1086a2b5432a862718ee33e4674818f1c9a35c469982c504be0d0c2638bc901563b7429d81d9004614cc0218018806f000c0048577081e2b5c14d81eb121e0dac024800505a60b0c00b8033104210dc56d8025017e2b5456c892f007e08946998d7118ee0d0c3f282c504be131c5e480271c9a33e4674818f1cc63a3476e862701ce37e415784390c7a00dc56d892f1bf2189c4cf88ab1c220cb444186d1050a07cc77886710d02160419d80d9001e1cbc6878042806f203401a871102de00dc01280030012012416981eb05362b5c00b8ad515b224bc2bb836b081e1c4433886810d9e12bc2c0809d044a07cc19c8231097a11ec57140378d3a08bc0f98ae3008e00dc055404795c602ac3b7854301a616ac260403f88fe26cc2c0852d07e618542ed403395aa2b744cf8032806b130c4b6845b104200ce56c87e515aa2b7451985e50b4e017c3c94017800607ac2bb8017078a0f1c2fb8ad6803b267c5ed8056802f2b840198adb004e000c0f5857705a62b643f280251446005c57180ab0a8604c456d884712d211fc3a089590105005e0018009009200140128d7105a6009c7268c63006637e47468d3318ee33a400e8edd18ee0b1412f8343098e2f2407382af0c4e398c21c863d19f22b5421f884314162b8c7788016803b33e4674818f06862b646998505008d005e427859b039600f426481df0402007428c8017111900ce00181eb0aee103c388829b086e00d4213810f15ae082c1dc82ab006602b4070803f01562b8a01fc087007214ec10c8aef09b6068401f81d301ee09f4176835e806b000c21b8711064a2b5c019c0390ee20ce2013cae303d615dc0784025800600240f5829b15be0eec2a08433011a029403c83ef00da030413e8025019a00cc56b4025800601bc001800905362b7c05281eb0a820eec219808d07de01b403c80c104fa045c013804d006a012456a86bd08fe02d42888ae100d22adc32a805100ee009405d860102520274042898d06722b5a037cad90f6e2b5a034c04900062b7c21980090536023405281eb0a820eec1f7806d00f2) (ReplayFast.packedGroup 6 0x5656a8a330bca11b42c988f30d86012a009c0af04c1003e005800315b600e456b400d8aee012456a800300162b6c00e84370162005c006801301020f1c0f980af08060274334868b000e00e456b4007853603bc06140018aee012456a800300162b6c00e80170c7200040138ad6800315dc0248003004a2b8456a80b103d6002c56d8ae3001e14ec29f85410a86005c00e86390b0610dc00d800100162b6c00b80490aee2b54001801d0c72160c00d8025001202c40f58ae3001e14ec29f829b024a049c330876b097e1b3c31480d7100224cc2fd891300a62b7407d811d02361dbc18f863f066604b414340018b022b5c3db805915ba0c7c0dc800715b600e414d8001100a0ce400a81410ffe0e4c302400784f21bd40034027810210dc14d8ad500721e8406686bd11cd005600a811e803700940018577079223441f98acd053a2442003c0250092000c00b857715aa02c40058adb086e007401c801507f6003c2a085430c722b8414d891d09fe18ec2aa830505ea202c003827f054a006c0b5816f067224443b7840105d5006e0058adb000600e421b8ae1002e009414d80490aee28e400d81af036a052424f401b80b22b7418f835d06a601fc1ef401595aa176435f85ef0d9223ca007cef119d2000c0248577002e07ac56a800b15b62b8c05583c7003a18e40078e8d082a161c02984cb119e2b5a007c003001234cc0248c77058a097c05984c70aee001400b802515c207ac56a800b15b62b8c05583c7078a03c47268639003a10dc6fd86271cc60a6c2828a69131e11f43b78edd0aca02bc0178cf900b2063c56e8e11077a024421c863d001e1d140e5803d0992077c4278a0b10860d8455c8ad7068e0ce44678533009e014c5da86530bde1b0c479400f95ba3c1425984870912010400d400b80922b5400b8ae1001626c44d981cd15c6000c00481eb08fe15dc0db802915ae009408080b105361edc459898f080e23e453d853f078a0f1c200888303720ce401f8283005a00ac54d8141002a014c2c0863f0d7218d40198629013e19f42ad80cb08ba267c089806704f9002e0028003001207ac2bb87e5002e00d43e4864b14622b845118a1100922b543308ab301b62b74211865318c61f04012810110d239347088ef1005234cc63b82c504be33a405984c715ae3a3440686271cc6002c76e80370a0a1edc5348cf9008604dc304862f125607bc1a383cd0f1a10e431e800f004a15dc0248ad518ee000c00481eb000a005c5708ad719d200a477880350f821f9406d87c9144628443308ab3006e29a43db8cf9008624ac3178edd0c96203414d81330a2e088412b808f154e193401d400f84e22a7c0cf804502fa351c0138d0f03ea00746fc800e8087063c2828edd0ca6318c08087e501b62b744348e4d1c2234cc162825f0166131c74686271cc6002c3098217176a14cc1a383cd0f1a10e431e8745008e1ba428b82510232033c18a88431416213c0214047858a097c05984c7031e14cc1a3865318c604047468a230c4e398c54f819f008a1bcc1cf8d47019e171410e40379dba00145708a23000607ac2bb87e5002e00d43e4804915aa036c56e81290ca6318c01281011de22b8c0148ce915ae20342a1853f0a762a743ff84c1073e000c0048d33009231dc0f78add0aee2a6c4348e4d1c220b1412f80b3098e3a3457080250c4e398c002800b03d60a6c28287b7037223c41a38cf903b20f343c680cf08720c5431e88431416213c2cd80370087077c0e3803d099100de7828613026e03fa01ac1eb0aee2b8c02180350a86011c055403580860014001800903d615dc3f280350c9628b45188ae101b62b745118017004a012456a810115c600a456b880d01620a6c54e87ff009a014c2ec803707f6183c41083c5078e00fa026c5770006009400b804915aa04044348ae1101a00240f5829b0d7201344068a2312fa1a4c28088fb07f61104251404d82be183c553882104420f141e384010a2a0ce40f040439dba001400181eb0aee1f9401a864b145a28c457080db15ba04a4012801700922b54080886900522b5c4068a2301620a6c01688cf0baa014c35c803b0c76010c3ff897d07f6018c251403b809231dc6748cf9000a28b451885770006009400b8ad502022b744348e4d1c223bc40048d33058a097c05984c715ae3a3457086271cc6002c2a18a7d14f201c456088bf073a318c11383cd0f1a10e402640358aee000c0128017000a012456a8101001207ac3f28ae101b62b744348e4d1c223bc40148d3318ee0b1412f8ce90166131c56b8e8d144602c43138e6300160a6c5568aa5006a2864516803b066e00b446785d500a633e435c80710086150c53c8ac1117e0e746318227079a1e3421c8edd009900ee2bb800303d6009400b800500922b540808ae1144620340148ae30fca036c56e8869006a00ec1e38ad7078a0ce4200876f03c1013631e8745039600f426481df109e282c4218315092629a45da4043901a18ec4948927110a045201dc8210b5e02ac21b8543052100d6002800303d615dc3f28ae101b62b745718ad7004a203400b804915aa0404058829b13f200d42ec806300c21ae42ea81450da610042d740358076005c0028577000600940248ad5020200240f587e515c2036c56e886915c600a456b880d14460a6c1fd8043006a))) (q (q (ReplayFast.packedGroup 5 0x540128ae100922b54003862f002609fc40583fb0002027457180bd0aa218d4007800d0006002c56d8437000a07ac2bb87e50162005c14d831f004603c400c863b1c2222cc0bd8a33075e0e9c23e847b0b46107c13d837f1319006673180250c4e002c6fd800315b6007c0248c77058a0024699825f00020c8c2828d47000e027457180bd0686207c1a382af15aa18bc009844d157206c42bb843700460c7c570827f10160fec47f8ef1001e003400281eb0fca02c414d80f11dba393431d836104b6150c459884309961d041d28745039600f426481df109e282c746894b0a8a023c56b80191225005656e8e0f115a28cc1d78a891572215c72681b117863b7412d40138002001c04e8ae3017a002c56d800303d615dc3f2801700922b540108add063e2b5c571800d03d615dc00982830ede23e41994013802a012456a80070c6a2b8400b80050b0226fc55b8012802b00540008007013a2b8c05e804915aa18d4006800303d615dc3f28017004a27d40098a29053a1bcc103890900a6233c3c840158002001c04e8ae3017a012456a8635001a002c56d8005000607ac2bb87e501622b842c780530bbe233c2c0876f154223e429a401380162b6c00182ab00022b8c0dc8007013a02f42a8800f086e07ac2bb87e5002e00940248ad5083e2b340a983c50026014c1b3835709b6081c23480c91211004e006833915c6003c0058adb131a052447c4011865a0c7c4564007801e15dc0248ad50006002c56d801d086e005c14d8011106a2b5c009832b000e05bc043803080272b5c571800d0aee07ac3b788f906650046571800d0aee07ac01480250026249c495800b15b6003400b80490aee2b54001801d001e10dc0f587e501622b8414d80110656001c2b2808d010e0054726861315ba3844013801a80531dbc19988f915ad009e73180250c4e002c56d83bd009231dc1628003001234cc12f8001064614146a38343103e0d1c6fd8ab906c2210c04884391de2001400b8ad50cd23a3450583d90e8a3b7442781df038e00f4264401b8cfa014c4678ad680272b8c2a8800b15b6003400b80490aee2b54001801d0b06006c0078437000a07ac3f280b115c2009414d891f002600442b280290fca2b6c195802715aa10dc003808d011e151434288f30d9609642c1829b005619a43e48661083e26fc2c080550422217c50b8861146228b423185b109da0c4a015c67d00a6233c56b402995ba125c00a401380162b6c0068017009215dc56a8003003a160c00d891f060a2b8c007829b020a1dbc459863b05ea004c47c8ad6804f106402988cf15ad001e21b829b15aa244c0038653095d) (ReplayFast.packedGroup 3 0x2b5c0008007013a2b8c05e8551001a15dc0248ad5003a07ac3f280b1002e009413d816b02de02243b78535072a17f44598096802b28e40a08389058201744c380f700ca021c29d80e90199004e050827b0a4500160008007013a2b8c05e804915aa18d4317800f0aee000c0058adb003a10dc00281eb0fca02c457080170536004c09c813d0bb2120452f80c311e6184c0468a611c9a1ae43e486650b0216a456e8e11004d004e0058dfb00062b6c00f804918ee0b140048d3304be000419185051a8e001c04e8ae3017a0d0c40f8347055e3bc456a86350c5e15dc00e800501622b8401286271cc6005c47f8013089a)) (q (ReplayFast.packedGroup 2 0x2b643db8ad68003005c00181eb0536012456a85770162002c56d8437003a00040078007013a18bc31a8ae30aa202f400288350026004405b80090a82016a004c00300120a6c0f580170002003c5718551000a20d40098ad701aa002c56d84370aee0d5c05b80150016001441a800f00062b6c21b80b706ae) (ReplayFast.packedGroup 0 0x57280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40840008000000000100000000000000000100840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40840008000000000100000000000000000100840000008a0000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40840008000000000100000000000000000100840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 172, 215, 230, 235, 242] 0x40840008000000000100000000000000000100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
