import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c638a7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd55a3246)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ae0e264)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf0dda256)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb5d64234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13a844)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21d439855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3545a895)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x114e22442)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x4f01e)) (.fork (leaf 0x15a2444688b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x101153) (leaf 0xff5f725e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc658523e)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13365f4bc)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23a4728c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdc5b124a)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x110619268)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14624c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf8dea25a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x11d88a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23d4798b5)) (.fork (leaf 0xee19c2b837) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a8d3)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11be3026e)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12620c09803)) (.fork (leaf 0x1a224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1318b2)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcdd94242)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13866927e)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee39c53867)) (.fork (leaf 0x1da1b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd8daa248)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x13225c4a889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10d613424)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1181f7)) (.fork (leaf 0x1021f43a83d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf4de2258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb9d6c236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b846)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xe65c5250)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2dc578a7)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xce19431843) (leaf 0x117e2826c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1025fd260)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc9d8c240)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13f8ce)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1e61ec3a873) (leaf 0x145e84506))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf61cc35863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13583a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc70881)) (.fork (leaf 0x1922a444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfbdf03de)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc2d7e23c)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xed5d3254)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11fe38270)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2644a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1328b4)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd1d9c244)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13ae6e4da)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce38c63867)) (.fork (leaf 0xda1ac2682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x102145) (leaf 0x124818)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x16e27c4b817) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10c611266)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12c828)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb7d68236)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125643484)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21d432855) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe45c124e)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be36c4f89b)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1368bc)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5d03a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1005f93f0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc7d8830e)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1346614c0)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 2 2 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1bc2782f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdd5b3364)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4d893) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11161b268)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfadee25c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xc0d7a2f2)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12d653278)) (leaf 0x10f1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xeb5cf252)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11de34270)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1322240c809)) (.fork (leaf 0x340580a012223846010) (leaf 0x151872))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x106605262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x122814)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x139e6c280)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 39 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c728c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12589a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xea1942a845)) (.fork (leaf 0x1422644a889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10e615428)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x2022043e861) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12d8aa)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xbcd722e2)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe7dc8250)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17e2ec578ab)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1378be)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x640a813024043084)) (.fork (leaf 0x16224447889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1035ff260)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13766727e)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61ec39833) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe0dba24c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc4087f)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x85)) (.fork (leaf 0x15623c45883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12f82e)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc4581300)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13165b27a)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xeedd63aa)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x11a804)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x121e3c272)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x109e0c264)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x123816)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13be704de)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c53867)) (.fork (leaf 0x1da1b435865) (leaf 0x13e675282))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd5da4346)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x133836)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf1ddc256)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb6d66234)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x124e42274)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1d439855) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc024e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee35c5b897)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x115623444)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5a034)) (.fork (leaf 0x15e27c4888f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xffdf825e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc758723e)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x133e604be)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc3384f) (leaf 0x144681286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdcdb2362)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110e1a268)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12e82c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbfd782ee)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x12c651278)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc6d8d3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x138840)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x18620c21803)) (.fork (leaf 0x1a228448889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xced96242)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x140850)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21bc3582f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xba15426845)) (.fork (leaf 0x1722644b889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x10de14426)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf5de4258)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbbd702de)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x128649276)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba13425845) (leaf 0xe6dc638a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1622bc568ab)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x118e2a26c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x610a212422843084)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x102dfe260)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x102169) (leaf 0x136e6627e)) (leaf 0x10f1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 38 4 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c678af)) (.fork (leaf 0x1e61ec39863) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e440879)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023f460881)) (.fork (leaf 0x13623445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfcdf225c)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc357f2fc)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13065927a)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3945a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xee5d5254)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb2d5e2ba)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1398c2)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10960b264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd259d338)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 21 7 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1b43284d) (leaf 0x142854))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x114197) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10ce12422)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x112a23)) (.fork (leaf 0x104a07) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf3de0258)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb8d6a236)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x126645274)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ea1d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1288a0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17a2d4568a5)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11762726c)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x6a054)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1308b0)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x120810)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x134e624c2)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3945686d)) (.fork (leaf 0x1021c437851) (leaf 0x145683504))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdedb624c)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xda1ac32863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x111e1c268)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023fc7e881)) (.fork (leaf 0x15226444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11e80c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d84a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021e434839) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11ee36270)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19222424809)) (.fork (leaf 0x13625449883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x107607262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13a66d4d8)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 5 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c72869)) (.fork (leaf 0x1de1bc35867) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdbdb024a)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22644a889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1348b8)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf7de825a)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xbdd742e6)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x12a64d276)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc33857) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x129822)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c678c7)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11ae2e26e)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x103e00260)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x137e6827e)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1121ef)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe25bd24e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be33c4f88f)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x114621440)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x87)) (.fork (leaf 0x1962ac45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xfedf625e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11f80e)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x132e5e27c)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12b8a6)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb4d62234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x122e3e272)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x15a29416825)) (.fork (leaf 0x16e27c4c897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10a60d264)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd45a1246)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1418d2)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239c63867)) (.fork (leaf 0xda1ac3282d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd5da4246)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e27c4b893) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ae0e41a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x149862))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf15db256)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb6565234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13a8c4)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1d439865) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe35bf24e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17e2dc4f897)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11562326a)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5602c)) (.fork (leaf 0x13e2444788b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xff5f73ec)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc6d8623e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x133e6027c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 37 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a472869)) (.fork (leaf 0xde19c2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdc5b1360)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b22e44c889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x110619430)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c5d87b)) (.fork (leaf 0x18624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf95eb25a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xbf57723a)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12be50278)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe9dcc252)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc6b8d3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11c63126e)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x14620c11803)) (.fork (leaf 0x16228448889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x105603262)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xce595242)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1386694d0)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce31c53867)) (.fork (leaf 0xe21bc35867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd95ab248)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x20230440841)) (.fork (leaf 0x1422644b889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10de14266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf55e3258)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba56d236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b8c6)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xe65c5388)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c578a7)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11862926c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2102202402803004)) (.fork (leaf 0x15e27c4780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1025fd3f8)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13666527e)) (leaf 0x3c43a8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 38 3 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1e61ec3b873) (leaf 0x146685286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdfdb824c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1b62ec4d893) (leaf 0x63e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1358ba)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023fc60881)) (.fork (leaf 0x11e23445883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfc5f13e0)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc357f23c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12fe5827a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xeddd4254)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xb255d2b8)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x139842)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x420740c815)) (.fork (leaf 0x1aa2644a893) (leaf 0x152874))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x108e0a264)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd1d9c336)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce38c53867)) (.fork (leaf 0x1da1b43584d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xae12423843) (leaf 0x124898)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10ce12266)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x102a03) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12c8a8)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb8569236)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125e44274)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1d432855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x128820)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c5d89b)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x10218428821) (leaf 0x116e2626c)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x6704e)) (.fork (leaf 0x15e27c4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x130830)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc8589310)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x134e6227c)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 19 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x108a0f) (leaf 0x145683286))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12689c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11161b434)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfb5ef25c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc157b2f4)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12de54278)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021e43a839) (leaf 0x14785e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12a824)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11e635270)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x15222414809)) (.fork (leaf 0x12e25449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x106e06262)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x122894)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13a66d280)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c728a9)) (.fork (leaf 0xde1ac3382f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdb5af24a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbe15c27847)) (.fork (leaf 0x1722644a889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x134838)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x107151) (leaf 0xf75e725a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xbd5732e4)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x129e4c276)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe7dc838e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8c5)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11a62d26e)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1035ff3fc)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x1376674cc)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 20 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1e61cc31833) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2bc4f88f)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11462126a)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x7)) (.fork (leaf 0x15626c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfe5f525e)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc4d82302)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13e8cc)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12b826)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb4561234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12263d272)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xda19416825)) (.fork (leaf 0x13e2644b893) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x109e0c416)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x123896)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141852)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1b43584d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xd65a5348)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1338b6)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf25dd256)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11b806)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x125643274)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63dc798e3)) (.fork (leaf 0xea1cc32855) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe3dc037e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x17e2ec4f89b)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13683c)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x5b036)) (.fork (leaf 0x19e27c4888f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xffdf83ee)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc758730c)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13466127c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239454869)) (.fork (leaf 0x1de1bc3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdd5b324a)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x17627c4d893) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x110e1a432)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x13224444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12e8ac)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc05792f0)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12ce52278)) (leaf 0x3b83f0700dd1a83304e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x106a0b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xeadce252)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728e3)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1388c0)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12222408809)) (.fork (leaf 0x1a22c448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xcf597242)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x1408d0)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 5 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1bc35867) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12581a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xda19426845)) (.fork (leaf 0x1b22644b889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10e615266)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12d82a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbc5712e0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe75c738c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17a2ec568ab)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13783e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2402803004003004)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x102dfe3fa)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x104169) (leaf 0x136e664ca)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61ec39853) (leaf 0x144858))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023f44087d)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x113e2026a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x5)) (.fork (leaf 0x19623445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xfcdf23e2)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc3d802fe)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x130e5a27a)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3545a875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee5d53a8)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb355f2bc)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12163b272)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10960b414)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd2d9e33a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13be70280)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 21 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee39c63867)) (.fork (leaf 0xda1942682d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd85a9248)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf61cc1d833)) (.fork (leaf 0x117197) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10d613266)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1161f7)) (.fork (leaf 0x10617b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf45e1258)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb956b236)) (leaf 0x1161a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126e46274)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe5dc4250)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394568a5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11762744c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x72064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x101dfc260)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x120890)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13f84e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021c436869) (leaf 0x145e84286))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdf5b724c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc78881)) (.fork (leaf 0x19226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfbdf025c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x11e88c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13d8ca)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xecdd2254)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xb155b2b4)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11f637270)) (leaf 0x1141d9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x132834)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13ae6e280)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdbdb035e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1722844c889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10fe18268)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf85e925a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11d80a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c678cb)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11b62f26e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x11620c05803)) (.fork (leaf 0x16224446889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x103e003fe)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xcd593242)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x137e684ce)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x114a27)) (.fork (leaf 0xf21d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1de33c5788f)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x114e2226a)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x4e01c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xfedf63ea)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f88e)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13365f27c)) (leaf 0x2023846e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf05d9256)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb5563234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12363f272)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde19c17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10a60d418)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd4da2246)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13d673282)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c3675a8b7a9e173ad45bc4f099d6a2dda6f4cde915293c1e6f48a929e0b37a45484f039bd22a3a780cde915193a7674e8a869dff3a745424efd9d3a2a0a77dce9d15013be674e8a7e9d433a845344ef79d42299a77acea114c93bce7508a629de33a845304eef9d3e284a776ce9f14213bae74f8a0e9dd33a7c5064ee79d5627c2752cea513c13b9675289de9d4f3a9c4e94e9b9d4e2742757c9c31d5e3a6c4da4ee39d5e26c2770c8bd0d6d3b7e45e86b49dbb22f42c44edb917a142a76cc8b7040d3b5e45d80f49dab22dc06d4ed3916e0362768c2050d4a233a767c79512be1e62766c23507f13b2e38a87af0f253b262fa893f0be53b1e297889f0cc93b1645f803701393b0e15a8e6c9d8315f42f94ebf9196106410d82769d7b17dc2b685da9d773a1433886490d1d3ae62a7855111b9360e6c18e6c9d6f39dc27a870d09dd3ad65b98e7b16e93ace535857514d93a5e02d80549d23096c6a882629d27142403588c69d43297473c8a5e9d3b29ec53e8e998b0e03cc4634e9594d623f45364ea3952e2a64754c11d0b52230a6f4ca891d022a2a758ceb114762922758ceb11bd23a7c50a8ead140e3aa44fb8ea513ce3a8c74a8e991d3a3a847498e911a6234bc4bb4e919d222612749ce9313253a86750899c9d3b3a744d54e999d3226ea74ace9513953a8e75189d89bd33a7c7568eab1d4a3a9c5138a291432284c5018a0513f627cc4f089d31bd23a6c74b89b3136a26bc4d18deb134137a64e18de9137d3ac65158a389d5f3abc4cf8e7513413abe74b89a29bd314ec4604e9f941239fc5054ead9d563aa44fa4eab9d563ab474f8e9b1d2e27144e389bf136626d44d789a31bd22682756cea713a93aae75289e29d533aa47538ea313ad3aa675289e49d4f273473e89ce9d4b276c73b89dc9d473a5474f89c89d2b3a6474a89b89d333a7474c89a89d3b3a8474e899a9d433a847518d2f1a5a25d2751ce9113053a8674989909d3f3a5474d89b69d2b3a6474a89a69d333a7474c89989d3b3a7474f8d2d1a5625ca74fce9113013a76749898e9d373a5474b89a49d2b3a6474a89969d333a6474d8d2b1a5225c274dce9112fd3a66749898c9d2f3a544ca8e971d32349c692896c9d333a444bd4e979d26262274ace951d2e34a4693896e9d2f3a444be4e9593163a4e45d89869d2322dc4bc4e8f801224e40054e8d801224dc0054e8b801224d40054e89801224cc0054e87801224ac0054e858012244c0054e83800a23b40034e81800a23ac0034e7f800a23a40034e7d800a239c0034e7b800223940014e798002238c0014e77800223840014e758002237c0014e73917a22e446c4e71917622dc46b4e6f917222f446a4e6d916e22ec4694e6b801622d40044e69801622cc0044e67801622c40044e65801622bc0044e63801622b40044e61914e002a72fc89500153976449800a9cb7210c0054e599082002a72bc7c1001539563df800a9ca71b3c0034e518d9a001a727c6cb000d393636480069c971b1c0034e498d8a001a723c6c3000d391636080069c871afc0034e418d7a001a71fc699000538f634b80029c771a540014e398d26000a71bc691000538d6346800a9c67167c0034e318b3a001a717c59b000d38b62cc80069c57165c0034e298b2a001a713c593000d38962c880069c4715840014e218abe000a70fc523000d387629080069c37147c0034e198a3a001a70bc51b000d385628c80069c27145c0034e118a2a001a707c513000d383628880069c1713b40014e0989d6000a703c4e7000d381627280069c07138c0034e0189c2001a6ffc4df000d37f626e80069bf7136c0034df989b2001a6fbc4d7000d37d626a80069be712f40014df18976000a6f7c4b9000537b625b80029bd712d40014de98966000a6f3c007096200126f2c007095e00126f1c007095a00126f0c007095600126efc007095200126eec007094e00126edc003094a00026ecc003094600026ebc003094200026eac003093e00026e9c003093a00026e8c003093600026e7c0090932002a6e6c4950011372e24880089b9311b40044dc788d600226e2c4690011370e21780089b8310b40044dbf869600226dec349001136ee1a380089b730d140044db7845a00126dac22b000936ce11480049b63089c0024daf844a00126d6c223000936ae11080049b53087c0024da783de00026d2c1ed0001368e0f580009b4307a40044d9f83ce00226cec1e50011366e0f180089b33042c0024d97821200126cac1070009364e08280049b23040c0024d8f820200126c6c0ff0009362e07e80049b1303ec0024d8781f200126c2c0c90001360e06380009b0303140004d7f818600026bec0c1000135ee05f80009af302f40004d77817600026bac0b9000135ce03f80049ae301f40024d6f80f600126b6c079000935ae03b80049ad301d40024d6780e600126b2c0710009358e03780049ac301b40024d5f80a600026aec0510001356e02780009ab301340004d57809600126aac0490009354e02380049aa301140024d4f808600126a6c0410009352e0028023000d35260028021000d351e002801f000d3516002801d000d350e002801b000d35060028019000d34fe0008017000534f60008015000534ee0008013000534e60008011000534de000800f000534d6000800d0005) (ReplayFast.packedGroup 6 0x41ee1fb892107dd41e63a9874f11b941de46781fd077a0e3283ac4f920e722fc05288f1014141c623090569eb3231c2838f58a0df1a0446481dd118e1a144604eaf9192072c7dd4e9f9192072c0df8ead82da05ac7364eab8a0e14f2758c30f0eae2332776c27d11953bbe467835508020e2a804c42320113a8673a84be9d3b231c2bf863f0c6537a617e82f911b53a563cb89610f2541ae8358e951bd23a7477b8a791d423bbc7768eb11d563ab474f8a5914b628ac7578a17149627a404888be9d5f27c45028eaf143229344fd853711813abe5098a011422289451a8a3b14893bb67768a21145628ca777ca2b1dde28d45238eb114b53a5682d8aa2a0d72adc55a906b154a3a54553506b9dee29d477f8f071d4f416c5504ef79dee3a9c7528a4720d63bbc51b4ea794ae3a9451d8a429d4b41ac5158a32a0db3bac50e506b9dd63bb45114eeb9dd641ac8368ea51d4e41a4757506d9d4627ba835d04d13fd41a646089bf09a626f2833cb651d0a2d9a832cb9f1d062e82831cbad1fda2eba82fc8c118d63e746365061a0c2417c4678ccb105a3332830c8c319961044666505f99963f6c6664f879f0e33d48018cf29f0f3e1c4674ee79a263a3468a505d9a363a3c68e4eef9dda2894777904d1d5a280a776ceed20ba3a8c773505da09a2802751c9e9118a27ac7af88bea0b72a5c82d8a971d4623242d78a98a0b7230c54c812111a141665c9821d1721415e0bd88c6a0ab3d9c73786d10f25414e467834d1eb941464628867209f15cc307504d93f23a4c4fd504b97be2fcc5fa8be517ce2f644938bcea09339cc73f8e70a08f219c42c5045842a09140f850438d461ce2820c57d0be140fe4678e471c821faa81cce7b047240e281ec8cb0dda1b9c72384c71ce540ee3789030a07307dc0f85037918a15cc46288670cea185281ac615118940ce2b98614a0631bdc739502f919e394472487eea05b233c46586a30fea391c72886e4a057163c814c7bd0d75409e74c8e930c5605ea812c8c510d21842811ccb1078e32ca810c8c51c523894308501f8bde389c7038e729c3b233c3f8895b0fe5384e4608e131c3a14fa80ec72f1199406e30688c49c4f17ac71385eea0330a5c1478e70a02f1a0c2c085eaa02b231c0c1817b00ce39c40c7818911b5404e58d8b1d0ca22312808cc3718723eac3b488cca01f17ac2f78e991c4e3b72761c2b11d8540360c288c69d9b234420c8ecca0172304297867f0a79402610d83aaa00f230c08d8409026940162eb88c29d533aa42d788c8a00721d44624fff84c63a444678391071636d47ff500190ca1f1442d4fff9b2639c27fec865119d3fee1fe840711b53fe6335866f117e230c01a809e9fef03bc0bd4ff5877a0efc7384ff38106021c7364ff186de0db47364fef919609fc7ce88c09fdb234436a824b11953fae466873512b61cda707c8c10a82383c29e4fe99e2609727f3c73111993f96223835508793f8e3f688ce9fc332c440e8cb29fbf1d943b58e729fbb1e6c4a5879c9fb710144684fd9919e0efc06a838c9faf23441fb892307e13f5610983bd076a23fc1d74fd3918e03a40c8817c9e4b3c941f84fd19636065c58e4fcf9b1239c27b3c71f1ecd3e1e6798cf51f0e21ac4664fcd8be624ec2f84fcb88320fd27e4c75b0eb239ca7e3c27b11953ede3da8fb69f8b2b445724fc3919216943314fc191a20d8420c8fb29f7f1ce44664fbd88363eca7bfc87d1efd3eee0df88c89f7315a42b14fb78d0e3e627dac8d107de24b41f94fb387de23427d8ce0d1c2a150a7d7ccdf1d1233827d6c90d037d3eae61b830118713a4e74988c09f53302460f4fa798ee3a1c63c4fa199fe3e827d2c639118d3e8e3558e729f033e046844fa19f02341a7c7cf8f11993e7e40b881511b93e763dd834311953e6e2d185831ead3e6644d88aa9f2f21fc43c88dc9f2b1a0c33f86891efa231a7c9c543127615127c8c56f1ce53e3e16c891905b53e362fc85f29f1717e42fe88dc9f1332c41e08cb29f0f33cc2268cf49f0b20e41f74f838dda24fc3754f819a063a2c6824f7f910623727bec8c902ca3db27bdc5eb12aa17b27bcc8c30baa25542e94f7790f6220446e4f758d5a1b8a7b9c38d12320e3a7b8cb1b031a2c727b7c1c111913cfe79f88cc9edb06f44644f6b876224741d94f698cfe19727b3c71d1cdd3d960e388c89ec70d341fa4f61846e08c47364f5f80c213e44664f5d919e0e2c1c88d93077a39c279bc2411e6d3d6e20d841d0bd53d6646388890c613d5e73c85670ac53d5643488529ea7071c48781c09ea30bfc17d8e709e9f218443c8f489e9b19c433988dc9e971b9c4ae86ea9e9321644b288549e8f1f3c3e88e6e9e8b0d3c21e4f3d8ea23cf27a1c7a30f4223727a0c2bb057a39b279fce4b0e6a3cf63aa8e729e7717bc1b0841d07f13ce678d8f1f1e6f08ec7364f3580ba183a799c5830fa2158a798c5f512a617ba797c8c708b601a40bd4f2d8d4620643f74f2b8e061c1c7374f2985720adc7364f27918e061448081809e4b0d6c3e688ce9e470cbc45f4f218dd2232a725c8cd0e62392c39a4f1f917e3c6c1998e6d03ea096a78ec2ab054e39b278dc8bf0666016c04e4f198b0211644634f17917e0ccc030809c9e2b0abc1568e6c9e270a041438e709e23348c6994eb59d6a2dfa787ceb516f9)) (q (ReplayFast.packedGroup 6 0x2aba8dad1b51d4e3c1c77f8ef51dee29da8dacf03156546ce7818ab09e23343c7884f819a023e027c3ccf11f0d46c66778f86a16333b485851af99d642c27d7ccc91f5d417e6638faea0d333148344ee399863b8a74dcc691d353b966338ee49f4f31947d3905f18e13e9e7d38c7ca35b30ec8d5cc25235330448d3cbff234b2fa484dcbd320b3418c5de4ef3971e3bca77dcb8d1df53bf65c58efca0cb2e1c78250639e12418c8328b8520b22e52832d0651745418e8318bb09d6b2d5475a4f0f96a63c3a786cb511e19419e5a68f0a9e13468c78490671696426c5ad5067a0ce2da28d1cb3523432c7c8cfcb09233b2bcc8cdcae323332b3c778cabb1df3416c5544f0194a2413282dd06120b63c0477c8a6f149e3bc282dd05b1535418651e8ee7943628b2774c9af1dd141764d68ee89e233c4482e8ee71a31417682e8d209e233c448308ee71a2d418682e8d1e9f5f3ebc66e906119a53ebe7d78ce6a0d341a466d906119a141a67d78ce49dc73b8c66c9061199d3b8e7d78ce29d373a6c82f8c749d373e9c6404ee59dca417c6394ee59f4e31fa751cea320be31ba751cfa718f53bce7798ea320b22e72751d06517553bce8318bb89df73bec779905917353bce8328ba89df7418c5db4efd9dfa3bec82c8b989df741945d34efda0c62ed2782cf051dfa41645cb4efda0ca2e92782d06317653ad675a8f0521362d8a782d06716e13c3e7878f0521362d82782d06716dd3c367868f0521362d7a782d06716d93c2e7858f0521362d72782d06716d53c0e7818f051dea29cc77e4f03a0b62a7a826d04d1e063bec7798a70a09b416c54e4ee99dd241347518ee51d363b8c83451978aee23128cac037117d464e66a841d19ad46463e5856b21fd463e6308c5f231e317c19a8c60a31f1e944664f9d9f3a2302815c8bf006a027c04e825911e6406276ece991026087476e902b1dc138d646086790a8238d42f64d8391a2227c45088c907e60fe40978d82a12f39e409280eb0195404661b8c392022425a8c6ce7b0da21abc34d518b9192046c75751899cee13cc2775043919a1d7482150418bee41028c3c8c90cfe4242844c867119e21b443490890721461622b908aa08b39ec82251839cf20d4c06880caa303232444f9090a0ff219c83f4ffd83ea233476881f71ffa1cca7dcce791f7145fe73b806900a945f673d81f706a207c28bdce7700b60a8c02a4fb79cf2048c07680ca9d1f3a3c7db4f999d1e3e6275ecebd118545e611e823504863b2c465517790ce1f244294f339cf23cca83dd07b11a145d6179891d05e945ce6b68d6105e135c66b18d7105e145c63ca89490f3945be4628617128218526d7c8cf1b5e36d41c6516d8d0e3a3c41b87b911553ec67d888c09ee73dcc4674f9b8fa23e6a7c1cf83119545ae73f8080a2d318dc46351678c66231a8b2c6131189458e30888c4a2c3185c462515f8c6a231a8aec5dd1185456e16a88cca2b339ec34d4e899d1221128abc7ef119d45567458896a2a71b8c4654e8d9d1a124a8a8c0a1117d453e32f88c8a29b196c464514b9cfe14928a4c7371199451e39988cc9daf3a6476b51459cf607c276dce931db5450e39a88cca28339f4274513f9d0e1f0a7a5cf4b119544f637688caa2771bac46551398dca232a89bc6e7119544d61c588cea26739e4065513185a62332897c2d7119944b616e88cca2570b6c46651299d021682893ce7700a9449604d88bea247029445f5121813a22fa88fc09f117d447605188bea23739d401251199d0608ba88bc391119d44561c488cea2270e3446751118276230a887c1351185443609b88c2a21704e4461510987ee2342883c3f111a144161fa88d0a2070fcc46851019d323b7287fce790ac543f60bf88c6a1f7060446350f982fa231a87bc183118d43d613c88caa1e70fe446850f18fe2233a877c7f3119d43b62ec88c2a1d7174c46150e98bb6230a873c5d5118543963fa88cea1c73a3445450e184ee232a86fc6611191437630788c4a1b71fac46750d98386232286bc1c511913d4e7a988c8a1ab150c46050d39cee13ba868c53d1181433e2a288c0a19b14fc46050cb8cc62322864c5411181431e32c88c8a0db3a3c24b4ea587860f2446d4ef59dea3a9452a8a2b118228ec51f8a2f20da285c2988a189d4b28ec7524fc9986e3f2461c50c59192196c4ac865ea18704cc46150c1848a0924736500988c203c4804508d91a20fdc1fa88a3124a423285fcacb0bfe2b3285ec3591cd942ee7478477092d3b062fb8ec0a1733cc471385fb1ce542de3af876711b942d66aa8e70a16723441fb892507e941a683489c09d4b3a945214f879f0e33e2858cf8719ed3a8e75189eca09b41344fe50af8066355c12e50ad97ca0a245f350ab9636191458e50a991a2100c20e834d07ed429e61b87571871429624183f8a147096c6d7825ca1433fb41238794a13f181c0af8e73213b3a0c738509b96b241bc5ab509996522cac58d8b1d161e244458350978ec2237284ac631118d424e33f8658a12314bc32c508f8cd6196a846cfed0f25422e10d83b49d8b098c478825e9e473c8c45f808b1d89422610088cca10f231c230806720ad4216463818320ae0ecc6b28ff4a10723441b2841b20f54206431886111b941fe467886910da2334100838aa0fb3dfc46e886110ad) (q (ReplayFast.packedGroup 6 0x44846b88d4f1ce14c4e658882719654c468a88d4f22414c3e466805f05fe3e3a986cacb02a62b32985cc37061230e2984c8c31ce248940179110a60f231446181cf25b615b471790e8a60b32546525303918a233497d84f720494c06565860715994bfe5788af8a5fb3a64409821d25ed3f7e61b8fdf18714bee70f8e17228538667df8e191fcd4be610c83aaa5ef114c1dd83aea5eb05840b18e6ca5e7231431f92daa5e32b2c3028acca5df32847c491db195232e495c52b787764ada976cb1b0c962c72975c1cd0392236a974c56521fd4b9e44485071eb238a48af52bd91963e747a584c71181474e8e9921323aa315c8eb8ee525794b4631e92d0a5cb232c7ce913725c7134446052e19c26450a941c8c70c7e4a0a96fc573118540ce0e588c3039e40cc46252dd9ebe448296dc8c5039e072c81a856d11854b665268a4b015a02cc73852d7a1fe39ba716ce2d20694b567398f3d0d521d32969cea911854b4632188dca59f30bc62252cd9c0e37ec2fa52cb80ae449a964cc4518ad4b1e5c08ed117054b160948f6ca58710648794df59bfa37d486652c18d5244f295fd0e71bfe43a295ed1db19164ae495dcc99195232e2758ceb11ce14ae68f190691f0246bc7838fa11de94ade1dc88daa56b37ec70290cca567190473952b18b46169c73752af95f22c3a91cd23911a14a86468841b25414ab6320915ea55723043db88c10a0e134486852a9918e15ec31f9168a54f234408d92a591a2100c7eb529da53a2342951c50521a54a8646881291f654a7e46481c903ae3d4a94ec12908423eca94dc8c90392075486c5299919a39cc79e84f722914a5e0fb8e6ca52b39cc7288e4921b5400e43b900311994a4e86e8e1720694a4637e86f911b94a3e4678409118615cc41690eea4a73d2c9294fc38cd63f0a946c085011239b2945c41d22053b467688203119940c6818864b0c9e4a2a818c6490c9e1944325903111b94a2e37d8e72a51335bc6b5911ca50f102401a825aa50b15c441390daa50715fc8b452819d26434293fc66b24fb1694332527b917e00bc059911ea4f3397446e523d888e48f2888c8c3221e23ec88852779186428c912910ea4eb3a4c868527382263ef2938c41d0832454a937c12d025e3b0a936c6a321b549ae05b80b511b549a62da811b218d499e8638957229d49962d985b11cdd498e2da9106a4c3045c736525f9d264342878c8cf11ba3e7c41490f0a4bb1a7c3539158a4b720c42fe85eea4b3172c2e38e1ca03f454c89b8e43203d495e2d685ab1cdd49561a983511cd9494e0788461201244ec89b821d084e0eaa928c25d122e0982927c06721f949362b88e729c9b43bc7268fe2a49715c48b15249880248e291dc7c72475491e801844710ad425e0b09096a48b206440d8e72a31313ec8c4524386ce0d341b088cf2483219c429523f918e43dc47b900ca47b400c429523b8d42463291cd107120a43ca85ec357217948de749850505e148d60fa9144a46708648a25231805a4882917c1f9228948b633b8667229d48ae0e581d3229d48a60759132a44f0dac1b48e6ca44b052c0a78e70a44719dc3348ec6a4430804207825aa007400c22688ce9e4b1f147928401119d487e29390d2a43b09341278e6ca4371f243e58e6ea4331f243569158a42f1e9419a88cca42b1e9445f8409006a0972909cc45188e3eac6158c0d182d484646485a50cd6437a907c8c90b6614d4863520d880223441a68ecca4170eec22983b4a24722fc89188f5223d482620082352209481e23080ef0755481645f80ad2407017c8a852019926329a8ffcc9319453a8e6438c631d4547f661e8c4ea3f7469461651f9982630b28fbcc13184d416e5f58c009d2f2efc5ea5065977e2f6a833d06720c9466e5908b36a3472c8459e4f0ba3322c2a784caf516153c1657a8b109de33bc45724f019e022b0a8d0caab158541667808abca34f2aac55e51ada35646b462851aba35246ac61f51a9a34a46a461451a5a34a469c60a51a5a1364694601509ba0c6426c5f65063a0c641645eb5063a0c646847828f091711418e8318bc0a343468478591a3169d46868cf91a11671467e8ce919f164546768cc919d161946668cc919b15ed4666778919915cd3bc677c8ef115a53be67808ef9157d3c5673b8d3b1e2a3a5a780cf0120b62ab2847c1291192044c095908f118547d673b808300b6058c02a5049852e1bd437f828f2091427e3028159213d47ce46485b30cfe14ac32c51f18d16143a8f7c83f0b1947b644686b8a3d722942c551e9914a156a8f3c42b0535479621580dea363119c0b84f87891a0f5a773c48d0335418624583d4a09b122c1044ef79dee28fc826906114a53c0677b8f011dce290282fd05f1f0d3ebe7d791b0a3c7417c8d851e1995e32fa8efccad197d47766578cbca3b732b465e51d9991a327a8ebcc8d1939475662d8e9aa3a730d462551d19866312a8e7cc35189147366198c48a397302461051c99816307a8e3cbe117ed47165f18bf6a3872f8c5fc51c19de62f2a75acb431d6946fe5a28eb4a37b2c6459651bb962e2cb28dccb19165d46de5768b00a0d741ac56f4eeba0d62b7277bcef71dd6287a77bca1b14613c466868f109deb342c7884eff9a1a3442783cd0b1a2146d68da8ac69d4f46d4562506ba36a41ac5644f039e06) (ReplayFast.packedGroup 6 0x11ec23c88c9114622fca2c8d77288e4314a2488c3019a102401a88c5280a512c1f2841911963b3c90b945fa14642bc738545d988a32e462b8ca91dca516e9ee8c98a8b311ec46494590a5e2302a2cc8bf08f6232445190c5118a515e335866f1186045ca175455a3e62302a29c4212411514620d83aaa89f106c1d9544d8a6a14cc7375435919214d4a1a544b919244147f6823511964cbc4605449919216948c388c0a88f232429788c0a88b222442e544385e6246c178544181a2034c8ab543f8da24cba897c8cd225a23d4897531b83fe39c2a1dc8cd2876080498d88cea87b3a1c46e543b919a0ccc89654359baa3744a1a88c8a86750cc4675439919e21943e29432a76b4ed445f542f91861024a175437a6de39f4738520fa41e2322a1ac66b24ae4532a19d157129e4392a18ce7d060a39c2a17c035218550b60188fe9846a3fa2a15c86921b950a607191331b260ebaa13ce290be1509646782011ffd508e3589158a843219c42e541f9d961ebca0ec6d320a9506e1999286a83322fc01883332239505e19993f2a82b3aa48825413919219ac8625411806e3de27b4c5a51ed15026a0488c8a81f41bc8b4540d83a237a2907c67b241d502e3e2888510b9502633d9210a80f22fc335866f118600bc88f54058cd619bc887540381c6045c899540181aa0efc1c9519781ae465c46753ff8a6223029fecbcf17e22eec74b53fb8a524a8a6b4d1211ad2447a998c67926614fe614e808b067a4d929fbcacb159a05640af8e70a7eb080446753f38402100412d53f1a186363c88753ef918243244a190cea7db3a642c283aea7d7134486453e9853e086491a53e78cfe49fa9f2c82d046a440a8e9c48508f6214a9c2ca3b1ded4ae612c892104c14e7e46691311252456a997c7b30a5e1e4a7b4c52f1ed1464e7408e72a3c347848c9932ea3c3233c8c98cab23c24e7c95c518fa326463c9c28bf5180e2fbc8e952efa3264bba9f1d1932571417e8c9905ea3ab463c8ea4ea3a70a463c7514ee3a3263b8a7d3d18f1f4d46ce82e91b2a0cf4b1c8334efda58e3bf28cfd05d1dd2467c59e4efba58e3bea8e0d2c723813a9e82e8ea69e0741747814f019dd2417478051b5a0ba46d28d2cee9258e41748d28c26a0c741749638ee920c53c2e82e8ee91e15467682e8ee9233946a677492c720ba46a284dcee920ba4b1c84d8c00a0b33ba482e9058a7c33ba482e919f166d3bc682e8ee91de13be682e8ee91df13bde82e8ee91ded466682e8ee923322c428dbceeb236d47ee82e92c71dd247ea8f1d19323c53ebe8c98faea0d3464c83451d9a70a47628ebd38523ad3b968c78ee49d37463c62e8e9aa7bf4e1464453dda70a322a9edc0ef22654f66294871f0f254f5e09181271cd94f56466820106520a748ad5093a12623229e9cea91186046c46853d1825a04bc73653cfa20a241c87953cda1322bbc57c53cb8c9e192c73953c99186072c08d90c2a78f44744779150a78b1c443898e6ea787221c9a1c86526854016461915d129e40129e0c8cd053a3d447c753bf97ca41245f353bd805649429ddc8cb09a220d48a953b9a0de1a0c87d53b7850e00c413053b59ebe23129d9c239047e39b29d8c8c509ee193480d53af9192045475753ad919a0cac7c753ab918e118407890f8a75302ac0548ffaa74f1f1492290eea74b12042428798a747486c9c38e6ea743232409481d921ad4e7e65c8cbb1fc23284652539d8d4639ca9cdccb126de32ca9cccee920ba3be485f8fc4a72f102408d9395a20e24bc8815393a42e0cbc3cd53919192072c08d8f64a71f0a0c14288daa71b1b4c3d7879ea717130c2608ea0a71323442048113220941ae0ec8f64a707232c8568bf2a1c33e743d990e0a70f233c43286a11fc53bae82e8eeb270e2ae4759938320d54e1e753906a9d674c34552538591a2320c1b38c84a0bb29ac82e8a6b14da4e1475988c4a70b035c461505d919e465c5365193a3262342774cee9232a41729c1cf0323694e06294850321a54dfe08d841907f54df645f8087039600a4890537ba17e2a9a9bcc21b26ef10641d55375839e4b7c86e5373858e0b0c89053718076009c88d536f904e2094739536d86760c8a9b5cf9d0f620bda942d285119d4da629684cb1d414d9e01f88c10f66232a9b2c32b06454d8e46093618a5214b4737535f8052446a6fccdf91c06433286ad0d51bee4342956c8c709fa4ab29aece4f1c92451a9adc0270072446a9acc41b07f5492e462863f24953f6e7ed88cea6af085c8a253558bee15f42f653539c5217b29a8cff51ed54b2e03292caa69f10fc21e534d8a96152446e52e19c1a4b829a5c8c90396046c7b7534991a2046c2019106a68f17dc2bd85f4a68b17dc2bd8ec8a3a7301460e8c2f23a54d069a088c6a6871f1442a5341910e4a0a99fc41d226d4cf622c843ca677018c96553399c1a4cd499053379d320eca962c8c903b24b1299ace111c3643328b2c86922c94cce2fb8e72a66317e42f7532f9956478495c8f8919714cb634e91589c1b385470690cca657039c1df8f6aa653231432084f726414c9e46286710c7a45ba992c44b1d194c8e6158c40a64323148b1894d22c93bde5158ef6a63f1734828531d86fa0eca98dc86711894b7e0e592df11894c665e18bd8a62f2b2c3048acca62b140c7374d4fa2a2)))) (q (q (ReplayFast.packedGroup 6 0x55ce46587b3203d55c62228e8caadf22fc0179122aadb16048c8556b854a1c3c4665569919216c48c3556791a20d8488255659c9a38cc73954458e2a5112ab1c8d1069a55862019104aabf03c41db555d88ae118c42c555b86520a7419152bb90d21c1442a51c988423ed29c1cbc317be4e0c8e18c072392306c8e68c2f294a31148ed94bf25764f8a9c1cbdf270555663858f54aaaf230c01a93c8aaab429c61152ff9652426485592fea81f3dbc7d6940eaaa70f3c1e88e70aaa30d9c46854af899252baaa7d3cb1189553620584011c394b1646884090236441a9d0c8c9274223e496254b58da652d2aa5cacb0c162b32976d2ed118955265f286ff17cd551e5938aef1e1155166478c94aa8723442d2952724c543fe205840121b550de1e89436a92f4afca4b90e8a5574aac34188c09f871b4c2679152a813232433d940912963f0aa95c4c90dfe44e28cbd19711893cce799952b21fd550646284f521b954fe3549332aa7b35ac87e553b899217ec2f75539a42e4a1a9f3c89f27cd50de1e79436aa6f4ddc20c95359b1a0ed2a99cd93222d54c6a8e8fd6aa5f17ec26090ecaa5b2344204811b1fad54ae74c9376aa53374c6eb85a30ad2160496b55278812230a7dcc7cb1f7151460789450aa4b15b431f85f72251515619c9454a36b2d24a738b46a3b347648da9523158146d68da8ad8aa472b2c566890b157154865fe94f717f54b5e90d92d6aa3f259c7f1551da7a6498c464551b8a9a154c7395519919219ec2da90c69b6f36dc6d8912aaa2f08348a25515880207dc12d52c386c24b0aa89c5270a5639baa88c151029a236aa87cd3b1a6e489c22c80ef075d543646288692641542e2e485cf21b952a675694a922654c3655391a111862b5456b930d1572469aa84c8111941541e464808b03963eb2a82d06f25c617ba7d6c8c91f5a3dbaa81c8cd0f4a450aa80c8c7110e4a0c9599168a9ff4ffc7b38792a9fb32d46528c9529f752746208c43214e308c8fb54f989a62302a7bc2a50e162332a7ac32d11b54e764678865248a4e9ca1c856f273946e638591b8a9e71c543d88792a8d33e74a3451b990ca214a8ded1bd23722c6c58e8b13160e244458254f1919e219c7f154ef918a219c9494efd9dfa12144684efd913e3eea835c8c9025241aa9eece051bf6433a936c8cf0bfa17e42df85f71e8639cc410926ca4f3233c2b588671e923f8c8ab8e5b24f147568ea93dc9d373a6c9ee51d79d36475a786cf0d1df93a9e7538ad8a3b346d456d53dda7ba4762a76d3dd19353bce7d38c3d18a946b675192c71dd241748d64efb9df64b1c7798bcca9d73bec5e453df9df62f1a7d3cfa727bd3b9662c8ee4a9670234a5954e9884a20e446554e7a9ce074c45f54e7918619d44625295918a233c4618573105a4a4c87490351c0e38bc94a54b19bbe52c29abcd3d26ad4e9e9d388cea7474e8c467530783964c1a9fdc70109ea4feaa29d45311a150ee801943aa8070334a0154e58396073c96f90e8a9c7234441c834d21e54e5e9cb88d0a5cf4b9c46352e5867a4b9295ec33d257949ce93988d0a51f100494754e19f862322916d22d1191486638c9218a43f13d490f54df90ca1f144295209a4122342924c8d1047a4922852c41d21493cb679688ce9e2b34d478a546f86d251ba9f4c23b06c64fa2a6ec71727f5518637a90190dfe464a811ccb11966408ca304fc79f8e23229e7d3cf11a1536e0b1808d056a45fa81cc3510562086481c5267a4ce23226d5cdab1b6a0eb291dc7092475483690688d09db33b4476c51a1a3664682901d203117d53668e988d0a9af215ca6ac48511a1534e442885aa9a3233c4328e4ca99f21a442b54cd86c60d9473654cba6664012a64c8691e91531e7f89144a98b22147a454c391a23cdca60c401220d52fe62b8ee4a97b13442f554b1a962233a88dc03f223552ee45f802b22394d5e9139356a973465488e54b78cf6407aa5ac4cf203d52ce0478e6ca96349142b89156a95f17ec2f852e98af24ba2a56c165267952ae88e88f9224952a61ae835f1cd9529e0469126a94b47548eb54a3a91a524446d54a19df23bc47e2930d1571527e620949da7be314c7d3549b903e32ca999c5fb2665526639387291fc5525e7188e72a92b35246a392d9117d524e43890e2a5934b24772549197ca0a545f3548f8d424562a46cbe705262f92a45cbe5124e2f9a8fed1fd1d45522646884090b6a4412a43c8cb0f6652162689136a583232c3d792c0a90711fc45188c8a90323043d990d0a8ff457c4a89166a007400c462547d822a046473653c7a78e22faa3dd2b7015602c47fa54799b6639c2a3bc8c7160a42aca3acb0f164951ce20d83b1123a513a95dd3dd25754e0e82593829ee31ecc4604fd19fa23dc446d4dad875636b41d95471918a18fc990546f855a07d41189356a8db04bc69a82410056518aa35c02b04b542665959099160a2c3aa34c8cb046a3afaa33c8c510d213dc80d54658542116c7f24fc7a1ae23e47b64eed91963bb448d8fc69f273e4c46054639cda3fcc88d5461879a236a7fbc8c708c23fdaa25cb1b27962c72a24c8c30396443aa0ed41d0f25511e12f891504b935466a88d55224935de0ad815d11b5465e8cb85751185515619888daa87721a4a1d54599cf211ec46488a328b251547b35459886a) (ReplayFast.packedGroup 6 0x58ae61b8305187158a67e2937b294150c661b8c39261650c47ef5627919e377c6f18571274d439646786a321c958967238ea2ac4718143038e72a84f38bca1352198d424862b10c46508b2216a95ec6ff2579587e58d8b24ac3b39fc739561b90d223129a9ce2f26a546ae72592fb1ce54176228934e9dd330dc1818c38a58f134480b4ea391963c8449e913caa8b181488752ef8dea39ca6ddc1d71edd53d6a7a88db04c636ec1915383a3fa46d47d58c0cabef190431f92d10de639ca822cf29208946be8d78fa0a70b10fc22188daab7756ec9c25521aa4257dc9c151e1abee53b48f092ef2a89528657095bb29413e9ea908ae12b763e9a8d6d5212b762b848d651b5aa4256ec57091b51d464b1c774905d2356313ab0cd5f723c1463ea9095f7231d4e6657095bb2731403eafb92eea7c757dc9f1505baa42416a8cfd5bb15c2467a8e5d52123953ea6a908fa89e0356ec78051a5aa4256ec57091b523493c2eadd8ae11e154676add8ae1233946a6a908ae12b7646d48d45059ab7641629f0d5bb15c24f82778d5bb15c23bc277cd5bb1df13bdeadd8ef69f8b2b847e2519995c256ec8cc51b795c246da775cae11dd62bb458151fbaa422b84add91b523f53e06afb8f809f4357dc7d0502daa4230128f4cae115d539865708ae89cab548460352b38c7e4aca763c0d12265488e0709132a0170cbc943509ba9ce3eb2831cae12a4256ec831905b2bf2426ab08d5531cfe4dbab05ce9926f1566e01a91249d0b3a1446d52759da23b12b00d60124ea06ec0dc88d1083241ea7ebcf5111995806b0088d0ac27554c1d65275a4ea5804468545188c2514293ad3ff037206ec04588cb113e49d4b098fd72b361c2c466871f11a223043d9907b27d253a420d8ff31cf219fcb0584d12bc65842acdc8d11182232c3d981bb03724ffc9978ecf2b363fb4369907b25424e5c88394e91186102c33f95432c12134480592231d8e17bc7018e551c1e398499985590aba47a48f787a90f4e21949ce902d0f96486c281900e9faf020c043808b1fad585e26896119c1e407a7ebd3ff037206ec4689255298648342008e791fae5842b0ac45d1fa9584e0418087119e49540dd81b92c26530a8d1d1a31e19584e0418087119e49540dd81b927fe584c7eb840111a1584e0418087119e022c73c81bb241a49540dd81b927fe55e4b08c8c111961ecc4689109220e53a420d8fed265e19fc268871f1ece383cb0594b4a62b230c01a93149faf2304329865711a23f5c8849107119653a420d8fed0f661344aff560f90ce214a71dc91f04b149d693a88d0a62b230c06894b7881e430aab5d56b0e1644aa93ad2752c0206ec0dc907aac1b364491f5275918219fc049808b27fe53a420d841911961ecc268960921a2383c056927508c2231c281960b2c1a52da93ac8c10cfe106446587b327fe134493a8e0f21a2106ca7481b5035a069498a86570b4a16cc2d88e3b11863a642f6909f200d38ee82b85032bc639bc9388e3b265d4c564608419119613447ad8e992629583680b95e2ac17227c2d985b120a94c5646094e90836106446587b309a243447079275296a55cc82b86d12629582646087b327d5581e1a0906ca62b405c98a56058a06578ab01c8c701e248fab00c36506c63fcaaffce0f2ae557f607180cd226557ee2078258a99f1c2ca6755f9979e522c5e855f799f6118c67e5099962a4262afac81110163d22af9c447200648f44b588569c5b38cc71655f18c8a0654463522981a248a29e6c8c7160e2c4c9e65531aaa254c2af7c8c90902462aaf6cd531ce157ae0198287288d57a60198fe8abcf1e043b88fbeabcb516c65455e38da21b4c73755e1a32a096aaefcf431f7d51ae199946aa1cb233c40c90e49ddf233c1008eeea4c3047c93055dd9d2e576e8cd9066a7e72344200833327e600acae991f580d20a8c8fa55d99cda3fcc794917eabaf36346cc923eabab080413155d3a17a4f4488355d1a3ee47f2ae7c8cf103250caae6c2f511ee0bda927c45b249d572e58d8191163957260ca8aef163a2be4a3a55c7919212049d055c5a32e455aae1ca4d1496155c2aa88dcab83102c88155bf91a20d5423c9248ab7b4e14addca1727fe2862adccafb161e551aadbd3df17b956d603482ecab6749ec73855b1919a40744b09146ab5f1df43c590d0ab5b23442008355279d56ae08d95a98812440aad3d26b2191569646590491f0547c68f88890a9eb0c94a7a5193860a1d948c94d559aaa55ba98dd31b1ea239c47fa9118a2c3465c8b055a397ca40645f3504b97e6412c5f28be72a922f0c37a944b2b433c345928b3aab3f2f94aced46117cd566e9ff921706363b3aaccc29f1cd9565e176892905dd56567fa93ecab27034489a5591a2b635b4896558f8c0a17b2ac6c0ef23053e9e8da8fa720ba4b1c77491ab18a93c368da8f0ca35b46d48d65067a36a419a787d1b51e1d46fe8da91be9d6b46d475a5063a36a418a84dd1b52135562e4448850ab13086c7c15587919a21a47f35585919a39c47a881fb2255560e7fb8161118d55f64678e6d01a255f2ac0c4612aff019c1785193a32639c2abec8cf24aa3fd47b9557ba76a434aabcc40111a14cfe20c933eaaef55dc9e5863f247d55de73993cb0c8248fa6c3c20b228936266c48d87221555d646481d91ed9)) (q (ReplayFast.packedGroup 6 0x3dc43cd561f917e2344b0f8e9f1186402c77a82351196227c99788c09deb230c46888bf1d3e587c77a900b2a723f743d988c09deb234420c88caac474fc473854238d42508a805c23d20153a7eb0f88d111861024b6888c9023622fc01a9557289224bc46481cb006a046c204841d258a54b4120823b11963a7c75693fd1ea64ffc6ba906f028223043d984d12c12521c9c994811c1e454c70282591d26390c73994612c4602b42f691250af635ac463845921f9587eb0f892f11a13c1e7838ef49f8b3f14a2e561f91a2230cb688fed08124b144649263113e461c460545d9e1257728cdcbbb2cfe40b45f28be723363a5aa90cbdd23863ea4a9091a31e123f145658acd25e20564a2e560591825814a4055b588b656d2b4ed69d2c3d5b7e7d2894525515b76526951b14955b2e300860311b95a3e6df88daa3c32f3c5ec88cb23c25a3ca4e8be517ce310437a8c2b2d96305ab6dcef7234d5b665f991e8ad972f3c4658bbb2cfe55245f28be71e120a3cb6556c5ad8a305ab6bd36125555a3e5ee8bf31caa4734b4756d59182546c95984c721995b4e526926b14955526b3f902d2a923a5ca2595daad1f2f648f4967f185e5a3ab68c8d1117e230c1f2847b290611e446495392da2232c767852f11815b4620c88d0aa8f14cca2692652ad957266188c44ad3b2c1c463969d2b92551ab42d6851595459665894371965472e565962315993bee0569124a4db13142f750cb836a432a6ffc5c31bfe49b2a54cd3f1a7652a2a94cddb2a5151b669c8d3728d946fe8df8efa9d6b3ad477d51c1a37e470277fceb523813e067c08efe9e0f3e047834e559caa472a7afce55183947a672a8c1a9d4f3a9c8f451d9a3b247a2787cb411e1d398656b8e60a24f2314893917b1ebe45944664f3b88163ceaaecd2f52bb1574eae988d0a96b52d44655643ac862332848d0911191493e92788c6ab5756ac468552baa56232a961d2c311a13f0e7e188caa7cf14bc9f35633aaa2121488454b19bc652c2a34c7b328d13c360ec9504ab730d34089840326b1419eaa887d2ad031c34b4052e98b464ba2a01c36528053b568cb8ed49da7465c7694edf843a3b7ab63d6c720cd5ad65268a4b2d6a4b629f0d3e120cd359682b8d6521ed4b2661892c8ad875b0cadc519fa33e3c32809cb1b163a404cb1956cf9f8a3c12b66cf092d974f8c7e256c98f4a0ccc7f556c795de4f82b2bcf512cad59463ef9650ad5714147c94e85a6463b92774cee91d0a4042886d10b11de4432986d30d1cc1360685b914aa05b2fc481650cba7fe4a348658d812d555a9e23e96a6a62b230c0e5811526295b165e19696ad875adc5924ee1843a3b82b60cfd526115afe7898264ad7b03a473855c99f8a3a0cae493f6ad772eec5e18bd92a4252946588cb326260f44b2e5679949a292cb3c92d8ac334b843bb8e0eacbb308ca1893bf188a2fbca5f902d28b6305cb2e9618ad731e843d5879ca45304349144df78a06487a74ec9431d39380e7018df70bd95ade8558b06ad6b3a0ca8d4f5391923f1c7a980871d595ace58d903116395ac658d8b1d2c5f0644b17524da49a3872b4ecb07164a551cb4e944aad5f2c6c58e944b032a064484e56ad96362c740ca81911e25356e6ad9120ad57539c98a50918cfa4242b54d4ed19515a9e19e82332c955a965f286f917cd466e37a828f20ce4f8c82d919aad472eec4658bd1215a591ab50d2f1277d4bbe5f28be72a924bbab4fc6af27755a769808fc4ad371e8496853fd91923fcc757548ba05a522c9fe56999192022c757569797b259fab4acc3718725a4e181830711b552de4618035296d58967289624ad2302bca3d568f988a305ca5f8c2b1d36527c8f0568d967e3c3ab45c77725c15a2665895531965464e1849192ab7756ec8d354799aae51e2b43cad51cc14ece9d99232a6af0454ac64f619ec24d5ab42d09f159956d615c95b4ad07019c0c3568189ea4e029abcf2926ae39b2b3fcbef205959f64348852acf700d4a2456799d02546ab3bc817102a230433f84d12192383cb3aceb9248959ce13782731d895676592959c9aa335447385671a34e3f12b37cc37187258b418383031aed44661409118ab3b2f6459d8f0d1785463e31f9128aa432f748e18fa91776308c5e1952117b230dc61c918f0ed62f945ee91c31f522eec6118bc32a422f64985959d231d517661193bf28622fcc8e68e55294a306c8ed8c2f28b959b67e28afaacd71fa43f38fe6a0b73f147844fa1986e30e49859192a16342c47d055ddabba416ab34ce972b3e416ab33cbc517b1464e3b59192accb52745e18c4117b2598e615966197de40b460b565f898a17b29f1cacb159a4fdc73f9622a8bb51749f1565d992a596e615949eacb32cec78656579ce23c4c88c56559f8a2bec5875653842a4512b28c7e11f7d593e658961119654b0646586f5258159362b6916ea08b4114736564b85660cbc0458322ac9339bc282921eac8f3a5c82d56459c8a39047df5643918a13dc97d9320ac830cbc12d563f90d2214a827c8c510e6413ab1ecb1b2be22c726cdcf6d1b363eea8dad1b52352308c85391fcac773a647bd532d8d4e4cb2b1cd0411ce558de5f2929117cd58d67608e73098a42e280ece49203958ce32488dcac532ae482c9628ac63133c750562fabe239c2b16d30b1ce2) (q (ReplayFast.packedGroup 6 0x4fc4af6512fa9ee0bec89754b3919252cc97a9574a82b221c27e863aac9323144339162adbf5b7c4685081a1025922b90cecf0f3a1b44a2654938f46524a9bfc40926fd5c7e11a971f118a5c84aa89708ae432314b90889f084250548479208a82b14bc460513590ca44d2b83c1292e0d495e46380f120e144d690d8852ae3f5c7c4605533aa6644d2b8fd72106aa227c29788c5211e514ab90c8c1119e231443985730cd6227caa097212e3e16b42d59257278a45dab8fd721118a227c385963f2aa2231444f9721119e19ac385970322ee58fc3e595132e3e40244635721918a19ac46788730ae6550421097211d5216b42d5941527455c86462889f229a11ec1b0929ca82b102c9f2893128295c7e33e8664ae3b4afc7c8571b919e1a8cae7571990525bdab8bd21b10a54a06940917aae2b3ea48e65713a7ca4e8ab88c6df2c095c3e19e82b32de55c3627a904eadef233c2b7881b1c3943c646790f110de5bdaa11c7c728455c2e71290ec9c5f23142b690e91c5e45ba7c8c8cf248a43bc8728f90ae13227caac57078902440ab82c45f2c0d5c0e43490deae0343247079674ade32194b78544f81e2513ab7fc12909020fea6d4cdb11b515bf61e683c711b536a66d483acadf75274b318c40adf3044cab156f7919e50cc40b90f0aa3f547c87f56f58f66578c74a56f3a51a0cbc191556182265582b24d15511b93cae7959648a0d33304834549ba93632c27f1d38b1cdd43c646790f11056233c87888711fc5548622b9378ad1f576cb515675902a205cb3a55a9822656a2826d04d0581367657c9475a8ea5962a07c8291e8551e641690f2ad7700f41438eeca1c720ac87151e1867a0c8ab2ec35521e54536335914ca1bf215c4b58852a29b45344a390dea7674ecc736500fab7a403a8afc50722bd4c9644f94cea33710744684df19be2106c46853099a8635046a29308adcf2fcc72a5383abb642ac46251a5a34a4e0a825c8c51e1642acaed500fa3425a1ab3dd67b118537c63858df0adbf0d54a614f0fa31605ac0b696ee9fb31bc4afb5017919619ec460852f09a2405cb0295fe9dd330e41838ee8ac3737747ef56ef91a23cdc962547795f251dab76d6ed11a15a5e4658bd1215a5a5a6f8c8d11be25bbc46388c32c3e24bcb0d88c909025bb26f8cdf1117d53a67f693969be35bbc4638df12c3e586e44f88892c36215a6f8d61f1be25bbc46388892c36215a6f8c8a111a237c464888cf118623240e58b3329d23134b7790a7154e3c0c55c8ac1160a231c8ec8eeb2c3e1064497811b080633a44658bcf2c363f6444487af2dca33049a4934b20de2154ade91a71cc22bfc58991bd25fe5a348df8bbb285e090411d931527be3c3c7368bdd118a2bbc6068e7723865b7c57c8fa9277e51dc5f9965923d22f0c8e78bd9294a59fc60b8c31188a52fca2d900f0d663f0c7a34df1a9d25bbc46388c32c3e23444448865083224bc42a84091186234445088c71192232cb72934b20de046c8c587af10ca072c88392ab0eee50bc120823b232e35e47878e6d260639dc90d8df129695bbe45f88d12dde402c46156ef91a25bbc461904b07ca2284a9c841911963b3c29788c0a09722fc4688419179e232cb7788c9090231342428473166633041ec83e707ca3734b0f8ce918462a9c7818ab915822c1446391d91dd6230c0e595391d9e2eeca0d8035181a51249f8966f209646e43e587c926c22302825c8cf19223e244628aef2156533c57e91bb110e2c4c77f8ca116525a349ef8bdd23863ea48e694a523b6478c7c091af20d232e4654945b297e311461791e917e6412c9df8b0f25e25b9ab77c8c311a25bbc4648419082e104c497961f083a2a9c7818ab915823304b7693972b7a469c73088bf17762ccc4638b05154e3c0c8ec8aff16264bfcb4693df1dd646f477f8bcf17ba470c11d8c4d11861024464811b119633a461181cb006a51249f888c515de42ac57c8b0f28ee412cb2c8e5517862f648cd8f5f264a30bc60691d1242652fc74d965d118e42ac5828bcf11962eec5e18bd92336308c90994bf1d3600d45ee91c319d24f0c65091e12d7630dc985966f191e51e419c95faacbb233c64893152cba516c7f9857b0c7e403c443940ea64b230c464811b0812090411d803503964fc4a2495571fda0ccc12c8d571ea24c9443288cb118e3c3c7b888c10e56521c9259048a64b233c98a93251e6e3fcc151805b26960b7c0538d9d08925a3a787c0351192072c204918b1af23ce2971d2e329015bbe468961f0832232c6748aa71e062ae456088c319825bbc626889f117e56f48d38e611e1e227c45f88c323721f2c3e4944d1d9e54e47f6932f11813c3e4678c911f12586c429885712d632847878c0d28363fb499788c09e1f231c5828aa71e06476457f8b1325fe3bac8de8bbb2382230c5e788cb118a2bbc8558af928ee3c3c9ef9520addf5bbc45f56f1a436214ab77c8c320162342b76c23d25895bae11e95429e2313f47d24f819f023c42b74c45b1e5210f2b73d68715f15b969ff92aaa33f140c86856b791961acc3db93baa347468cb5b919eadc7134470756e1a76a4092a2ec4c71e953b966208ee4abff232c460867f0f6657faa83c8c90236541a7eec8010bd93bd6a758bdc9d3f310c77256df918e15ec31f96dea08b3fc48224f71a7fe) (ReplayFast.packedGroup 6 0x230c204825d006a22fabe6c83522a55f1ebcd93beaf931acc3d788350ddd507e46892172f8a1b4c35987af099e20d475091530dde465411a82892d22494495c840b08123b4446196d111895f2ebe5941f0f8a233c26797c8af97507c4428715099e5f2446794211189507e46885b3119204c46e997c51ba2507c24087af0d665f2c90b97c7110a1c54be696ed2f7a5a6445f57cd9ba2375495888c2af8f5f1c46857cb847a2342be4d7c50da623448bc92170d661ebc20088352d23454c3778ea105125a42b68d6d1119d5f1e24086d32aa21f1479288cf026210049e784cf106a3f0c1378ea1117e00dc92857c59baa374c9b088c0af8722144285549acfe552437a8be4af8352747d58c40af7f232497a93a0af7b10ec42857bb9be24422bdcc8d106ca3ecabdbc8c9113e4cbcab48f66a0db11d48365231848248c2836c33f20d94d7e01f935eaf6b230c06a814b22195ece9ad8e6caf634f14b1f57af89e213ec86954a18436481ab14d5bd2c514e669cc94a111855eb610d97989faf351c6a094f70e163f5ca2157ab882e4adaa81d5031da2096abd4c8cd1bba378c79e8705228d5e9e6f28de32dba2302af0c2352bc13f969338fe49d4f3a9c56591d91e062a9c552890915995e96464889f091152a6231888aa333233438782beabbf577c466571dae3a230a8d1d1a311895c3e119970ea7673b0c9d94ef19de246629ebcd3927ad44be385912ea49f3bc49274e2f9c5e230ab25c47d2c955da6bb488ceae835d044685561aac22342b7cc41b2df15c1eb8388d0a29b453446455a9ab522342b5dd6bb11953dc60458f709a6f34dca5457a3a33620eabd0c85912c6214aa3fd47f118d5e7e15c816d01064b2a9c0c71f27015d3eba788d09d633ac461b5485a90a232abcecd451a824fdabcdcd4b1a8e4fdabccc46105dd5e5e74c81450be1369e11e88d09b4b36946d383aaaf2b00dc890551188be1154a88579391a23ecc48190f2af233b440fa88cd1fce21cc462578f88023a42bc6c401279d5e2e1448e88ace3234420095d29f7b234442995511f79534e3e294d2aeab0c34baa4fc99d023f22b14d6292ce15e264b48850af0f43547395785a7a23ecabc1cfed2ebd5e061ab94c2a4733fb4abc92389b0f07cc6c3577fa5ea3f1a6b3c3b512020ec2a83c8c90902541a6b0cd6b1ac243e26b9cd731ace43e2758cc3926163ac2bbed76f292d5dee46586a922721bd4131577990ce2162b48d19504b95b5631f96d4a8f751ecb4880a91fe95dde466832b00b6456abbac409288d5dce29797718f663a528bec21922f959ee46184092cf55dbe467857310ce3932bb6c86710a95cc64329730a98f531c736576b919a0ccc0189584aed315cc43390ee9c9f189c81a55d588025752722ce451c9e44e2bb3d0f3279e5d9645188c8ae1b5c344625763919a0a7c0fa912a9fb720b47ed576185121bfc465575f91a2102c883575d823616d4464551daa3a441abadc36d06de10ec9fe56719572230c55290bf2ce154d6a9a83aaaeb305947a45483910e3d22933d267118611eca4188c9118214bca0988c4a52f4a5c76250a1a14e303aa8bc1f32a2d493e8cc9658ae874ed486e4efb8f5e3dd26fbcc4329394236af1932eaeab0c4c7fd542ba8562312ba8d7511189499e93388c49f9f355c7e755e9881235046a195e8aeaf2324bab9186a4cf102423d88c924ce14bc46052679182499c46584790f665d54768847b119210dc21984391262520c86294132ad219fc8f988bf29ce3d9cb90941d24d24cbca1f9217211a3fb401a942f2e8a50148cb945f1bee017c77d96089bef22fc01a974511924314a02945f23e655a47b388cd10d237dc27a9743074a493caf89024a11b1ecc84656d18ae653c28c6cf471cde3d9c8c6526788f624c4a4188c91182461c11a841929115d3e210823527115d56baa974f119622fc11a9538aeab2304a41847b2eaa1c7438f9748aeab230423d88c90cfe520cbaa847b24ce5b4423d88c929065d5446091812e9e232c850893129115d5e2da9104aeab11ec464852f11815d4e46784032b27564c467545990ce486c42e574fa90611e4ba78fed08f62324a2c88cd0e164cbc46057518cd64142a2cd74f1fda11e423d88bf086e10c446494830666516402f82ff05bd5166a2c8f3700b6456c385932f11815d3e45f941b08f211ec45f88c92906233438595391d9e14bc460574dab223ffaba5c7b327b25d22ab0c4212ac1502e433871528155d264649265230d459e74c9166abbf41e4aef574391924314ba2940528be5d0c9328eb709ea3a4cad883090e860bc2ba3c56b22ad5d16862941329ce4fc2ba1d09311815d0620d9388a92720aca49573fa52638b4739573d918a21ccaa0921aa1eb247c87a573b85960b4489252c591a211ec962511b917e0ccc6b453d7a7ae446a97fcaf9279a2c5497f559b917e072cacd57399d32161482b4ebfa9f2134475f573784020b7ab9ac47b29ad5b0e46188bf006a35a493b5199ab7a46cc560968715f64664b6188c4ae6708641b19450ae63227c3858852ae5f28acb63572d8ffe3282b95cc3718721d94b6e4ee99dd230dab94c415220549ce468836324e5468e8ce91a2ae4f2c1c9f0510da21a230ab92d55106aa2152b91c8d1069a106c88453f7a7ee42fc461508f9b32363487c5111a222))))) (q (q (q (ReplayFast.packedGroup 6 0x232c46084d1233616cc2d894071eea0d342da85a51186100c8598419119613448cd85b30b62228c23c88c51e565ec27bad2631fda3dd446254079c7e0d342da85a51186100c85984191196230426892f7074a03a407785b312b216c4a70846105e257340348f9d243a497c93186552a2611e446297b11c7a4432a06c8cd275a016c90e94889c7f0d342d288c308064bdc07782b5243a0c7c93152f791820d342da85a51186100c85985b312b216c497b823d24c6231423c88a3043a106446584d12336230ca708e3f01aa443271fc4791146087446584d11186522446697b1296e1ecc91591531c7e544a888d11f1ad24442886d19b0806522446697b111960cbc01a87b304ba454c89c90191c7e35a4a89922aa3df47bc9e0d02122014bde11e85a5069a11841d792f70b6a230c20190b30832232c26884170826466c2d985b129c2498c23c847128f623149e0802f221a465c1bd8377281a21a418c9406a81b23341959123053a50348964f759eea232aa03d4072e864f1a886c8c3005e44346bb8d57064e09729e0c8a3077e11847fa80672782228c02f8d6d119a5ec47959173063a5e629e0d3c727820c5418b97b105da3cae46587b71e561ab471f9152a9c32314460808b119219fc9ff834d29c2230cc038d3f022e563486596eb1182022c46493ff0cfe538446180d11146515c86250cb9182022c464867f2195601e0448085207239b27bac7b71eea3caac02c8cd0e023efa84ac6830a0e4252c01cb131651600633c868711b954962bd95249d5723043418eaaafff580445f57fdaaa2441ab0ed54b2c395fee461814f0066401abfcd59f2cfd4e760418ff31e6e07d4943557f919a3d44abf9584a47f3fb411a93ba9b130ccc46692170e161e62b3ad67511a136566ca8d89247d3f5e0338fd6aceb108411a95a89cd739ac2a49674ae035c0446051199ea207ec88c5189a3124e72bfbd1ef0a1944f646588c11bc2131c76a9138a2173b441304d959b2236548854dfb9bf644f2bfac8d10832091c7d957ed85025fb26e7c42127c940366b18d6f2019468e57791a2af4b572cb5a509dab964274a2551e7ac0222faaffc8cb09a257fa8d8c4471e894a8e38d92a2ac1b0394b064dcd815a017c8925489866600d491057c3919a112418891309e8f3d1cbe154c1a9822342911c0cf24455c8674992d3918219fc29792e2a3cb578c3d791529c4b38948f2509f959a2b2c58d8b1d2c7a193c84f5793af264b4c7d955eb881208d4af552259ce248940179448a3cb38a481a4ed59c1e43247028e72a30f3fcc7d653f5919a400c43393f5273d5fc67688201119e49143e29156ae9703a41d9563f9192227cb1f8fed046a08f4bf988cb0e3a5d2ab1fd63f2fe2461c4665745afbe576a8c3c8c5119214bc44f9187218a504c2da94e7118622fc2048333006a50bcba2910f244235e4a2f8ed523ca35a2bf9c2352fe6232a8f2cd5f23ca05cc0b7554997b259fcaa48be6a39308d48e457dfac7a5f7ab1fc8c9113e10e421d816702d23cdcbf757f19192227c38597f111965fccb1f843908765fbab1fc8c50e16232444f963f2aa25fc446587b310d214bc8c3867f2ad24314a0984d10b6a550cb9094e7118622fca44919508125d04a1780352336373420991971af24fc4a02825d28be42bc6b483211abe42340b784f502e646c48b191e7091e4d4cbd290491b9e0a62bf7d7ef11915fce7f6823d265d5fc638588c51192227cbf882351192227c21c843b2fdd5fc6b1f9551083208d4a44c8c90a5e227c8c394132912230abf7d543230d5fb60fd82609ec710047b14e59a2a6396489d57218632485cb904fcbaaa23f2abf5c4130772359a7adc41923363d6c93297e98da23beabf3ce191f7e1d8c739518588320d848c2565383ee594a7a2c4571e895f96460852f0f66383a854c8d1023642a2709c8c109a2384abf1c06924ad5f86768900aacbb2344200965caa3f3f6ca8f57dfa156512c4638e7d2b9639c2beec4c50bf63cc28c7c56d231d57b66cb95eca7af021c01593d6afb7358c6b790f8ac3b4c5cb0e93f6afb33ab421e4dcb8e2a5f0a85acd69216a4942a3bc165118a2bbca3b4efb9df6232a746c1cd1d19444e46780d106a6444a8aac8730c861d8c41091549b3f367c6e38dcb11b55f5e10982fb05e14f06466832b27815f56205919b2211583e90d960eafa74acc46257d18a5e2302be7c5350a66486caa3871d2c1d5a661508852af7b1c4489a56eda436219cbd056ff847a5bfab91c4032e455f2629788c09d8f39b485e8ec6af9b052c06a813c9bdf1c2c89a55319fda4656204803521455a463fc8ca0ab130874ac45351869a4d42a0fd06f0d0643dabe5ce930a0e43f2be2c7af2f8a1b4c38a97cb0f36234411e86b31baa3744267883522a61bbc144941f119e1f14b48840b0812230c9588ea1117e46549c982611da25b444625691899e1b4c3d786b3106a5f1438a97cb0f36234411e9691099e1b4c3d786b3106a454cbe287152f961e7c44f88c90f36234411e8483026210648815691ad220cbc45f541f899e1b4c3d786b3106a454cbe287152f961e7c3cd88d109064832be5d7c50da61acc3d792172f962284468941f0f8a233c20084cf106a454c11a95312d21507e36986b30f5e507c6f797cd0da6507c6f788d12f92485c11a82890b4e) (ReplayFast.packedGroup 6 0x6176ade8f75154d616eb6d905ab0672ae4c1955f9ac3a416a8f4d6d923d257e45ec58599e12576ac2bd3330be961569eb8e6cb0a739b485e9752b0a3019c22a819321f5613e9de826d28d96136a73866b1f753db6837867f1ed93986bc68e60a6e304bc9b8584bad1a56da730c8c1046a2324297889f0832558c849546582ca5192bc6c34d083208d4bc64eefa32e15cc46784471ddd55b62d8956cac271ffcb0955bdab7a5a1c7309523234d611e57798471189612610e913ab08f5684b2c90ab160e416ac22d81b2189610eb438eb31ded610682d8eb31e1160fe1b1821726ed60f620c8d669b1f59ec6c7942eb077539c96f901ab07323344399146abef57dc9685837a16e4ccac1ad58d2799356e46485b3212550868d3905a9b6336c495c4e179c2e387cad84fd99fb24acaafbc6fb2bed39a63d787170f25398e28288c09ccb2eecb6c91e9277e2f64bcd95cb178651d6b3694749ccf22747338e651cc639a47cb9420abff230429795fe9abf357c6ad4ef79dee5a1c73095232db560cec108ac11cc23dd455396daa01f230c55290bf201d470e8d0966d217e2a9aa03d1b7280d3ad6782958d237a4f3475a51898e264622780d8211e0147a65fa91e89ebf2fd47af4e5597ea3952a75d4eb238560c6a758bdea7bf4f7c8e1582fa7be2f7ab2ccb272cb13a9e7538afcae973a9c57f4eeb9d4e3baa8ecd1d915f956368ec8afe9e0b47647755399a7323c12784d3991e1146869cc8afaab7b56f48d051b3ab7a46ca77bcef72341489e205919b21e5468e240926f23c1489608792249de33bc48d1551faa3e233a69ecd3d244d3e9644f8fa4a8fb51f4ac650c99bb6432289ecddf2279423e463908f2e955f9ebf388cca7074e0c4644f578b463d5a9fcc24727f15ebe29497aea16742cc4684fd78e2a3f5a9fac86927e9594e1189652a3630a848d84d89865e36228e4d1c911a15ef66ec97bca7af08dc9eb5183821a460aa55d4ab117d35161078d44adf35be446854238e06508a6b6cddf1ad957feaff88c0b05b2eecc12582baaa24a82c14c7c52905609e560979d2d0d501e8de9406a61b465ca7856bf9ad2354cb1196beae87072cba15823848208ec97a4eb5ad1a3ad28e0d0bd2985501ea038eb4b04b60948e09823154e3c0c8ec8aef15fa4bfcade930cb04b608c5538f0323b23bac8de8aef15f9608ec1191d92b7a46cac11ceeb15de2bf48de8eff166623149f388c0b0433bdc8d9509d82361024884554b918e2c148559802af3b58f4bce954b2139607e8ec8eeb15fe46f2be6c40f2f9959beb37815502ae5a526d4cdab1b5209629c1c5b12125489e9139232a30703b48c1519da33a4e0ac0ec92d303a42f2b93c835295d45869da9160ae9b233c466820105525d329c1d3832e4d6076100946ab03714bc4604ec7a4c23b1ac0cd26711465c0aa53c05900c60aac0b194a6af4b02b4b554e6b9cd63e7aad4c8d1083656a27d2d55106c246e2719ce2b1c663e92b11c8c303f61024b1150e7806e00d487352ed85663d12ac3d3b500b6561c46253e1abb64f8497697a49bf737ec8a95095a12a231ac0bd55120f5522e5658acd2f3a181cb275697ad2e522cb3f5465a4ce5192c0ac46308ae2152bc2c8d108f65e129e1c70b27853a5e9338361087940b6b3f902d2bf23a5ac09c8d1025e3f02c08d4891185603e46386830b023d62c06c8c10a52140c971580b91821ec4755580980ca0bc2b98cfcb2e615aaeb5588c0a8af3a642c2952186c25482992d70912d64c92ac6d2f52b1a39b27eec7f71fb9432ea669378a7f312049fc5807aa762544a575799a9ce19ac86c51739e0e12147c04e3f91a208f471f4f578b023d5a94fc8c9253e075c42984871edd35b66f3954e9aaf55441a691569aef393c42a53c797a2232c85691c6a2bf22248af574382363eb27bacab9217e55baa03d2ff2d1938762a5914aaacb559470e4e319c6238ac2f8540d9da25902bf0cfdb1d9937ce1bf83832c81549ea9397569bdb37b46f990eca327104c20b88da9c071ecc9ec57af8e3e5ebab14d6291e11571676895c4ac1b58344634eb1a76a4e02ae0d5c111a13f267e48eb0a38b232c35988351f8550863e29420a387470c8e295f917b94fae9f588c0a193232c3d986af2bc6454a8d3d5bd234d487e0fa941aaa27141c3db8546a78b23442049104ad3b5a74b2c547791922ccca3b9658ad3f5a7c465556f95825a1a886c8bf006a0ccc88d945ea28b08ec8a24f699ed223227c6c6791f19386e8cd97929e3f00c495c527d8cf649f288cc24128d535166a58d45223142d688f90a321695b0e46196c3021a044478f4e119c22386c7c94f5b83aa076c46d55638b4a16d4ab188c29c7f23442409396a167047cab152f7869a4bdc464848127a6369ca6052f7869a1694461840325ee03bc85982b5243a0c7c93150b3869a16d42d288c3080642cc20c88cb1182134497b8e9912b238fc3db852f1eb614148684e3f847a11841a685b50b4a230c20190b325ee0e9471f895908363a6420c88c101d2105c20985b30b62538493188c508f211c445188cb09a2466c461910d2ade2334bd893c510d238f4a898e6f245613d490f8e9305da3e7418a90c91c0649ec8c997e1228d55be6f48f5103a202bcab74e3f8b4a230c97b80ef1c7e50341a685b50b4a230c20190b30832)) (q (ReplayFast.packedGroup 6 0x233cc5588d11cc2232c46087b3113e499c0d397231b124f9c46788d108364cacbda8461315604a44618fd52d824c5446682a324995c8e46093e7117e62acbda88d124ce4c9446691f5119e06dcb9188c2a4730ffc22583371d195c8e914924caf6b5ed429788c0af6b227cbda866b24fa231a85dc45d21755ed646888cf11865ed4c5581292e455ed646898ab0252233c45f97b52472233446181cb26123d440db918329120ccc1208f372b32016c7c755799d5a46c291cd8ab119e234420d92391fda55e49e75239a472227cc5988d11faa5c7c465870b265e23027eac8d13156233c992889f299e118cc5988bf1faa1c2c8f381291186072c20197c92ac23b3c90b80352221558646888c3119e232c11a9560b167233c468841b31565bfe20096fea4731c2c44f88cf11a2499c91c98b3316a62cc46888cf24ce48e444f9349046a2304bb988cab16b230cb8f88cb265e2302c59c8d124ce4924467534991a2499c4679349315723049f398aab1630a746d39364b157227cc5558afa04602a48b258ada5b20f2cb69506d83c241b2c55c8c311a2106c20488c123e655a47b392432fe65d5a849d7db24055d761a6846104260ef4bae5415a5665052932d265212561f6a4d985f1d7261f2c54cf6728b1629eab48f672c1d5de645192672ef148c602d9230b14b2eec98c55f9abf2576ac51d69523f962866588cb326260f44b5a589f95de3672926cf3729114396467887321ca49149264fa59f4a4412c4ec1f52089626e61b8c392c56576c3b297dea427526cc2f88dcaa932c1c5e788cb1846456c82d8bc32a922f647af8c2f24256256c4a96c6a29742dc9a6914ab1335ad4825544380ce0bfca2152ed88fa4bb298ec3732639495692a92f8ad3353dcb4c58979aaa55f285acb0f234261dcb365697978a2f64b4b528d917e00d419781f701aa4a3485a5895b11a352cb3c589384260ef41d6588b8e16622c3cc4fc595de3f12c48cb1d1ada2c6a6a5cd4b1a92568ac47cddd1bbe4bbac46cde51bce4bba6a0cd411a86568ac45c8692b2221e47a1588990ae490c2318dacb10f2eecc1856c1869a4c3cb605779910e5de2c42ca4d20b1620e9568e72b10323346078fab2ba13ec67d89162b0ff576cb3c8f08b0fb32c4659949b2736208c9a64f118c823c426e6cdcd117d61ee65995a121c32094bef50f591963e7487a90e0b0f328ecb635877af365ad2c3aca2b234e22fc82d93e0b0e741648ad587188a210f28f6d1ed1079616e4618aa5262e616ac37c64b0ada406a976c34f25d95b3eb679846b0db40b460b58439582610a88ac4492229456e583915ab0d7233c43986a128654e1671292931ce5385e79e9838a5db0aa422394acabdf59fc7af51178892445a91ac239246957769df95dca3d35684bce9846a2d72c1c8b588c6b0632f0cc184e65960e231c5dd95b71cca47a498b98471785456eb36915aa5ef59b4b675831b06247a28b5caef255e45aaaffc8d1299a5d02771caef20b545aec23979d2b41614e2409248a463233c100923130a55de63e29778abe3231c03395f12fb645aa858d0b119823b8aba8ced12da150067b392409b675de442b871f24355d361df834f01d211641d757c79e12576c5dd96472f8e418a6a8c8bf006a10248ca8d5104b95646385885ca647591cae5963d2b455776bef95dca93b52746119322b08b6114464512da15a5b628adcb0f308d405eb23876b2b3d498e1008264ad9723242979092af6b230c20197b4ab73106c9a852e5816622fa6edd54b15e24bfac17cbc3305d59764638f1330a24e3a7f2c2a11fc934ee9da9072a6b33fd473882131acd56fe933823d119610041b095bf26b2538c69d8201119a1c2c768965d1bb2376c4628869117e592caf188c11f3a4b94268868322a638f435395b911821a0c3bd87a30f421de476a885d0af6220c43e96caab733864a8e9572ad975b2c2f655bfacba100411e836124ce232c46495bf118656e4a719263202d56feb2e95bf047a499c46485a50802232ca7190169a7734ec8ad823d06c2499c73d912d29c25302896cd3b119a499c8d8515b9192233422382a90652456c9da912d2b22100411e836104c65e3cba68db31ce25004ba888c29a77499c1b0823d0802232c69d95bf2a3a538c36895ff1192530473d94e1236134ee200823d06c2499c69d919b21e534ee45f8d3b119637646ed95e32cba4bdca0488c49a77402c46152f7847a499c97b85a508020d849ac95fea5ef08f41b092671cf6232497b9267047a232c20088c929c622fc0458e7b1a760af40b696f32bde1b447ce88c325da38dc8a984d111814bde9e894c0a5db499c1b0823d08024d64a8e82bd1cf634ecb798f9d11961b440b694e32cba4bb497b868311814bde38592f71c32385c3bd8fb12a194bde465901f09a22302976d00325d953860b693d0acbb499cc32823d2cba104c8cd95bf118e232c36882b3047a0d8493388bf065e538497b936d064657fc19f88c902ca52b494d9384a6b304a49ac574d919e233422383292e9961a6aed979d2d8d41965e29064b0cf04a44644f459e523d12c32c8c1119620d46ec84d12191618e22397d8ab330a8cacc5861aaa241ec20d88d0ad0b3c2482d94952d093d964648f65120e4362baec41b2abd3aa6754975d1185617e658882319654bbe97790ad1195) (q (ReplayFast.packedGroup 6 0x42eac84c89f3185641eae595a0b20b390479050c388060e1c861590390ce486c7a454c58f8a5312c80cc231f564b3ac40cc23310163dec7b8850af131c5444494d52f12535ac7fcfab1dc963f695a8e72b1f710649e755638832558ac7cd431259d63de4b48856ac3b352cc46961cb1eb3504c47964e9ff335047fc58f3adb260c46a5988d27c6456ac6bd1b32b7a56348d090992d1a60c4b6c98d7249d63c68d08b0eb1df456c98c58ed8ae24d4c81a50c188c2092486080ef219560a64339828b1d732c4b4483972b014286a4f90a12f8150566f29414ac070764b0158e9a13e576a7ead5db213e5b1ab67d6cf217e427c5538fd4a8ff231c280864128fd4d06220844f1d2d3a7646388871d3a4d02742cc231f563a12a0ac5850d065052c73cfe1119d6396c7094beb0e31104c3858e39f12323abe0d1f92f8163867d595c8a0db107c8365853b0a62342c6fcf1d06520c8a8afd15f118d5d9661192ceb0cf23441a69452a393535444f91c930ce2342a6ad4d52ec963766158d412cc146f68ec91bcaf6b5ed4a5f4e579cae2372c6dd33331b313fc7c9565f8c0e597aa10cab92841634e98598d2ad9b352cb6658d79a9662349f158d5979e232cb4695b7310e5b64ad09891277d50864618aa5217e5082b4bd697182d5fdebfb8edaa34b20d42c28f7aaf0f308c5e788cb23fa5e1c8d25355906a4d5285dc33f21755ee609697b8b1a758ac9fb558f8afa563ac68c88322d935ae64b8d6ab19f3e2c76458cd9776418ab0bc8cb2c2e2302c65d69f194163262dd9572ae1717dcb8585f0b18f527c6fb930b2cd247dac62c585106a13443418f7ab0bb46ccc2e5851ab3e6144a51531ba63639c2c61c71d22ed562e38a958aa9af1c5444494d6b17b2224c5e55918f8a5642c60c889257562feba593cca4ab495473658bd8e0a215ac5dd36129015ecebd98e70b173233402f82ff2255564643488872b2162de02d93f4a693039cb0958b5a5ea41aaab0d1af22e557c66b08d732be159365f28be70dfa593298dc21326355936b52964d25dd57e6bef95f89b7707246dd557591920584aba51e7a8f65062b8fd36129e562ce07383d11ed53e3e9ff8d68a6131a0c9714e8d88863a32b94c8d107fa5ca275bc5291d6d49368fd949eac0f10a4b0356c1ac3a55ba7ead3992b415a0ea5195a303165a0a9c4d38906c22342b03c1df2c0d43767728ff9ac8e47e29c4d8ab11922344094847b083641ea6d9c84f109a1f2c3e493610f255e1e985959eac9b3d34b264e339d7239ca759ceb32b793ec64638fb11c665e1ac13ce871e993ec63208fb0b06b2c1cc1a9827300537d614982589bf337e46fa90eaaeab30dcbaa8c389cd314a47344fe3a6c23f8abdacfa1259d5f2683a9320ac9b18fcb264e079c02381abe1c8cd04020cccbe15737888e5cda844c40121113ace759956e9f4b30acc4796609e033bdc7598f00a3bb46bc78353d7992a4f5a7d3cbbb27bd46a68d48c431f4d3bce6208ef2a3ff47fc65b54eda9da47726b5d4ed1955516ea2d91dca7af516c65558179862311a8e8cc2f23a146ee6178c469e0b3c148dd51b7a36e46ea8decf0523793bae77591bca3c733a48f14faf99d23eba8d7cce9235d434e9da90d2b113437cc44561388c6584a932d2651191489691288c2aa3f1004a8f506d88be41b285dc41721755176a2e88cea1eb1ecc87a586fb0de2312788cf11118d45ae8b588c49a7b0adc69e50c99bb2432291cc473247148d61539234a6e309249b85851b0a2231a9cad39511a15e36bc688d0a73346849cc4ea99d52605abdecdd52f7934d669a93d6a34356f48d056ff869a106cb7f5687843a0eba780cf012d0d36667d491ceaff35fe460b5263881e498aaeec3cf104a0f44aee545d8d46209486d572391961edc89d4e2fa57e4a4c7178e72a3cb4794465537788c64ddac56d8ad078a4b62be1cf13271e017cbe1543da936617ca1e90229fb73f6c88257fb806e096a6cacdfd20095b0ea518e8b2c6d5f1e98b97c6af9f38147ec4e079c0e43aac55c8c127ce62aabbed77d251d58067238f82b15762ac46188bf0396580446897cf06c20d94aa8889f2ab2233419980351186102479c82412d85407689c8e4520395c861009118af9f234420d97cf315604a483d57798e5a44aa790c8cb2272257c79057cf91824f9cc5597cf036e06bcbbc9721315606dc0d781a711a204a446184092ef23654bfd88c12f9e5c8c23d886703764c9446688bf23ea50bcb3d8333006a465c886911b1e2e3fa4b118fed1e6e48948b188cb205603ac74195770f665172b90d00924ae5c844655779b156069c46897fb118214bcb9197cf08c206ec0db81af2ef219f48049451289e03c446582130f66134492f81871b3239c46b78d6b20e55f3eb9188d1315611ec24288c72f9e2344c5597230836121409488c3081223047d288c7118219f446888c331565f2423d97230836219c24081bb08e611dc0d3848502525ed423184531b665d3c9c488cb1fda1ecc2668797242e22fca17967b232e0544ad38ff91a7643727d2c8cd0e165fcc7d257b5918e234446184093156069cb919779083606ec09497b511a262ac09488bf027e59eabdacdad117e363c01a911b24495f3e33597cf24f948a60b09228ae475c8c29788c0ae4762ac46881292e46106c83d5723917e) (ReplayFast.packedGroup 6 0x22248a3991929ae491c829908900be4adc1859130b34f3b947d757258666234485e98b72e49562e468842124124724aa8958aa0ff23449eb8f8929d95c0e3859702b34715cc5f28be72d4a567c37e99a2a2c34fd48b0907ead832a9478188c3310e5b64ad08d4b311a5b0495759a590ce5312cd1cf4d29dd6686b8a990731cd667e199805f05fe4fd4ab58856b33b60fc97a599b91125db2cccd71533315996a5f9664b3335294cafd2cf32bd403e44487152f126184bb6596bab4265aa8dbc8c721562c148db8c4d1f56308c5e78aa51e064764aa5968d326656dcb8a95612632568480792aeb32f4d84b7a5995a2e22302cc9d319332165f6772997cb3234c34a52966131ca3ebacc7c23b27a166365e796972cce63849869986b3171c6c42a5989979e47a498c95f8b30f5294caf598590d25312cc1c355298165ee77a95db32f5643e20c990eb3034c64ab0568fafbe5a3acbfd551279d3a16c808e8532fb475c7d7d5e528b63ebacbdd6672ac33eac61195ef320252fc74d96612ac165e65e78ef532a15996b3296a8b2ef47dccb65975a93e5aa2c73d4a531cd657e8ed995ead8b52fcb625973a97e47769eb91dcb1cf476cc80995fa3c652fccaf9172aac330aca4f996529aa5aa2afcd6972cc2352cc4695f8a9db53b47d7cf5f1f5e55828eed1dd1f12639abe3cbbb2f8d37ee3fd8dfab2e3425c79b596f960e231cc3493231f6d65b67799964b2c74b3ca5f9962b2d7621c69e56fba97e5beacb1d65b32c95beeb7d9964ad535aa48ef91e332c63e02c83d68d320d65a65e795b715de2c1c95788c71f56231461198f32d3a640498c94bf28b6478c7c091af1ebe4f5ca4f8c2b2cc25234a48988d1fa25b32b62ce9b32c93a3e43f8e8ead9b5a5cb3096cd2bb53c1e5e78c0f119a5964c43990123ae476c8f18f07235e3d7caf28e852d2e576cc4895cb277e5b128eed4ed23b9659e60696971856605ca5f91d532c26596b5491df23c63c1ccb1d1af1ebe41a4c719304aff32f3cadb9319310e3954a5291db23c63c1c8d78f5f2bca5fe4a5f595fb2be46babc3d1fd186e30e4b159786b2c33034b4b8c2b2c3547768f18f5f23b95e1e3b587652f0d634e57798d3118947fe65a98e323fd657eaf28f5eb20f621cc8398d49bef4c14ca058d3a93e634c6fb4eeb9d663baacaed74b1dd53ace759974ab2b7610cba557f9a59e46ec61b8c39261630ac3b597f8b2b34efcb7d5957a5ee611acaacc231f56654485691ccb1ff47e4c7098feac373034b0d4e3b8402103c71d9220b25b64b4466595395de46f28e2c8cb0f5e4712ca8cbcf21322eec98c594f979e599cc9c4eab9d562302ca6c47d207255e2ca5d8f12b416526c009608ac3b2c1caf7961d32715f1e991979d2f8d40f6a77973f1c0e40f2ca3d099239a4c64a4694911fa25682ca2d48d2922352c6a09014b28719348405555a0ca61b2b29c35d056e594ac77d8ef2cc1473e8e795551ca9405e5e788cb181a23347728e9f186e4c2c80b91f6b18f30acaed96969bef308ca4f8df7186e30e4b1591f70eca5f7cc66561bac36378cc635697979e5a5ab9cc4d11e1a5ce42f8561b981a2334a4f961b318f2f3cc6388caa03b232c355901c9d83410449d8ec0af0f5f7cbc356a1a6465a84b235941996a42c2bbec8c3119e43ccbc994792ef964fe599915b184623245e79549263252fc84c8e9b2bca477cae8949f18565984c3697459a966234ba251ad966623248fb8ef3260a41a482f9173216232d48ff931322ca4bbcb1e91acaba34c14834905f22e642c465a91ff2bba5742778cef91e02456c7788b3331562ae2c9ece7d2aed64ee46591f92d46402455c96c6b2732eec8164fb797765b3a986cfab239d43d621190f49d47589481791571c823a8a8c1d183261a3edac9bd2b31ce615ec31d57e78d465f9ab62cbbb2d8943d601e90f4b26b0adc8be4d3db20252fa946c0d107024a32a0acddd28294246464889f21213ace8d98eb330b9610ec199821308541a665d90689f5f32e47d74f5f997241a28e8cc971949480664a9200a3c733048f1505f9982417ab73d6e723a1395672a91d09f533ea48e851cdadce473284cce552399473e72a91cea343468484c566dacda4262816d02d1ebd5b3e8168c18acff59fc60c542ba76a016ca1588ccaf2b5e5445f4fb19f6223128e1d1c32d9d63b6c7688c4ac9b593446250c3a186230ab85d70b11854dfe23d937eac07580c46357b9af722342c1ad835118d4c2698488c0b0836104b14535782c24d5a69ccd391a79470e78091c2b26746fc7d35407ad1a501c7d3593190be21ec42e5923abc6648ac97d48b20b657729bfc36126fd64b63509838b257217c43d885ab253303cbe057c7979e5f1c465592791a210249309394b24b1cec39e9152ac3b5874b6359239df639ba991cbcf2d8e4c8cc6657c7af8e6332c90d63d2d113aae2658eaaa28f21a4c5e5503aa06451ac8fc6d1243164760b1906ab2373c046ce5919911263dac1bc5f90bfa60daaeeccb119664c4caee4f019e026172c8bd5cb2861597e788965f1ce54dfe11a937eb22b4bd47b25913846a102408d93971f96474ac88cd471a86039cadc590fa99a4f12b50d79b2d415f8e46381d901e21184468841b08020d3498e93cf212e090479b92f52fc56436468841b02520d3483d590b83be)))) (q (q (ReplayFast.packedGroup 6 0x1cb4a58951f286639cc9458dfaaec75d8c89594b31da25fc4015951f257a511aac5c33314766084ac59953160e4adc4688129271262ac5998c4d2412233c6478867334a1f147f0916b2abe1024b3a9725181e4f7470a8e75010e09049ad9119232a3b44577885931864904b5891d90e3e3d9cc01856b2d1a64cccd09157255e1ff477b92d70b462a9a70acaef11a24adc90488cf334a47d4aaf921f27ba4e248b587c52b1659d4b928c0f1fc2323c6268a3b3042654c58398ab1666476470a8a3b3042476446898ab256e557cba393dd271223048b59209119e1f14ac599a52cea232cb928c0f0f6600d47f08867191e31341999953160e07640948b3327224ffc9ce80eb2c4e506c8ca8ed12962573cb6e97df30065a34c9999a1255e28ac7804e15954e3bdc9e692af2d1a64cccd055778f061e34920585391a208f4c0e9852a43f058497a8f37243d589e73c88cb119e1f144338fed07d653fc8998dd5099603347a596310ba2589cb6890491da24ae2ba3c33303b24e849a5816127394f76468955f081245ac9c49209119e1f1443393dd1cea4464768885924825cb4ba38f66a7bb23044688129256e562c90488cf2abe59d446581d909a24fa407887b3081200d48fa87c510ce0cccc5595ff299a39b497a8fed2bfa44cc7fb9391210e3d2c8cb8e9327fe40bc80c93dd219e55dc95c97f11da207ec70a9183244a173c80d567591a2102401a81cb23ea0ccc0ec8129046a57ac69a96752e9e5fb4a0d977508ee11cc0fa82850506615497a8d7f1af64054a88813caabf45ac95b9209119e66947f093890f8a323c626982d1776562c5838a3b304262ac5998aa51dee56349e6968d27be557cb928c0f253a2bbc46892b72712482446788670f8a66949f4952308e611dcaaf8c8f189a3eac5dd982d31562cccac58a3b30422a9477b958d279a5a349ef8c2322d65c946079715294a2f3c46191f51fc22c1c9579907320252fca2d91e322e646bc7af93d7293e30ac7cd960d1cea5002b06cb0714762a9477b92af08c203c40ec88c111a204a4c558b33299a39b497a9133328a5834b3093192b425964c4896b514563c22a91c8d1025262ac9d097bf2eb209046e5529db3422bbc957555fa56e482446788670f8a47d469a88d1046a1084230821b299a557c9e7881d251d45ae95b9209119e47d49c487c510ce0ccc0ec88d1025262ac24293a11e92058479b8dcb22d64e749a5516bb1562cccac58a3b30424adc4688aef23b22a9477b93cd2d1a2eec8b598ab256e234424293a123ea058479b8d35299a4a728b5cbcf2b6e4e24c1693df160e4abc4619209119e1f147a7889b113266947d58c231fc2219c6478c4d11826684607971b145645aca9197191df23bc4aa49979330d45aec558b331476608457791d91dee4f34b468fab18462c1c46893892db64c5c8b5994f32f2639a6e5c8d12e5a4a3c9ca5719919e5b74b8c95c2b3433eac6118bbb33422342904d2b711a247d4904948924523cda904c8c1256e080446884012412232c88c8dcb23ea1ecc46890bd080204a420d80f127d211848828e6d25ea48fc899821d06fa557ab18ce031cde4ac4b184dcb9182234420092091196372c3d9841b101248fccbf4dcb91a262ac95b840104024464bc084852712372cb928c0e9b97324446884010402446495b91f5217a372c7f6841b279d372e62688c1256e080446884012412232cc5591192f0212146e58fab14766084ac5995316662a9477b958d279a5a34c998c232e2a529446187b3179e2eec58393891c062bbcb4f93bb1f364ac43558fe3289628acc3f57258e1659f26e5c7b306664e2438a8885334a372caa887d1333e5c92bc0c8d102524e84bdf816102c65e02904d2b723ea482298bca3b2db628ac4609875262e5e74c3b95daa41323440948421241234d485e522986b248a2c3fcc231dee4abcad0983126326404a5f907f293e30acb30986d1a9661faac5d2b71476608446088d102524e24c558b332156221cc1488cf1922562c6118fab23ea60b41998201080262dc4658bcf0f662eec88c90bd30a655ec62684852e06667c6078aef23b23d1c73c8d3f02c203ac9118ec72b462a948e38ef72e2a4bfca52968d2b6e5b64c8094bf20fe527c615966126325684b9294f70e3e3d9caf184cd1e964064515825927325dac04a8a4a9e8f23449f48e6cae4b233c42892470f9e50949b08fed0f25562e9c49829119e221c95b88c111a204a4c55871506660804200958b2232232cbe291f52e4a55ec24294d71e8e3ac49fa557b91a204a49d0816129854ade9c488c7118223440949829119e4adc38a85070666562c46597c52af6231c9c488d13052233c242990caaf7437c7a393f50a5255ea95bc8c7271260a4467888714762304468812931562ccc95b8481090a3134b818c0f06660804ccf8aef316e232c3d98bbb1d3a072c01a97cd291257ec80c8fed09a23d2a74ecc911f56308c5829821118e42ac78291d92a965a34c999715294a2f3c4678e9d154a3bdc95795a1310e4c64c8094bf20fe527c6159661282a4bbac5bd3893052233c4688401066604a42108235241234d4cbf90bd316e520a95bc8c7271260a4c8688cea16b28ec77b90b5118161de51d88c120b661dcc2059a5a7126692829c8d1069a11dc242840104020ccc91c93890e2a) (q (ReplayFast.packedGroup 6 0x2f3c24284771fda090411d87b309a24bd492a88d102524adc20d8f630476626412092f511823fb4c868477090a0804199834d01e262aca798f6b27fe0eec1dc906b03924bac829803105224ae292acc231f5647d4230991128a251cc92a821d0776425c5778e592d06465c97f91c72d1a2eecadb91cd294a3ebca5f99012db2303c38594cf264e1e74441887d1e856476041991cb133230446881292712231cc4c8867201e482c7c784852e9e232c782955d181d3c169c492b7118e626443388d10252403c90598ab1f1e1214ba78bcf17762ccc51d98211182232c3d98aef23b2552cb4695b721562c14782993308e63eac6118c4d08363284b8a95eb191e0d341008f6332225854ab59561263256849578a2b1e0157ae9c488d10252231c8078aef14562f3c7d58c23118e42ac51d9821160a3c1495b8ca1118262ac599938923b2552cb4699332b6e5c54af58d4b1a82623cc46964f2cf2646cc7355eba94a2344b6c956132024c64a5f95a11f5e57ac957555dad024caaaf5d8a11e015d3e4688409006a072c199841b0252086cc89978d2e9e08d469a95eb29ee5544a0d95ff1e925574768949124ee3fa49a494329f1f2344204803503960ccc09490832b524e741208f38a41762649c488c71182234490588cb1f1e303cb40932b321a323c9c48f8f181e1c2cc558b33147660845528ef72b1a376cb468bbb24162f3cadb88cb305a4f7cc4c88c30ae6234409488c7201e3eac6118867160a313420d907b30c2490c7a48899113621f4ace93272c6d56768e694a5145642ac51d98ab1666567477b8aef255d5676ace92b711a24e24094900f1f56308c6508a3b118262ac59995ef320252fccb28faf293e62846158ef92cfe2bbcc97532b8e16219c24294d931861f2cccb4f8fb1562ccc51d9821154a3bdcac68ddb2d1a2eec9058bcf2b6e230446587b3271260b49ef88d10252231cc4c900f1f56308c43390ab160a313495b841b19425c547c78c8f069a0804c868f6326561214ab595612632568457792ae9f1f4e244688129118e62648078bbb305a62ac5998a3b30422a9477b958d1bb65a349ef920b179e230495b90ab189a3284515984aaad73fb41998be51a824efcad182531ea24bcc02f956b1f1e1e4ab0ad32b2c2a4b6414692e4b0973eac611971530423bdcac68ddb2d1a2c14c258d4b1a82623cc4696792c9e652a905cbbb271260b4c558b33147660845528ef72b1a376cb4693df3132230c2b992b711a204a4463900f27d23eac611886721562c14626841b1942230410d978d046a34d48568c8f1b9e121490593893132231c4688129201e230c6e7848531862304c2c8c0f0e165a0489a8dd3332d616646088d12712231cc4c8129201e4adcbc68c8f215a2eecc1698ab166628ecc108aa51dee56346ed968d27be42ac5828c4d145632845998aef30b1482e5e896bb2b6e47349058c0f0e165a0489a94cf248614b42318fdb26f254dc1da80ed1ea26154acc980926d6554c9d2872721b5482e5e88a3b154a2304515920ab0b33eac61197151dee4abcad0982f31ce5584c50985920c9373e69a88d1046a5e3410d938910ce0ccc20d812925425ee4c1591031b9e5334acc8f492da24a3c2318ed1276e5244b09955301ce595aa48c2ff3011626646088d102524adc467986711961ecc20d8f6304763fb4c8684850802080488c8bcf19220ccc5dd88c7215628ecc108b051e0a4e24c558b3315de62648ec81cb006a57ecaa5968d326656dca4888d10252106c4678f6304766434242833327121c5444494d7248e48c49fa5491a922303c74a93ff1e36446cc4b5491984623441a6841b1f563e2491c8c4d19425c54c7394a52b423ebc95794bf32025b64a48961514563c02c4cd389256e2344467812930ce232cc868aef1f5612145e78f8919222eec46390ab147660845828f05189a3284c558b3311862a9477b958d1bb65a34c9995b73132231c8558a3b30422c1478298ab16663bdcac68ddb2d1a234409492b7119e619cc99834d08364cacc868485179e08046488bbb271231344449147333e28ac60795a32b71626695795a132aa639c98c94a5181e3ebc43494cf265252fc441887d32025934af7584b960a608477b920b2b1a376cc254f639ec62342a45d4a530423bdcac68ddb2d1a2f3c58288c711a23bd4c4395613202599ca5f8faf2626522cc4c52e5949a292ca4a92e52635482ea5288d12db25584c809319297e56847d798f1196232cc98988252db9585699592d92c2a084c90555b9a56e3e24c558b331476608477b958d1bb65a34adb8fab2712231c8558b051942230446896d91b326644a5293191f5e5684a5f98f13202293452594952d6a222428392e52b7218fc8b356d39cfe3c4474c9612a0c70f44658594bb296639ac21ca3b30423c1477f93df154a3bdc64792af2b4260c46cc94a53085646638a9918b08728ecc2192af2b42323c46788c111a22a94c2d95db2aaa6384a5f99651f5e5f04989948b2d6a418ac2dca3b154a5b6cc2d9876b1cf308c46897153062639ab0ad2d92c2a5b4ab05c4632c154ade95b88d102524e24c55958b0902022cae3823d2aea3eb40b1982b2e52539c0e681c930a6233c96f94ef2aee219c9ba975927f241b4c588de9276a0a74a1d8f9d11962344c559507118608f419997632e36) (ReplayFast.packedGroup 6 0x220c6118b051bb63eac9fc829d2ab64db4b46993311962f3c7ce833f1d0a62649c498ab011623440948481047a60acb7f88cf10ce3d24aad833f1f3a106c83d8363118615cc84d95c12da25dbcbb49707080e5ca44b28791053a3b4419590d51ede4a7c8378de91f62188c99093b52ef13a167de91b90f12303cc5c971533462bbc86a92af17763dbcad0931903ae621cb3090231d0952ce4638fad2966539ca368d3529de38b4a4b93670bca40f286ad4e7206e5cfc311861b21a9626646892b70836328451d982102524e24c558b33189a62640ec80f124aa2c1cca98f1f10ce36ac8fa973308c25efc0e590c121962bbc24291d9066600d420497e3191e5144aa88365299a0fac7f98e7526b6490c7b3856b223236a476896b129e2600cb46993331d64abc77b8aa71e2e542aa28c8c111a2076486088cb09a21eccb99974128a23fb41208f37043a4bd47fb915327223a4c2f493ff21a15efe95b98991b561184468973323ea4e2478f8a3b30424954ca98b0701e207646268ca1025262ac5998aa51dee56349e6968d2f7e5f8c9148c8f326643841b294cd1fe63cdc9ad8aef255e63aa870c8c111a24adcc4c80f11b5611848fa922911961ecc51d982124aa654cc558b33154a3bdcac693cd2d1a64ccb998f1f2fc6323c19997bf118615cc9c48867160e0764626841b025241eca398dad08ee11cc8708fed0da21b4c9e78fdb07fa62cc3e5921b26c23d9c3cc96030366068c97a8aef26b64abcb7c8c0f0e4e424c6e7560391822344c4c92b703b203c423091f52452232c26887b306664954b0190571aca575c6e48e931ce2433c869803124d562ce9c488d1256e62640788dab08c247d491488cb31562ccc4608a3b24aa3c7c55297bf0252106c6d690e10da6230c7f68fdb279e5cccbf1833310ce4904aac9699251e5b447b398b31da239e4c5c8ff32f6563aeaa8846110ce5564b4c8c0f334263ac6b996889b9f554c86d526ba4d652aa870c8d1083604a483d88cb3042654c77b958d279a5a34c9997332fc6323c6268e0321c23bdc5838aef255d4386b7c932b181d5be6468841b08c203c46d6947319426684b7c90e119655efec558b3324aa28ecc108aa51dee56349e6968d1d6a3c7c4618573256e62646d5846111a25ccc8fa938910ce2c1c07881d9189a106c6508129090a4e84bdf8161010e2bbc7d692af29ce40dc9ba94ef2be245945dd8dcf30c23cdcbf193df2b82323cb6899a12c431cb46074dab9e3e230446893890e2a36acb1098ab11a262646d592b701e2106c24290cb24e611846d25621ac4253cc7f692432e81588629685292dd936ae38a88d11b56490c9c492b731323c7cb108dab08c2234409498ab166649545528bbb2212323c19988c301e2106c83d847708e6513c6d698ad11a204a420d907b1182232c51d98211dee56349e6968d179e56dc2688eb527be1ec438a8867160e313465092412e6a630c3e5888110f65c7c9b095e327f65ebc2828a2b181e433c77c98f1320e47a498c90970366068c90299a332e34594cc8509783b2425c4684df9abc65c7a6d5d10906663c7c461857311821ec49c4886724aa4adcc4c80f103b2234420d8129315612149d0907b30c2420c734816306c63d247f982410056360c2318fad26b6570494794e7206e5b4472694ef2e7e3b44a4b92b91b5658bc87c8e930bc637e2b10d89911a234d4b1091f52999588695b90093131428685096a89cd3234420d907b06c65efa884c7151e3e219c92a92b7313203c40ec88d1083623040949239069a4424c338401321a3d8cb9088cb08ee3fb411d91791cd24bd49ff852d24365884cb8944f210a016c8f3510991a24adc1a68f1f313203c420d8129090a44241ba8f6a9e3f4adc46788d1069a4954c4c80f103b2106c46081292e661184730991111961ecc268833304023d8c7f6824124a64bd4843908520323c7a84bd45105d6495a92ad2b7313203c40ec88d1083604a49c498ab24aa425c0e5991d066600d4204973308c2430486588cb090a36a491298c310ce23442b995ff2aa253349218f491cea3d9c3168e4f0b763ee2affc8d111825d047f68f371cf24d8434192e32c6218942e69034a44b363c912805f00ce57fc02f83330482487c0c38d6f2b3557fe9be95fea19707649a580872f7d430623080f102524304865808726bd425e9c4925510ce626495b88d13156230c2b991f52e66118484d848532e2425caa894cd07ba490c7a48e7522323d9c313862d1da23ee481a85b929e1425e95b88d131564e24c4c925510ce230c2b98129201e5ccc84d847708e6106c23080f11b5a51ccc5691f532e2323c24288c12452232c51d9821154a3bdcc0f958d215631345998aef25fe5a34c9990971ba24cac60790532df1425ec108ef7303e563457792ff2d1a64cc4688129201e42ac51593992df2303c38596812269414e5159398a0d7393cc8156f99f56308cb8a8bcf17765a34adb88cb11a2106c65095a133424c6465993132ac262cc9df597181e2234420d8129069a4c74cb88f62a1372344094986121063d247f9909b1c9d48a669a90caa4ab626446898ab119e49540e592292df2647479b5255a56e233c7c488d1069a48e46489389313203c40ec8c4d0836328451d9821118204a4c558b3311862a9477b958d305a619cc868f631196))) (q (ReplayFast.packedGroup 6 0x30ac8b9949f1bed596e6118fab2cb5571e9ab93fc9a6b5984ba29554a56f60cc55c88c3154a42fcb6d9654b1333c0cab78aef255d4e26c55938911a204a4c4c88cd10d24adc4638d350902022cae3957502c648747de8d350f1a1dfc9c488d109024adc46398ab0252022caba95c702c64874c159899119a21a4a8397810e16215423181d91ede539c96f94ef2066666420d96ff01e239a49ca95c12be251b49ad954d2aca584ca7c8e0730913ef63858fbcaf03234469a8481256e231cc558129011655d4ae38163243a233cbc08fb5029251b2cccc8d11a6a120495b88c7315604a404595752b8e058c90e99989a6b4adc46381d931322334468812931561c2c69a88cb2742106c8e484092b52490c88251c9a392230aad4cfed048208ecbb892f5272161869fd932aa393234409492b7118e4e24c4c88cd0e16472446793a130c256a469a88cb2e662304434870b0836231c078988903b204a43d9932b27b23adc27a8fed1d264eac92b932103664bd49ad962eb0c34e24c309240ab534e849c498992e0623329d0d1c9119e4adc46381d93132233443488d1025262ac24293a130c2058c0b08f3708364e5473495a92b824a3c04388c32da25dbc3f28f6f0d42539cb8692b11c5d63e6c4895cb31f252fa929d23b332d34d64688d35090a6264466870b256e231c92992432011494e4688d35090a4e24c4c9703119934d64688d35256e231c09498ab1cd15d76b8a9728b21b30aca529975a97e65d28e4d1c93132233438592b7118e07644688129083664347b18485048208ec97a8fed069a231c07888cb08025d7492b90871182134403487b322e2494c79b8e95242e39e49ed922326c239c480c969f006209641bd9472a39323449c49899119a1c2c09491c928a655447aa5729a59e36eea5f967b91a252947d752b7a71242acc4c88cd10d23034468812931562ccc57792b72cf612040458dbb305a08f4c3097293182308cc148f4923723284441887d11325bfc71f908325424e5464788c3154a0d8c203857326524c9c8d9909b1776552c58295bd2d1a4abc9ef95a130623ea4ccc8bcf2632642ca1e969532fa232c615964d2cc165f646891bb32f96666197808b1a6a3b0c8f0567ba56e4e24c4c88cd10d22344385967b33324adcc4c88cd15de4e24c1488d10252403c8d988690e1659ecb9a8463090a490cc338c8f184660b462690ab181a62ac59990f51fda5d0455295bd25fe5a345dd93df2d76557446050f5a56e6264466938911a221a4385967b21ea2a94c8988cb2aba230287ad38931324adcc33967b119a15cc9938bbb15de46cc647982d181a62ac59995bd25fe5a349ef90f5118166664619913119655744605665a97e5aa2b5dc8d1083632844658bd12d7642b410d90092b6e54dc58296d92c5a4abc7d492cf2b425294b3250f591a221a438597351106118ca6c87cb3052121492198c30252403c6118ca1189a45c4aae93610f421e8c4658bd11d2a484c856821b21ea56dcb6c95372c5a6662b3dd867191e4e244688129256e403c611982d3052106c6509899119a1c2c6268aef215621a460698ab166641ec841986106c6490c7a498151fe6226444d887d1b7659ec7f695ab11862a942b9932923664c9c84d954b17762c14ade968d1b3a658ab3dd8ab11a204a4841841b20f60d8c7f9967b3156234409492b7271260a4841841b20f60d8c7f98dbb3132233443498611e9221f4385924311362264807981530ce323c611982d1942313457790ab181a2ccc2b9932923664c9c84d8a2b160a552cb468bbb32c6568495795bd154a072c01a95a927fa4d2ca948147118228ec79b94691e02357cae1939310524e1c9b1567b918659ec0a1934ab2c753acc188fa9294a658c4688129046a581c9ca9729080e5a54a1e995eb2c7232c5e797f92c9a4c646588cb3262659841e8943132c5619e9c488d102524adcc4c88cd321a619c465955d11814ade46888cf256e12041a69248a56f233c468840119222bbc9c49899119a21a4606812931562ccc626834d28a6232c5e792b7090a11dc23994d72e06308c650841b1f122eec8828fed048208ecbb8966f313223344688129119e4e24434834d28a6232c95b848508025c0c20d91051fda5dc411d824129ae1c2cb9a8bbb1f12328443e888318462f3c626982d19222bbc60698ab16664ca4b2691c732224764b8a8aa5294a072c7d794bf259e5b64adb968d236662d4aa551d995de3c0c8ec88d10252233c9c49899119a21a41a69453179e60b438592b72e6a21f44659329110659348e38401090a5c0c20d91051fda535c5dd8f891942308c6268c91181a62ac59999112e2a52947d794bf259e5b64adb968d2b7a4bfab37c8c3154e555cb3d9315039600d478191972cde39b48ec91bd323a552cb4699332b6e5c54a528faf297e4b3cb6c8be5311e623412892b325ba458a8d9d1b323b15dc69ff977111816446c888c39286251c43919994a56f643446754b3a94a5beac4cd8991c7e4e24c55989901162344094848108362304461823d2dfe41ec841982b2b82233c1b197692ede55dc43385732966234495b841b31321204094823d2b82230c9c496ff30565da4c55808b119e219c7a48e5d2da23b442b9976f2e0e101c83d8363191e28ecc108aa51dee607cac6832b19422ccc85588892136) (q (ReplayFast.packedGroup 6 0x20c468834d0f66134420086832d0264d47f993d12ba639e483d8fed2dea49c499f88491c864aa476a5475919e3e246488c4d177651caa6bc8d1189a499ca6b8bbb234e51d4a39541db05a2ccc9c48ab92e1a2a947818f752e96552cb468fa71182231c34188cb09a2469465087b3119a5a048558b05217e1c2c434941d305a2ccc9c48ab92e1a2a947818f752e96552cb468fa711a2233c46088c70d06232c26891a5069a1ecc466968121562c143858869181a3134ccc88cf1d1a2a944688683119613448d2834d19421ecc5e78401217e2ccc55c93d30b465474958907b2bc6090411d919b0826105c93898991d5a3dec77d92fd2b42366c611988729465a547d492cf177652fcaba5999a68a6664c078507111251fc7ac95e325aa3a64ab98e7d1fc6466c73d907b26a25e7c9e85999918e232c9a28aa51e063dd446888cf0d0613448d28ca1179e2c1460688cd166631346118aef26524abc97795a1310e3ea45dd8fa5297e55d498594311fbe350c93685fb233666642fa541da83a4d1492d91a72caa5684711980f0a0e22248af947f318262f4af192d50c7a190c44c889b1fc638e4aef4e23ae96552cb4688cf1f1232446268bbb28e55076c168b3327122ae4b868aa51e063dd4ba5954b2d1a3e9c46888cf1182231c34188cb09a246941a68f8919423244466968121562c1485f8c4d27a6168c958907b2bc6466cc4c8efb2b422eeca39570d9182232c3d9938909a2233c4638683119a5a04385886911a25c349ff92e3254253548e99735274a6344a0e887d0c521e843d18e23319d5c3646788c12712231c34188cb09a246947c48ca1192242ac58288cd10d22cccc168c4d15725c3451d983332b6552cb468fa72c36535c5dd94732b422bbc957561b96662ae451d995b2a965a34468811b119e231c34188cb09a20d343d98bcf21562c1485f8c0d189a41ec85494e924e244dc7bd8e430af616045158aef2dba3b5482c98f12c52611c9b095db310e3bd4356961aa543234408d834d20f642a4a749271226e420e7bd8e4328a715ec76a5473979e56dc60688cd310e442e98c97b4ad93233443491652d1213dc3aa97a900620a1cb64910aa9db1c2c434991311a1638e461811b08121c2c43488c7228e666ca6b8efd2ffa58cc6bc8f371be209546af4dbbab9236646dd51ffa3ee47f46b551d1a5de3e244688bcf2d2e5724a5f945b2bca3d7c82f9173216232d4982949f23f22eecb234d6b91a235ac8e891df20d2417c8b991ff216165ce55290bf15de308c4668c0d11a24674cb9969731c630acc0b98d3297e3a6ca768d6b2f0f308c60688cd17765f1c8fb9786b22f233c7c48c9118465ed49bd9667297e576c9679891322d4026650937ab2e75294b6299731941586e6488c23181a3ea4a5288cf1f122f3c46696672d2e5ed46158ca1302e52fc8ee8bbb2c355c36468847b1e1d5b165778c23181a23348ce96971856605cc6996c4b2e72bbc6118c0d119a4674b4b8c2b302e634ccb94f0f91a2046cbad8f0ea8932bbc6118c0d119a4674b4b8c2b302e634cb32510d9186072c9f8910d28913a3619c840d08de3a32936c5fb24d9495e9c9825ca75751749994d7d9f8e35f482b588594766212c74cb072d0a231c55c98e927c1622658388c71572230c55292b72db647a2b45d68b2dc55cceb0b901f2d171e14b4555bb95de56ec97b58dd9846303446692cf237663747d05105a0de5e62c91c8cb025e09047c29922a3932cccaed8aef20b54e86133983cb0932bbca105565a7122a947818f75217e2ae48d3915aa6b75554ae44e69960e2bbc9574e6382ca232c9e985a32a3a3f1c7f6906f1182134477d92b126c2398c97156c1806e540ac91c8cb1cea51b4a7c8f7b0b02648ac12cbcf2b6e60947d39389154a3c0c7ba90ab181a232c6118b33189a2ae483d841708263eec6cd81cd2d2a2bbcb8a92af2d825294ad092cf284252fcaed96ffabca65848ef95d0adbf046c23d8f0f01065b7ac9ac23b32693c3e23d8f0eb3333a649a857b5af6a623cb314fa5981a60c498c8c0d119a4b3c8dd8fa51fbd40b68ce98cd2c8e52347e858f1b0ba2ae482c98f09fab2ae4b428fd4b10342d4b4e579bacda4684bcd9880b1eb2344599968d15de56dccab8fbca133308cadb8fab2632426464788cf31ce63d4ab05881a5e25ad2b05d4bf26f7233c6488f892cf563c6c78937b2ca93c46788960b25595a1655c96db2c525e9cb4250b5a16a4bc4b2a4fc5981e3eac61193192cc230aca4f93d71ebe417c7c090b1196a48047e298809e63132c79856e391821eccb7157bb91a2230c20190c32f75602e46388c13016603c9b053cd918e4aa434188c0a8ef60cc59994769dff379c6f18ddf0d0664da775cb331dd63bfc75993cd2d1a4f7c58391a722b660bcc18902d2bb62bbc82d502da0ca5554986902ca5bf4ba4737508b8832422abc0c21b3079541e28292b0a31751d498c5477ab4251dc8c592b6a68b1a0c9a257b5a39e308cb31967b1a825ed2816d8e52cf55d16af79745205960ae8cd8f7a9f7b32847308f892cc62f3c98c521d90d24ca2b31cc232bde5b9cb3d94bf320246ec6069662a54f0d3495355759922233c7c494a528b6308c5998ab9154a3c0c46190bf2ade57947af905f22e642c465a9305293e30acb3093192b422bbc9574df7a0be) (ReplayFast.packedGroup 6 0x4f44c05969aa3ff18f43218f42b01739f42fd85f51d325e7c9a8569b919a1c2c43495d9276a3cd4b7091ab0ce65a6ac7ec8d1069a4f4c2d192b120f6578c8cd9271267e3dec35393290c5615ecc7e570d918223343858869181a2344599982d2712231cb4086832e1a15ccc05823523fe5354933890723a65cd4ac896f12aa23f2c23185a7099610042058f1121164de4a2e8e9930ad47fe85688c72a5215cc3419681217e1c2c4688c4d157247fc4688235118e54a42b986832d0242ac58290bf0e1621a46268ab909a21ecc8d28ca12f1a1064c89985d1d66323c552954b1776469cb46965527be5684c18914b118e1a0cb4095292bc61ecc2b9886911a24b0c7e08db308164f4c9c38e4d268a665c7f188493105452eb89934524b6523c7ef8d99259a13f427b92ad0c821864441887d0ce219cc8a551ff97a2471c8ff952f29da2a94bc68f03191e3dd45dd974b2a965a34adb96d929365d2caa5968d2b6e231c9e18ca121562c1497393132f6a469c8c5549ba936231c9e1978d191e234420c8ca1046a54a434196810e1653e426284cb1fbe486c73799031b32666cc358c2304363bb4b9482872da5526ea4d85fb1dbe17d48f685732d0237543e4986b31864e1cc818e5b1132226c3be878b2a0147b69b08e6f1bda20a441597e12aa2490cbb6889b0efa540276fd3c32a5215cc34196810e1637849368fe31baa1f24350986b31864e8cccd91591cb6226c76f91ed2f45526e64788c7278632842b988691fbe63046cc84fd09ee4ab432086191112220c338867318464b3ca5f967b293661f46c0580bae1a231c46088cd11a2232cc0592672ab9602ec168b3327122ae446388cd11825c34a9488cb1d66552cb468fa70d0613448d28ca12d02578c3d990ab160a1c2c4688c4d3016020c9ff80872dca5dc47b88a3b32b253349f5889911361e84c3e8bbb2df64e2446386831196134404388d101065334b4095292bc61ecc38584012ba6616cab9919b29c6663c83d56fb991e5bec44d8899118e1a0c46584d1234a54a4af187b311a236cc22b8849255245a446893d3256241ec92e8ed5267d45a692d957325a2466c69b9168adf75beca3995732b42466c84e92b6b01760b459993891572231c46688c12e1a54a44658eb32a965a347d3985d0d0613448d28ca12d02578c8558b05189a602cb958c8f177651d4b8688c7119a2304b4093892e562eec64788cb09a254a4af1980b18461c2c3419959147660b45998ab914563accaa5968d1f4e469465087b3179e42ac58290bf181a23446268f0f06c236ccc129477154a4d1492d9573310e4c647d292ef233620dc7d49661297e3a6c83d8c2b2bca477c9f699971fc622644248fdf1ce64554a4f95c31e165742a3ad6fb268a5fe4ad08aef255d540643e86291d72151ac60cc8f278632842b9870b10d23f7c7398d992e52308c3d885071112630479e95510e9a5f8481f552f90d2231cb40857323fe234411a95290d061c2cbc6952f0ae6231c34188690f8a1614bee8f2d2a0154bec8992c306c2102c9d184cb268e5074a978f111ce55076a2e9184a3ff234446395292f1a1064b8952cdae52308c96ac50711124b52a47d5e30e1649b47f186e10f92523ab94cfdf27365ca2b89d3d30b4e5c4a69bd07b1d324be49e853eda712115c1b08e7b30d61a8492e93d122b24cccbcf821d0bea50dc9f6572ba7122334b8688cb1182134446396812a52578cc058c230e161a0ccac8a3b305a2ccc55c8a2b1d66552cb468fa7234a32843d98bcf21562c1485f8c0d11a231341a6972b27122334b8688cb1182134446396812a52578cc058c230e161a0ccac8a3b305a2ccc55c8a2b1d66552cb468fa7234a1ecc8558b05181a23446268f0f1a6e51dc9a2988717763ea47a2572bb0b64d14ab992ef21522a9495b95a11776621c98c8fa51f525984a5f8e9b32ce30accb2904b2e56527ac2dd5292bc623449e985a7256241ec90d990324ba466c99f8f7b0af618a4c7e580ba432602a7a2cbcf18463e94a5f8e9b11a264d422b834d0802328446587b309a22f3c60688cd157255cc977919b29c641ec120812d29c23d141bc8aef07660ed4c2d8e992b12576c96699612c8e3f7c8ff59598f66134470696e31c2664b49b057f9979e4c6460698871196233461197f91f4a3ea46588cb3297e3a6c1e8996528626562b7dd70d0ae6231c46688c12d024e245dd8c8f305a2ccc55c952911963accaa5968d1f4e1a0c26891a51942578c5e790ab160a42fc6068c4d0b4e4ac490d93a3243261ac2de8c23154a6264ad0988726325fe47d48cb1262652941e88fa528624efcb7d54d79fc639cac12c8d111824e244638683119613448d283611e1e5c342b988cd2d022eec6478b33157254a4759954b2d1a3284af18b0527a6169c95893a31cf64864baf982504823ab269bc8d10d0613441a6840127a6547483d82410476466c9388ead08ae3dec10e8e9927da0df41bc8d371e895c36467978d119e32444609389118e1a0c8558b05217e23344348b33305a2ae446584d1234a32847c4970d154a3c0c7ba974b2a965a347d394d7283a5b9451d92b72b42574ca3a541d919e2ccc9c48ab92e1a2a947818f752e96552cb4688c721562c144668869118242fc6488683119613448d28ca11f1260b47d394d72839574e463808727fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x538c8d3915b310e5c34097823b25ea04b47f98f37106e466cc168fa71942496c5838ee3266617d474c846131265f7c5e793891572234408d8aa51e063dd4c5f968d217e28ac8d3915b1dea3034c43982d1f4e0d346508b0711962334626846131260eacb3c8a3b2d8e2eecb4b9667239e659c61190a705c6572499d94bf1d36567c577924d32c93b8e5529389157223348d38bcf217e21a46068c4d1bce3784c468fdf1b326294a5f8e9b26f66594351949f17764c64b308c2b23f2308cb238f3d300a1e843d190131dc6576ac52c8cd1bce37847ef988d181a5724c529660a97b232c3d984d1119a52f42f7901f2666578c7228e211eaa1dc4af396451c93392489c52db91963e6c41a95e3203d634e9c488c111961344ae388d10f660d54c698e772f5e4d44c9a93d0b1a7233446088cb09a21ecc43498d3267260b459991ff27122ae446883551cf25b7c5528f031eea62fcb468fa71cd25c3446088cb09a2571c2008b070f662f3c466870b181a31349a8812f25b63fb4a718bbb24da389cc838fdf1ce64bbc6cc8e451476622498c96612b9252fcbe486a330724ed4c9a95d8af934e247cd8ca11f1223446268ab9192252948ed95e51ebe417c8b990b1196a4c14a4f91f92f92591a96dc8d12712230446584d10f66571c1aa9351025e60b459991ff157239e4b6f8aa51e063dd4c5f968d1f4e3e6cb8684591d1a05942008b07217e23344348c0d2ae6466ca7191a704763cdc8ad8ff3310e4b6cb628fdf1b3247448c88e9907660de4b7451d199424e246068c4d15723244a5297c923a1634e46688c1119613443d9886926724e2446088cb0f66571c46888cd2e1a578cc69982d166647fc55c870b14566174c5f968d1f4e1164746835502ca134492d8401160e42fc4348c0d189a55cc8cd88372152538c83d8aa5048208ec09691a727a23fcc8ad988725b65b147ef8e73314636643518db317764974ccb936111321e6c3d095d920264ed470b8f44b147234446688692e1a23049c488cb09a2571caf187b331a655cc8cd835520f61004a71823b025a3fcc96d8b3323fe2ae48548aa519422c1cbe48c91189a303459991ff27122ae4466985d317e5a3485f8aa5234e456cc43982d1f4e3f7c6cc94a523a146ae8d586511e854d4683d94c123363fb480f4d41981a5a5c5e788cb293e47e4b238d41277e03a49a856c59cfa17ec2fa8e99076642141dc83bb1fea06747ad8057015641cabe4caef262d4b6e22c8e8d06aa05949c485f70bea3a6471483b325b63d940ed947b2f91634e46588352776204ca5e55c7ae1a23449e995c71cee634c8378fc702c20d34a6158d391822334ae384f50a524e249e988d10802232c3d984d10e1621a41a6939520f63fb4990919b267e4d4c9ae8ed4b19b201c7a455c7a712168c9e988d1080247fc58388c111961ecc268970d217e23346068b33305a313455c92b12bc639ecb4f8a2b194261741a69395317e41ec120968d2336104c20b927125ea3e9c77d821d0d4e3f1cae38c2320de07545528e6915de11847bd8a3b234e47a498b8e99310e5a5c1d78fa918560ef4c0b97df2cf252fc74d98cd31a65b148fb8d6b1d1a628a8ffc8c111961ecc9c484d1179e5c3485f88cd0e1621a460688d1166660b46268ab92d021a0cc628ca123fe15cca9495e330ba3accc7a92cd27122304b8688cb09a22334b4091ff2a52578c8e988690f661a0cc6298fd25964d14c2e90ab179e42fc6068b33305a313455c92ef301655cc8e390a9154a2eec9778ca111961ecc5e7870b16663f7c96a8d9918464b3ca5f8e9b32ca527c6159661263256ecad052cd991e2eec966938911a22334434870b11825c34a9498f52d02578c2b998c50d061ecc26893d30b4e4ac490d93a31cf61a84c35981522b2102c2dc821d272a090497a8fc702ea5f541b08d76afab234483d97d5075e4cfc7bd936f0c564ad2966d3452ae64bbc8cd91c727da4b2c7ef8e7325aa580461195512e2a41ec966811b2db22a94adb91a72cda5a329f6d3890d065a0446595292bc61344ab9919b268a15cc3d9870b10d223446d9836120f6580473993ed1fc55806351902f2c0250cac7ad32911994b2e34185fb1fc617d46ea862d320547fe466886926524e2455c88d1119a230446788cb10d25c3426887b32d021a0cc6298fd1d6661749a291d3069a10046488bcf217e2cccc168c4d25de471c8ff8e7d24da17ec8cd90a929c617d483d8aa5048208ec74c812d234e39b497a8ff31ed659b47fa846125960eac1718bbb31e947fe5e7982d2712232c9a292ef238e2ae446688cf1d666174c628ca10f6642fc3858c0d189a3f7c96a8c232e2a4deca5f92cf2db2602c96390a9154a469cb36968d177656da83ec6710ce641f2c05d3891196303455c88cd1d666174341968109a242fcaf1957321522a948d3966d2d1a621c5779956a3a723444659389118263141a684010d062334b4087b309a25c3443498fd268a496c99491d3129a159caf19573233620dca71907b048208ec0968e6d30163fcc7368165119a1c2c43495d91e5201a49da912723fe46aa8e9d38911961344341925b268a234420091d31cf216049638ec9106e538c2fd824104765a6c79b51d3919a5a0446595e327121344341925b268a2344c62834d080255cc8cd883729c641ec120823b025a) (ReplayFast.packedGroup 6 0x5bbc9e894e3154a07dc89b96c71d8a4d74cb397612c723282bf5d38911824b6c343906f2b8e234420088cb2e1a233438588692fd65d347f695e329c639e42b393b910d2059479a574dafd637946ee944b119a378c7ef92db20de571c8ff8b071182232c3d9938909a22f3cb8690bf181a2344599982d189a2ae4c2e98bf2d1a3e9cba68d411ba63e6c650834d210a046c5528e69234e4724ad096972cce621c77a95c9239e52fc9bd91d532ca4644c81949f0bce30ac8a9874718453506ba6982d166647fc9c48ab9119a1c2c46088cb30ba62fcb468fa72fd637946ee944b1bc63f7c27b8e7f25b619e4343906f2b8e23442008b072e1a42fc4348c0d189a2eec6a088d10802058c0b097fb26423cdca618e1f217a00aca814d419f8e046c5528e69234e4724ad099072d2e3664ae494bf23aa650c650996726f6659461192191a821d5473783e92d824da29a8c16506aa3f1c9e8821926a14ee646684f72c864c843d087a30ee219347aa8f8b1c423f32ca1cde51bc6232c3d9870b106a5a7cb5b93bb332e4d8476e880f100622643cd8fcd0f4217f4c1b99431f155d36bf592db20de5c34466886911a205947e3812d2e9a159c79a574dae1a234446688c12fd64b6c83781651f8e04bc0968459189a303459991ff27122ae44658a2b30ba62fcb468de51bba512c08d8e692b42621c6f18fdf217e2c1c55291a723925a5cae494bf305a3e9c5e78ef52cce473c1aa84f72b8e1ecc268886917765d347e3812d11961ecc4349389106a5a7c9dd99351cde204c7f993691f9a5e642df9292ae9b3284ba6821d24e264d4aec93d11fe635647b293b9211e026404b864f2b4a4efc95c983b1da25ea4aba574d994231346068b3323fe4e2455c985d317e5a346f28ddd2896234496d906f2e1a05947e3811b1cd25684c43982d1f4e2f3c77a88cd217e2c1c55291a71bc64724b3391cf1fbe5a5cae494bf23aa5e9c465974d277e591c57791f9293e35ac51d91b49e6b64d48aecff32f324a4abf5d2db20de571c468840123fe230446587b3271213445e7970d119a21a46068b33305a313455c8fa319420d34842811b025a2a94bf58f031fda1b4caf18f7529c62eecc5f8e69320e5a347d3915d0ace04b4097886902ca64d4aec93d11fe65e6479a515da2ba2f3c4658bbb27122ae4468811b154a3c0c7ba98bf2d1a56dcc168fa70da6578c7f6812f1f460d3465084010f66134485f88cd10d231340d881a125ea07dc76291a722b64c648e78ff51c8a1bd4c528f21297e3904af3937aa2bb45746f38de11c8a3f7c6cc91e9119a1a8caf351e9a6f652fcc5291a723d14576465938929c61ecc999915d1f9a118c71094c8afd72344b8692db20de4e2446095c71f460d34842811b154a04b40978f89194210048ff8b07179e232c85f88cd181a2cccc168c4d15726174c5f968d1f4e5fac73491a722b6621c77a8d61233620c4a7185e10bce08ec79b92f51fe62bbca4e919119222eeca3993193312429c8e795c92c15527658388cd27122bbca108bcf15726174c5f968d217e2a948d3915b1dea3034c43982d1f4e3e8c65086871dc62bbc837979911a20d346508b07179e21a4626806908c24ee4847949d312215b475e8d6d30de576c89493b52cce0f043f1917f239e359c1719916a93b232c6268e7328623f8c6cc8bbb33125724a5f91d526f6659490c949c9ac32f3c59991ff27122ae4466870b1182232cc2e98bf2d1a42fc468970d25b641bcae38fa3069a421408d8aa5234e456c77a8c0d310e5facc168fa7194219e43438b070f661344626913722a6390c9998fcd2f2e35842bc8e211ce640eca648f5517761bec44c931920263ddc8e791c9224d3586ae388c111961ecc466870b11a2358446088cb09a21ecc8a9821d11a25c3496d906f069a42141f48461075535866b08e7b26c239bc9c9951526d1358646888cd0e162304b8688cb2b8e4b6c837834d210a5fec8ff907127a1579eaf38dee9feb232c3d984d126663f34bcb85791c4239cca648e7d2a56118c10e83af1fea5f6c6b09072a2bb159c465938929c613449998fcd2f2e15e46b28e731cfa3fd41d7821d2a5644e47628e0103ee45747f99798a24f308ccb35515806e5452838c06920e15fee096812f08021ecc0b192f51e6e39ec0fb93611cde4e4cbfd9368a10b2344a609823b0463f1abf5c8c111964e24ae38fa325b641bc468840123fe1ecc268970d02ca3f1c09697eb233620c4a71823b1fe65e64468812d1e6e08ec09788c12e1a11648428de11bce3fcc0b286790d0e233438588691e5257640349127276a46ac9dc5085ae1a2344837812d1e6e04bc8428f37047615b4a1595d8a10b4e2446088d11f465c3422c8165069a39cc73e908501d25e7c9ac57eb82ca3f1c09684591d1a0d3489b9153043a390cbf593332f2e0ebc6b2905707560eec7fa8417006251ec9a893d11fe6356494d945522394d4615b81f722893e8e46587b309a23e6c41a90412bc643248a98fe31f454b6eae388d10802230446587b327121344466870b10d24b6c73b97af09ea0d349a8812d1e6e538c2f793331c8a4d74c8295b0a5b7230496d88cd11961ecc268886926714b6e6068b3323fe4e2455c88d11182232c26887b32b8e4b6c1a6935102362a947818f75317e5a3485f88cd0e16100443498d3297a)) (q (ReplayFast.packedGroup 6 0x4f4c83d919b267e3dec76a8e291c563c6430c4d37ac2e17d48cd8d369e3316e4bb457f991963d2c9aa8ed4a063571c4678c8f23fe2f3c465970d271242fc466870b10d23034599982d189a2ae481886d10da6578c5dd921b25be3e6c65094e9154a3c0c7ba98bf1cd25a34c838fa72b6e5fe446590312bc61b4495895c7119e15cc36992d71d3223043d984d12e1a2334385886902ca3c6479784f722de507c32793209e5f234446688c12712232c26895c720623fb446786d32436578c7cd83612a0a1b44958857325ae3c64b86816523fe53a474c8e7925be21a49998e731cfa3cbc1b08fed20de07540ed97831e1a3cec0ce81a9233643bc87683b3079a0f1c01b955328aa35a2797cfc7025e35947978f291cda545c10c8e712bae0ebabfcd5590ee25fe48d3915aaff35fe498c90a7239e5294aee8755228557767cd8ca1160e2f3c4658c0d11a24bbcb3095c9297e65947d7949f23f257745779420a28713dc8a1516fadc61dcc9705505919e15cc43486a3205e5dbca1992271c8e3c82bc1cfed2f063e1472693332a0940c6ae38c8f119e47fc5838bcf11965c349c490bf1182233460688d1166660b46268ab930ba62fcb468fa7206245bc6f18ddd1bca3f7ca258bbb2d163fe49c48ab9189a2ccc46091ff2b8e2334465985d305a62fcb468fa72062650c46587b32562632c9295943a2de13447cd88351d1e4cc4ca14ff99942608c5528e69234e5684c8391c91b325a5ca5295c9297e65947d7949f1ff2593ab45c7b309a22334385886920de5a2ccac92198f963d528b7d031305a2ccc8ff938915722334460985d317e5a347d395c7119e323c5838bcf2e1a42fc60688d1189a4b6c650925322de608c5528e69234e456c90c98871dea1f2c9748bbb25de5fe498c9661214e473cae494a5297e65947d7949f22ca47e4b1e8ee2a4335a3464788cf160e2f3c4658c0d119a2eecadb990726324ad48e790a724323f8c9cd967b297e572457799889dc74724b23582391a2046cc119396a2df4e2446588c11572313459991ff2b8e23343858a2b30ba60b4c5f968d1f4e40c496d8ca124a613448379573106e5c3451d925b121a233c2b98c8f0f662f3c85f8869181a23448b791910f9653247aa92e917763a642ef960108c6226497796dd1ce656dcb6c905922b65fe498c90a710f6473cb308eb9294a572486694bf0e8a5f2c7d78f831d7640ec909516fa712232c4608ab9189a2ccc8ff95c7119a6174c1698bf2d1a3e9c81892db1942494c268906f2ae620dc8cd970d1476496c64788cf160e21a460688d122de046cc4498871dc64ccc2fa99732aa23d245dd92b524324962cb9ce99179e4e2455c88cd119628acc2e98bf2d1a28ec468811b31123bd4606988703522434837982d1f4e1ecc2688869189a118497c83ab1b5a4f44ac4967932e64864171936122fe3b549da9020b2e723345e78b07154a28ec85f96c72cce473ccb9516f91824e2455c8c4d166647fcae388cd11966174c1698bf2d1a3e9c81892db1942494c268906f2ae6466cb868a3b121a233c2b98c8f0f6621a4468907b2aa20d8c1b2960127fa3fcc9998bbb311261348b785f5270a38a47f192192ff149663a5936125c5494ec5f968d119e15cc64788cb217e23342d385a325624e8c90c85bd17762a948d3915b256b51cc98997f8a063571c46788c111961eccb8688cd0e1623440b29031256a13dc46788cb0f6636cc2b9938909a21c2c4348f9b106a3a3cb4f925326c24ac473788990f364cc49b487a11f3e384492c8618a56b328495a88cd09ee4f4c9588fc7325a41bc70952b5a56a23346f18ddd1fbe13dcbd395c7119e230446587b31b662eecc168b3323fe4e2455c870b14566174c5f968d1f4e15cc6478b0709a22f3c85f8869181a2344626906f24b628ec99a96e32d164b8482c98f10c324ffc42e96b90f46456c73286711e1e3ddc98c8d99154a308cc6e94a51e165b1ca5f96fea063571c46788cd1182232c3d98db3271221a42b996012e1a05948ff84d111a24b6c1b097f720624e2446688cb11a24b6c1b088690f66233c2b98db32c024ccc786919b20f6134483785f51d3211641d5821d1f0620dc6ac5031a0623f1a95ac16509ee1ecc43493751eca4ffc7089320a0634e244688869119613443d98165119e36cc2b9960126664b6c1b084592dc204b4097811b233623441b08165119e15cca1592272efa5b44bcc8ed11a723fcaa15c16504763cdc7f995d92f3250aab70c8cf119644dc8a99797043a0ebc6b283ab286e51841ed83e924ea50ca6acc12d025e11641b0816525f257649e88d592dc250ac87e867320615fde46788d127124f4c2d192b120f63f1cc35921923364cfc83791019ef638ac73991012fee4ad296dc8cb0f663e8cb4f92b0ab8f47fc58388c111965c349c490bf119a1c2c4348c0d11a22cccc168c4d15721004ae392db20de5fac73b8eb72f5e13d49fd8e930a72308c51d8a4d306662fcb468fa726a23fb4a718bbb32ce05947e3993527a1659ecb388cb1fda1ecc26888cd20825c0c3b8901d1fce4ccc7398ed11f9a3b14a95880d3199659e65094e9154a6224c438fa932ce28acb63535196662ae4c1998bf184639dc4688401160e232c3d984d1217e23343858c0d189a28acc7890591776641c8ad8fa926a20d34ac190851e6e) (q (ReplayFast.packedGroup 6 0x2344599982d189a2ae44658bcf09a21ecc8ff94d524ce241c23b84731456617490b955d317e5a347d393d91fda1b443698bbb2ab21f2c3e2921b2e6a1184c309361194239dc75b97af09ea308c9d28d891d261e843d198730f8a32843e593612aa22eecc168fa711961ecc9c484d1119a21a4626906f03aa28ecb04942b11a23d8c3ee919b082656c47bd8e451cbe5a4c3b691ef0edd50ae647942b233620dc9e2987d311251caa15d06f0ae623346268f7b0c1e50ac3518e452b6150ae51d906f11964ccc78685bb311251cc989942b273561ceac1987326c2232c3d984d111a210047b187dd0fb61f648cd95b11c8a397c99990f90d0e19e4c008e8925224ef494b50f9a33639147bd8e9921f24c84810954f1dba44f2c39cc8f30e62c1c74c8aef264240849578fd32be2641ca1891652eb961cec3988cd2ab25544599938930ba2ae4c5f968d177656dc7f68c0d11a231348cd883710621b5c9e7901317ce0ff473495a12db23ba498c8fa9259e5984c8658739ef61a1c33c8539242628ec526987328e54f6646088cb0f6623348ff94d511a2499c90b93d9265544068809136a42f230446587b3119a47fca6a8a2b11a2499c9c484d12e1a1c2c4348b33119e100490b8fed0da25564aa897032e6a4f3c8cd952520ce4fec43d88812bc64ac47109331295e3f342fe85f71e863cf479f8fbf09ee4ccc3548e48a0cf60b49c4985d157262fcb468fa7160e233c7c488d108023fb4aa893cf233632844658bbb192242fc4668869189a51cc8ad91a7154a419cc7c8eb70a726212c7ccbcf11962eecadb982d1f4e234446784011fda55449e7919b0da223344348c0d189a4e24af192b10ace38847e685f70b824a4c57792ef255e5b64c7c50678da213447bd8e212bc6419c27a87d523d64f0290bc8d1119e10049c48ab91182232c3d988cd23fe5354759985d24ce5c343858869181a2ccc62697710f3a2eec90b95c719425abc57792ff2d1a501c9ae93891182232c46691ff29aa617455c8eb316662344b8696af15de4bfca03968d119e571c1a68f8919422eec2008c9124ce134485f870b10d2313434191472e6a51cc31699571ef6469c8cd8aa52b524f3a9aecb07255e641cc7c90a71b324deca5f95c93312469c55281cb006a56a496e95030e825cd2a92c6830c5a3deac7cc8cf1f12324460688cd184651cc7d495a131f24deab57c8d1119e4e2446694d52b8e3e24650870b11961ecc3ce87a3242e2eecbb88c91145661749338bcf217e3034c168c4d1572067c51d96af033e41bc1a6847308ee53549c484d1119a21a4c68817502ee5cd443e862f0c5a43347bd919b10623dac1d5934d1d720f04a3d95892a4a34ec9ae8e72ad5f2c1cc5f968d1f4e56dcb579887263251cc8e790a726f652fcae498a52cc234d46a5967920b22bbcc2056af960e28acc2e8ab922b6622482c8a4d149649ec2a996af313d571e46587b327b23e6cb4f9996a3ff4e2485f88c1119a2cccc168c4d157247fcae388cf191e40c49fd8bbb1a6e415c6be9389189a60b459988c123fe571c81897af0a5223349fd88cf177634dc82b8fed10d215cc64788cb0f6613445e790bf0e162ae441a8e8f0f8a537c9a18f4f1e5a2264b8c933326aa19e4b1b8a3b238e60ccc5f968d1bb24ad46e595091fb94d569c488cb106a4d547bd8e73101a44f26becca129d22a947818f75317e5a347d392b5234e456a7eed3d31f993766c198b331572456c5159058a0af34dc7f695c7119e40c45dd88c1119a4fec611886909ea4dd475b8e932f5e39dc2b98c8f23fe2c1c5e7970d271242fc60688d1166660b46268ab902ca116c51d9833317e5a347d395b720ae60b459991ff27122ae4b8688cd2062571c46784f5147660ccc5f968d1f4e23049fd8d371fda2eec61185292f5e376473b8dd70ae6323c46587b309a22f3c60688d1189a41bcb048fdd29d20d847349889320e4c647d494a51afa23441b08ca103b607542b984d1119a1c2c4348c0d189a212c426916d1d9e1e843d1987d23b63c6446897932a3a104c2039695259e183ca5f86712bca5b0c7af96611bed3c6678c93331f161a8c3b195b09afb54149998f191c3654747bd954d1c5650ac7395057a0ae3d9486b90fb1afa021c08d93d11b163ca47f88aa51cd262246c392d914565b6cc8396c71f5265845779321294a5524bc38d6d2c5e52fc73e8d6b1ce632843e28f2ca8573b7489e4f1991a20d84837845b1e1a17d48cd8e9925f25e127eec8cf0ae6232c2688869106a1f149aa8f2d1ce64cccb1a913d1fba3c643074d37ab8e233c8188bbb1182233475b8e9327f613d42948e77191e47fc46587b32e1a4e2485f870b166660b46268ab930ba62fcb468fa71a6e50acc169389157223344658a2b30ba62fcb468fa7119e15cc64787b3217e21a44688c4d20de2434b048a3b228a233c46584d1106a1f1475197f8a28b328423092b522b6622482c811b272e292ca4a82411e6e154c05994cd01de57f473890fd26423a0caa7542bb0462a948d3915b256a32849dd880f268534de46088cd206221a4ae388cf09ea4dd475b8e930a525ebc73b857323fe232c3d9938909a25c3446881651b66116cb0093331a6e41bc8138f6521ae35f404393d327a250ac7948ff11f9a08648a292272ea134de46897f906c234dc467857311a2) (ReplayFast.packedGroup 6 0x391eaa695591e9239343c5877108c6391c9c484d11f361ff4af18f7b1d6e5ebc27a91890a724cccb9391410b6e413a723d73927a60f7c723964311a204bc9e993332f8a5e5ccce52d7919a47fcada8f6128725e3436886d30dba15cc460938909a2234411a970d0e1621a481795591e92226444d878b0ee210649cb97391d9a5ee49e9812f06c64cc4a668ff325ea39dcaf192d725be457446686a3208649e28aece4722ba118c3d98e47266639cc81397991b2a3e4a817d5511d9950e67b085732b6a230446891ff046a5c34466870b28725e349cb973927a640bc20583df2f025534b6893871da238046ee97af2742118410d8f329c0347fc46888c12e1a56d47b09439046a4e5c20c97b92e7240bc20583df27a65e04bc688cd0ae655344348e4d270e5b447688e0117761c2c3d993332efa19ccc1f8837202560fe3cd852d0a524b5cc818e9908c64de2700c12f27124f4c2b987b309a2233438588691c8e38c47008ddd2f5e4e848c894c91d32118cc1f92f522b938069998e732f2e43b470086ef043a4ddc7a453a18f6608d49b08e6f27264da49db80372c224e8495c578191a2102c8ff978d1942233438588c10ae61eccb8688690f961f249b08bbb1d2a1e6c44c889b108e1e84bc0921320264ccc7c584f70c9a5922909c8cd0e1623043d993610f361e8474a889b11322ccc9c490bf30ba2ae47598aa5234e59b4b46982d23fe5e345dd93df191e15cc2688869181a2344626933124263b746f18ddd31ea512c7ef8b0722b64724c1895551b753b7626893310f421c2c3d993612726102c99985ef1f9a43b434180371dba102c4348e31284e43fc768872125725e2c8404edd9ce63f8c70093fb1dba1bba809d70d119a1e849c488312026234446091ff0ae65e342058b33217e617455c8eb3154a469cb36968d305a4f7c6478ca1181a31348748ec90ce21a0c9098b0722b64044c188d992cf652fcae491c92aa93b267648e9908c24de2bc0d45d2f0140be46894392e7204bc9c493d3166642fc466870b118228acc2e8ab91d6647fc11a9397154a469cb36968d2f1a3d84ada970d305a3134766955106c6533497a8e7717764f7c817952923224ba47aa94c91d3241c485f985d15723acc8d3966d2d1a23345dd915b305e3034c1884631d32323c468841909a221a4837968b24b6494436d85df1d721a8ca19882504360eb275cca3b113622645838ca1217e5b7473996c720ca3ae443d985f2f6940beb8688d123fe08d4a1c84192f723b341b18ff32e7204bc97a929b299a39dc7b0978d119a55449c493d3194215ccada88c10f661c2c4348b33205e20dc41886e12bc235dc9e988cd0e1621a4837968b033a523c7cb86a324ba20847298fbf30724d847a1967320e935de86c979915de07346bb94972762519c97d86471e85525e466870b11a208d49cb9389160e5084606978d1d9a55445dd90bf30ba2ae47598aa5234e59b4b469957306221a43d98e772bc260b49ef8c8f189a525c6f38de12ede394c7ef939b105659446cc87a12cf6404ca5f95db26b5525ebc68ecd2aa21c2c4688235272e1064bdc83631fe65e6443487b31cee57842b99333292e40143f090712e0a00dc8ac80e926c2597492b502fa712233438588c111a247fc11a8f612f1a5544b9c812f299a5c341b192f508325ee47f993d30ae656d43d984d110d240bc72397991aee118483880691d325e5c87d94af26664f2ca334eb988c61ecc2688eb9219a5824749877721fa3aec46e913f0e7e52a48f88edaa4a315cc3d984d1119a21a48178e46ace71554b044f97a66639cc7158ec8abc350ccc358ed126c239bc9c995e126d1391eb4593331e1940be351902f2866391c377573991a247fc11a84192f724e5cbc68f610ae65c3446688692b8241ecaa883631c9a4e1c7f98fad29ce55049588e2ea8733d84ada88c10f664e2426891ff119a1c2c43488d11f3620d4747923b0f8a4d8474a879b272622643d0943911a208d4200973927a604bc7cb93d3080208d4137967324a23b440fb803727a24da473b918c9f2f43cc1b890bd2bc239dcb805439a8721e842b9951f2a9a1c9440b88151e9a413aa1cd43927a64cc47cf976910523e5c7a454399f3623044668f6124764d843e288351d1e15cc46891ff046a440cb398ed1287243c473586792c115c069b48e6eae732344200823529823ed41b896729ec347fcbc688ceab6b230446891ff046a5e34ada841906c23f0496198132f725f84bc98f60af8b233c2b997e11c9a234420c82352f265ee49cb93332efa5e5cbcc983f1fe53d8646785730f66134446688692a42461474c945d23223d8436e95e32f2e5ebc9994f61919e15cc11a870b1b665534b6893871da24d847b093932f3e4edcaa955b5919a23048ff978d119e3e6c91d95b52f8a485aadac8cd11825c348ff978d119e15cc43487c51e5a4e247cd883502ca234411a845b2b6a578c75b97af1d264cccb9c93d31f8156d69c48f9b119a233c91d93610f8a20d4747857302ca1ecc26882350e1621a474a879b11321e84ada88cf0ae6233443487c51e5a3e6c91d9361106a3a3c3d984d10e1641bcb8099592ed250e485c87250b72183aadacfc727a604bc09693311f3e43c4947821b1da24114762826b2b69485e9fd8e6ea3ff5c349c490bf118223343858869181a)))) (q (q (ReplayFast.packedGroup 6 0x5c7c9a391c7234e4e6cc5f915b2d1a60c4c17910aac7b30347d494a5119a59849648c2b2626605ca189974acfb50e446895b524ce5354466870b0f8a59f2aa6c8d12b6a241c8ff8235119a1c2c43484011f96536296bc8d12b6a241c8ff8235119a1c2c43484091f965362a1cd1ff2f1a233aadac8d123fe08d485688cd0e163034599982d189a4e2455c95b517a2471ca1c92d719425e349cb8c8f154a3c0c7ba954d177658f46f18ddd1cfe3794a258fdf2aca2334b1e886926515596c5f8e692d1a5594ad096c9310e4c6461198dd1b3252cab1ed389118250e48ff92d72f1a2eecaa68ab911a208d49cb8aa51e063dd4ba58c8f194242b4c1695b517a2471c85f88cd181a2ccc626963d1bce37849cd91a72cda5a34adb96d931825592b1ec8c1287247fc96b978d17765534466970d11a208d48c3939708325ee46478ca1215a60b4ada8bd1238e1c2c4348b33189a58f420597e12b8240bc1b1812f1fe639b497a8d6f27124ccc341976d08c618b4313821b0bea40cc26290d91ce605d48c78827075935beab28cb122ca0e641ca806300ae359487e819d1ade41cab1ed38926662304a1c91ff25ae5e345dd954d119a5c344688235230e2ae49cb8aa51e063dd4ba58c8f194215cc856982d2b6a2f448e390bf181a2ccc62690ed234e59b4b4695b72db24d1c583915b2aca4c648b291cf2cc258f4a7d91c92d454d1e2b996810d0654a49d184cb09824d1c739554da5ae32848ff978d191e313446688d10e1650e41b097e12a9a50746f18ddd1fbe42b4c1695b517a2471c6068b33271208d49cb8aa51e063dd455c970d2b6262fcb46944b1cd25684c438d99294a2eec98c96612b9252fcaf291df160e5e9c73f90bf1456469c51d91c932765a8ca4f8d6b260a47f483491f720be308c8b996c9328161266068b3323f26124b5155b190d24ca2aa6c57310d251748c2541da3fe42b460695b517a25c34a1c92d72f1a2eec599938911a208d49cb8aa51e063dd455c88cd1182461c1b097e1283a62fcb4695b72db22c1c9618c8f194215ccc1691c7217e313451591a71476456c98c91cf2cc25294aa694390ae62334b8691ff11a208d496b978d230e4e5c1b097e127124ccc8768037215a3034ada8bd117762ccc5528f031eea2ae4460941d317e5a34adb96d91f8211646478ca1305a471c4348c4d2b6250e43e588c10f924d8442691ff215a3034ada8bd12e1a4b5cbc68bbb16664e244688235272e2a947818f75157262fcb4695b72db20d846478419194260b48e38c4d1d024c4cb6394952cf23c4c1088fef307a36246d855b1adba39ccb6384c11966459490d87d71cee3adc27a95b127a20c2415b8217246d5536aa691b511a20d846509313104e5b1cc1e82112cf146d6b6e96c732764594c0b930b2c7a52fca4f8d6b15de46d2a0ec57310d25a043419529283a4e8c9998dd5099637b49a394d6a30f234420c97b90ae621a49e985a32e265e4c27a836326ea461a96bd4390ae647fc856982d2b6a2f448e388c1119a1c2c43488d1166631349c48fe10f8a4b5c6478f2d1776391ca4196f71d9a1024aa68817102a5594b969691100a40047478fcd1f1a22647a19333216e450a766d6f7119a21a4a1c87c51c8e520c58392d7177615cc7968c8f23fe42b4c1695b517a2471cb869389217e23046068b33189a2ae476691ff11a208d49cb4ecd954a3c0c7ba98bf1cd25a34adb96d91d9a378c6ee97a728963f7cad08d9914764c64a5296612b9252fc8ee949f23f25cbcb515565a7122ae45528f031eea62fcb4695b72592559498c52c9981a5b6496488cc9d9b1f1443485731e5a4e2499988d1046a3b349ca836307420e8c09793d125ea39dc7b087c510d215cc7968ddf0afa52c440d91290d42553c96f941f1e613d8673997dd20de41c2b7bce4728721f142b988cd10d22344b7b84092a9a3d84b968f48adef4f4c46891ff046a4e527b0c8cd10d250e43e28e4729064b5c5dd8c8f1fc247fc856982d2b6a2f448e39389217e30345998c4d15722a947818f75317e5a34adb96d91ec253f68d3915a9c8f233496b8bbb28721f1443485731e5a323c7f093891f3647fc856982d2b6a2f448e3970d217e23043858c0d11a22ccc6268ab902ca391ca968aa51e063dd4a7e840b2a3e5534b7b8ed1102e20547c88ddd243a13dcbd7944b1fbe2c1cc5f8e6927465684b4684cb310e4c646cc9661234e5294ae491c9297e5a8ca2d91f9293e4f5c7af905f22e642c465a930524025a448fe8e8f266247dc7a18f3f18453e464348f2d27123e6c9998f9121da5f74260906f27463f1c73b812f025a4112a7ed1ff11a208d49615849b092576ab63cbd117762ccc9c48aa51e063dd455c98bf2d1a56dc58388cd2d8e476c51d94a531124c648e756c797764e2485f8c0d119a23445998ab9145628ec92796c72aaa5a8c8fc9817297e57947af905f22e653f4858552d91a2046cbad952c9c8f47fc468823527a63f0296bd78d23fd53ee60688cd23f2605ca5f91d529f66592a1cd1ff2f1a233a7b0d3192593473cb3096632cf6429c96455b5a3fe5c3446088cd0e1621a446884d12b6a3d842b994390dba1b64bc692d70816391c46892d7081623348ff8f6128725e3436986dd0ae62304268970d10d255443e2921b2f5e1064b9c8ea908c24de484593ab2f2d) (ReplayFast.packedGroup 6 0x21a4468811b039656d41998fed048208ec6af836520f6466c938933f1c864b749ff8f710e564d4c341924b1da94d4e463982325ea41bc9ed8ed5232e4d4c81252dd91a2232c46087b3271213447f6811b039656d41998d5f06ca41ec938933f1c86466c71d8869081200d496e97431d5e4d2c88f88c71af241bc925951b285e04f4b2f90cd0c3a543271dc0352b6a0ccc46788c11c76233c01a833311a2232c854922129aa00d40e583331fda0facbb89593224142a646780350666488446790a911a248e4100811b081200d40e583331fda521c6af835901a25d4c83d8f73027a5cec6d095fb05265eaa953d2a711a1564e46782010812016c16895931e6d56d646895b511865b7ca6a8d4b046a4e5a6a5c8cd2b6a352cb6f94d52f76323c46888c3081200d49e481cb154e2ccc626938915723c3c7968e792b7a3c3c46697fd1e5a532473c88c111961ecc9c484d1179e56d46a596df29aa5eec647889b11322344461811b154e21a4599982d189a2ae4c149985106a160c7a788c7160e5d0c04193ff14763cdc71a98332db6372cb1b98bf238e5a345dd92b514566202adecca1272e08ecade8ff314565d2cba191a731c53cb6bfe8f0f1182232c3d9938909a22334ada8d4b2dbe5354bdd8c8f1136226446888c3081200d49e491970236072c553870b10d22ccc6268ab91e5a3284a7495bd2e96469cbad8d7b1af24ebc83d8aef21ae4ffc8cd927125fe501c8378ea32d1a5864a4096091776472cc3e995727f95d6eada8aa727122ae446688c32dbe53547968a2b234e56f4ba588d1272e08ec6508f0f1a965eec6478409006a4f240e58b33189a3fccba198e3918e2c14aa598e315de2eec85590b52d1a501cad092b49e5b5ff478788c111961ecc9c484d1119a56d46a596df29aa5eec46888c3081200d49e491970236072c887886930523cb491d88c726c25d0c04393972727232c41a8fed04763d2c97a90d720de563c76a57bb91a2230c20480352792046c0e5931506e65eec8e09742affb3c3c46088cb0f664e2426896df29aa352c46895b51186102401a93c90236072c55388cd0e162ccc6268ab90f961f143e496332ffa32849b08fed24e24cfcade93931c865d2c5dd91a72eb62344461811b0396363c2048035262a430c8e0902aaeb7323c6af8d79275e2bbc86b92ff280e5a34bad938915725d2c97f968d280e232c3d984d1189a1a0cb728ed525e24c4ca3992f7308d5d6e8378b071daa520495793132d3a4ff63a494729abf08ec01a8f371abe4ff2787c8c111961ecc26896df29aa352c46895b51186102401a93c9232e046c0e588cd0e1621a4787975b1092213404193ff258a41ecb778fed0476466cb0f93151ea63a8ca4391531da241bc76a821d22ae52c4413950f25515b7e6a588d12b6a230c204811b119a1c2cb6f82351f964904468847b2a595b7eb6f8c8f1a9656d446188c1119a1c2c59988cb1d4e234408d840908f63c3cbad91071fda5dc2753d241119a232c7538ca1154e4e2455c87b31456469cc2e84d1179e2344461811b081200d40e5910f1b1e1c2c4348c0d305a3134aa887cb0f92665c9b08bbb2d0213d49fd8e031b122c1cc5f8c231fda54c4857968d2c5a4f3ca8192d91f4e56dc8cd8e452e2a63cc9f194a51476456ca2456df9a962344ada88c3081200d49e4811b03962304466870b10d24c5486183732dbe4a9438592410e161f2c3e4999726c239dc7678f372a714a964658235254a3f2ca6c4ea78e161f147aa4d4b91a256d4461811b081200d40e588cd119e4c546a594d523825d0c1a6910720f637c40fe82552221352eada88c3119e4c54b6f81cb11a2046c6c78409154e23343858869166660b49c48d4b1cfe568c75382351e26485470c8ed11d893a9e55c8aef1d4e2f3c8e3985d234e4bfcb4688cd189a5c0c6508bbb2b6e4b226a5d5b51186233c98a96df2712072c468811b1b1e2cccbc68ab915de3a9c4618aa730ba469c97f94072d1a2f3c4658c91119e30344668c4d2e0632847c48bbb2b6e4b246a5988d2b3e5f7c9f1930b25ee655cc6a9473263236648a3937b160e52fcb6695c8a3832344041808723814b264678f891922303446692c92db24c64cab92f12602427c7ef95a11b324abc9bd8b07297e451cbb256df91a20d54b6f55b5919a1c2c46895b529aa499c7aa9389157259f45528f031eea5d2caa68c8f119a50e4b868bbb1bc637747ef8de528962304bd788d12b6a499ca6a91ff215a42fc6068b33305a31343e587c50f923284ccb8bd1238e469cb36968d2b6e5b646cc94a5239221a499451c9960e456c8e495552b926124cba567d919a234420491ff046a1c2cada926729aa241c7e58f54aa9b2334ada88d123fe1c2c483823508023f2c43494d8ae1b50e446895b5120e47fcb8688cd0e1621a4aa6967d25ae536446684190ae608d443495511fb6517410d983ca5af56d4466870b10d2536446891ff2cfa10646509389118250e4aa68bbb191e4b5c5528f031eea56d4483926729aa08d4856970d217e30344668b33305a313455c95511fb637b475b968127f6118458398bf18465a34a7e821b26f24f7cc18982f2a6e3a64b1e931920ca2f442688e030dba3dec5158539149a61e26f6c7c90f964ccc6478aa51e063dd42b990bf189a2ae490d92b1332e37b48768bd11fc6)) (q (ReplayFast.packedGroup 6 0x21c9ff808311a211cc23b926729aa046c204803503960ccca66947d2bf65354468926708ee11cc04180870366230451d947d0ae6219ca6693893066232c3d993ff023600d41998ab91fda0f9479b91791c0639e469f90550b4e4da42e685c530f623042688683261217d430e9034b0f7231c58398bf30f557ee9e7919b244257ec463939d2eea4654afe80ef118e15cc43384611aca43dc6a890191ce24ed489c8e7d2a164c8481f93caa793363c88793c9201a234420480352792465c08d81cb221e363c553847308ee499ca6a83e507d63cdc98a8d75119e323c9c48a3b30662bbc55c995b25fe501c62688d122f2308c7d59715294a5a34b6d88cb179e00d40e583332916118494188c10f661344c14930927de3dac6d686251b9a57b4b2493b52b354a0e9418fe1177665a2806d39d28be35d402f8dcd2b364fbc806554591a2102401a954502363ce488695b4a91728ac6118fab27122ae451d995b30664bfca039715119623043d984d1066631344638b05215660a49f792af19423734ad095a3291557ee46588c10f661344341952931866034b0292b12c2d51f601a8333119e488457788cf04022344a66811b081200d40e58333271208ec79b947d2bf603448898ca120ee62b49cb4d3f9a7e53544658f9b09a220d486487b327fe3fb47019631256217147e68e991d8e589aafdcd3f1196102446782012442034485e8ec72bf63fb409e8daf1f9e380c73f92daad0b3e6c7b390deaa8b2ccc9c48ab92a8a3ce446096851476656c465931f304260d4b469833160e2344953926729aa38ec60795b515de4abc0e580351e2e219c46598c322c65e84a6e87cb1bf1458e9c488cb10ce072c01a8f1720a216ec2e09163106a57d47e651639942446cc168fa7066623446268c231f565c548b18d432b965a24ad09887320252fcb3d9221191d458e0e5803522360cccbba91951aaa39c298fc7b310ce2344953926729aa046c2048035039656d4199868331864c7c6c7910f2792465c88f911b1e2e354c8b18e710c4a3a0cb6a5685919623049c49545179e2344953926729aa38ec607811b006a072cada8b33305a313455c88c7160a42acc149919318632846118fab263e2a9c6c78a3b32b6552cb468fa72e2a2ae451d96db306600d4515911b216a568c57795a12d0a65ea98fd529263e3c5c9c095e29e73551446588d1254e499ca6a8e3b181e56d459993891572090411d83e507d6230479c93892a8a234495392672b6a60a446391f5247d3ce66508a3b30663ce497a939130963fb408d8409006a072c199817502ee630c7b58dad263e443c88f911b2bd9612e58398bf11963fb4701987b1d9614b4b764f39a7122ae451d995b119623441208fed179e499ca6a8409006a072cc168c4d118e552c85599192d1a630c7d3931f154e2eec4688a2b1e72612c98a8c8ea5074e2455c98bf2d1a2c1c65088d10476090462691f528fa2bbc957969d1d432eec84c587bb05a5a347d38ca111a208ec1208bcf189a47d4a3e8f37191e481c0778aef04263dac9578bbb334261ec84c531f9c061344a9492b11e2e4d84737931f1d41563e83796e2a47f232c41a811b081200d40e58fed048208ec79b92f51cf24e44460906f09a21ecc91f948721921aac9b08ed52ff2563c887554591a24a9c9338e3b006a56d41998b33119e551446588c10f664e2426888cf11a2046c2048035039656d419988352442090411d923f0d564a0c97a91f527223cdc763906f2c764c52aa2cca124422bbc4678c0f11a2102401a81cb06664e24120823b14765514526949524f63abaaa2d39723ea51f2757cf1b2af94a0e41a88c70d064a0a9cbcab932b660cc97f968d280e233c7c48c91179e234462688c7160a42ac95795a11dea621ccc695db145658a2953c8d1254e08d49cb52a7a54e219c71d8c0f11a2046c2048035039656d41998b33305a31349c48ab911962f3c757808327fe021c4608a3b09a21eccc19939729d2533411d8f3720f6466c2098417267e49c4721821d2a8a231c58398bf26ae608c9c980ef25ea5a34647906f03aa32848998aef1f4e4b8c70796171daa4abc74991cb31224c4cad08ef5310e389446380ef2ae236cca878459104e43f4a208dc91da237d446d4e25b31a576c82d96db154e3dec2dd8e24aa8b23043418ed50af63decaa285eca727232c46084d11fda08ec91f92f50d56435c9c9906f2ff2401a757c8cb254e219c468811b006a072cada833327123abc9a5906f272e53a446084d10f66357c78b8d851af241eca17919b2672632482852a7919e4a9c46788d1023600d4ada83332712232c46084d10f664884120823b28f6020c9ff91c1262a51f44638683254151ee46795b5066600d491088d12472080408d81cb069a41ec20b88cf081200d46af911f28f6444a941c8c7110e161494198c52cbe443a71dc8d102361024434870b1c7608d47e594d91c76234411a93969c7738ec01a81cb2b6a0ccc46888cb11824b74933955d118e4df4a6a92672aba231c3d9870b10d2046c204803503960ccc7f6824104760f941f5977122e2380c74a92f52236448479c87270a5a4f6ca0182cf1aea486c815825910a25104ac48d552c254df6a0d81f5059e4df4890959b25ea06ac9ce940301de354423097daa5bb4e5c46588c10f664e242688e3b0e16) (q (ReplayFast.packedGroup 6 0x4f42b8fd71f11963fb44608e0311a263ec8bc852d2dda23047f6938931f62344c8c88c72e3e219c46587b309a22484aa288c308f63e541b0907b2336398cc3256b9848208ec97a938923ea4c72c32d3392ae563eec168b3327122ae4aa28aa51e06230c85f956f323262fcb468fa711a2090411d88c725ea5c7c7f688c1179e56d462691f51e6e39e4c7d931d14766224b438ca130ca4e24aa288c31fda2304b8f88d12b6a646446391f51e6e39e4120823b25ea4c744658e0331f65a1ca66857310ce1ecc268870b2d72665c8b886a10f9261ac99693870e561e8c8ac88511cba396c10e9801240e466c1f291011f5a4cd4c1d5865981e2eec84c56879196380c3d984d10f8a20d4b4f93bb1026200c9b09631256217c42e19768a63b3cdc73c88cb0f6613441208fed0666080485e922325b6118407793db263a0df4b439270b1f72344ada9919118e47d479b8e791f5660b45999389157255145528f03118642fcab798bf2d1a3e9c120823b25ea2c1cb8f857310ce232c7f688c11c061ecc2688bcf189a11ec6d98f9531f60a847be845b1fe241ec94d8fad30e2323c5778a3b03b610f48cd81cd2db662248a98ea320b63bd410e8bbb30ca3284a878413232664fc6f48c0f2b025734ccb82d11b7a61aca0c9552b0cb232c3d984d130ca5fe69b097f8b2335c7c4658fed1182380c3d988d1047609049c48ab92a8a2a9478188c3217e55bcada8b332a5263448d39919228e4f4c09693d1268a56648fa90371fda230446587b32e3e64646118b332712551446190bf15722a94781956f2e96469cb36968d305a3e9cada8fab2156234411d914727a247d458296552b4265e45e78ef527a64d1448398c519421a0c43384d104823134abc979f2672323c9f6916517764bbca528c0f23b65b6469e8fc4a06f630cccb944597764bdac8cc867323236cca225147b05a2ccc9c49545118642fc55c8aa51e0655bcba588c12e3e232c8d3966d2d1a3e9cc628ca131a254a43418fed1c061ecc26888d1047609045e795b5189a451c46595290d0615cc43384d111a208ec1208fed08f63ab41b0907b1f76613481b9293233655cc7bd85a70c3e62a28a3d8c326c258c4ccb92b10f2600dc5dd8c0f268a53dc97b92f508c247d492f8f37299a5f5c8a393db01de0ccc100930f24464c7495c8e71052e4cfa8a3d09915de655a97bcc23305a4e2485f8ab92e9659b4b468fa71f56303cb8a8bcf2b6e232cc628ca10d0642ac1998c4d160a5954ad093192132558498792ef334621f4956571f9182234411d95452b6a2cccb8f890727a24bdc02d88cf0402234411d82410666378c38a8889248e55e48a3939ea5ef47d4463571fab6a233c4609545154a230c59998fb2e3e4e24ada95451186230446798fb0402324446588d112422f3c55c8aa51e0642fcab7974b166660b4c628ca1069a3e2497b8715228e22242838c0f248e3bfca9993bf234e471cb36968d11a22f3c46190bf1666313457799571dea621c5dd9992a5ef234446788cb11824e24aa288c3318a0d3465095b531f6080464887b3047609045e78ab9154a3c0c85f956f2e962ccc6268c231f56363c97a91f51e6e488c57792ff280e5a3451d96db25ee611c77a997926f652fcc809887181e21a4ab58bbb1f795c7e7a58a3b179e4e2455c8f03217e55bcc5f968d1fda232c51591a722b63bd446796b71f1223441a68ca1305a3e9c120823b118e4bd45838c910f66134462691f508c23cdc73c922301de2bbcb8f93170d5a653cb33998d24e24c34607989325b263926f1c8cf11a208ec120957923ea363a7a5d82d16664e2455c9545154a3c0c46190bf2ade62fcb468fa711a2090411d88c725ea56d446782011fda2f3c1998c4d18463eac8fa8f37217a39e49118a3b2db6622477a997915de4b6c650937b297e2eecaa452db9196380c3d984d125b63d2cb4f8de320924d84b188037257140d68b090349b1f4e244618ab9154a3c0c85f956f2e9660b4582954b2d1a3e9c7d58c231196230cc628ca121562f3c55c8aa51e0642fcab78c4d15de4abcad08ef532f24dec5dd94bf26326404a109744b1f7234411d824108f655e271dd1d52d516396b6d8b0720b63134b818ca117764deccb798e4a0ff324462694a5119e6404a5f907f2cb65a5c60797032011551646884092a8a08d471d8083010e63ea71dc8d12a8a046c2048035039656d41998e3b1b1e443a823d91910ce234411a8333208e63ecb4c846300b6086c0538d711aa65612887d10f046a5afc88f4e3b91a2551408d8409046a56d40e58e3b254e11dc2398f131f96499ca6a803524c6231c8fa88d12a8a046c11a990f2a8a56d40e5803511a2102495394d524ce046c71d847708e608d47898fcb24c6231cbba96ad16664e2455c8a3b32b66084c1a968d160e303cc1688d1006a08d4bba946d04e24f1c5e88287271260cc85681cb189a446cb448aef255e568477a912d2f1a323c6a38ca133222eec98c4d479cea219cb42526390ce234411a952910a63d9c73a8f1b31f53c4e01a8333119e3c4c9318d4700be5f0c05480a6b1f72344a6698fa9e27233c10092631e26035409e81551b2e44549c7554591a24a9c71d8c0f0236102401a81cb2b6a0ccc59988cb2a8a020c9ff81b30356230426887b327924e2451d88cb11821ecc26881ab0366) (ReplayFast.packedGroup 6 0x168c958936128c554fe46588c109a2234423d87af28ca54fa701c8d106c2380aa31c505290154fe46588c311a20d849ca975f1f0a4a54874953f2271614658388c716664e2455c9545154a3c0c46190bf2ade5d2c57792ff2d1a539c2b9886732322f3cada833311a261440d181a126ea4ed49ca840b1ef200dc88e91a732ae3bd4a319317329d518e461857329ce23440d081a3272a102c7bc8037118e05840b193e925ea518c73a94f9179e4e2455c8aa51e06230c85f956f2e962bbc97f968d10ce4dd42b994e711a2469ccab8ef50802323ca628ca129de2c1c463940711961ebc62688c1262e599c7c186d13322168c958936109ea5e9460791653319664664788d1081653bc461929521d24afc5f3933327366644726973d181d3e0e46088d10802323c2058867298a3284461857329de232c3d78715189a3b2c44c889b2e46168c92e92b126c213d4b558c0f30fa663292ec40b118615cc43388cb0f921ab492e928f1f06381cb9f57239196230c94a90e92a7e5c8a765c7151d96630c92087cb26c161469c488d12a8a2ae45528f03118642fcab78e69160e231c599974b15de4bfcb46940703920734a73857310ce232c3d79919179e56d41998c4d23ea61449ba9033298a4ed465093e908c24f447e3939520de076c200840b07fa230451d8f7909a2622401b8ef5223a4c5c92c8899113664e47c28e031ef61e2cad78e992b4e065cbe5525991821c54c61924131ee1f2c92c593991962f3cb3399391182134464788d12aa250f4b6896213319380e46588c109a2219c3d788d11f663e14938933f1c0663b43548e0b1da961467d58aef03920734a7388c30ae6232c4688477033e53bcc288d99a9aa1c5443394d319422c1c463938915722a9478188c3217e55bcba592ff2d1a501c5e788cb11a231344608a3b30c25b6cc448c0f1776621c6cc9989262e6384b2394bf2f8238eabd5c8cf2f56445c8c959199182646444d889929aa234411d82411fda232caa288c32b6a2ccc9c484d12d664f4c1f683e927a239dc8af8683268a496c6ae8de323ea603a8afc8d104765acc9e895b523ea231ac07d80f22bd357646593891186631465084d127a61a0c92d9345215623449e8805b1cee04b444d889912ca2f3c55c8aa51e0642fcab7974b066660b462688672a523eac8fa9599160a552cb468fa722be308c8bd816d03423574bca8aef26d24abc90d8e6f2b42605477a99792fae353c10e91591da2640c43e95291cde486c5e788cb066645645dd86a12632303cc5c99a32ac1353ea9a8d4ea2f7016c73b87b309a2230c8bd92811d2614b49b090cd24364974a8d9151223a4ce4a7380372995457e34188cb0f6622248af92ad25a240ec7c186a90d5a3f8c959537b979e3134ad08ef532f24deca5f92cf2bde2eec98c56b391964e24268991929aa234411d82411242551446195b506662cccb5988cf322e1a0c1a6907b23363dec6c79389322e1a0c46584d12a8a230cc8c94d511a25acc467834d20f6466c7bd85811fda1ecc99f92711c8656d444485071df662ec956993726c23814a894d8f9bc655e479b8d8f02c24f6c310984d232e40d2c8bd6b31922233cc8c94d511a208ec1208fed179e232c9c48ab92a8a2a9478188c3217e55bcada8b33305a31344638b071cd262fc97a968d1eda28ec7d396db31122bbc82d8ef5322e4e248fa9506b22f65548fa94651e6e39e4b4f8ca11f123c1cc8b9875329d5ace46587b327121344c8c889b11325354468823b04823fb4aa288c32b6a219cb59868330563bfc756836110923bf483d93cd255a57dc8194effa712551446188d132325354b5989651fda3bfc8cd83e30d06219c46587b309a2603499c985b2ae53bfe5e78b3327122ae4aa28aa51e06230c85f956f2e9656d446882413232535446584d110ce5acc34198c51dfe60acaa5968d21562c14c4c95a11dea60b47d38ca1113625944908c4d2c6641ecbb69815069a533443e8c8f05462eec98c9099181e4ca4b269663196245941cb9490b05723447d691f520665334310982b20f53bfe465954511865acca9486830f661344c8c889b11322594a6a88d112423fb4ada88890a0e3bfcc5d915f255a5fdc3d9889b11321f24b199361267e5f3ca8957f7b3360d8483d95f7a67e40ecafb58bb8d06232c26898baad675514461857310ce232c3d9938909a2646444d889929aa234411d82411fda2f3c55c8aa51e0642fcab795b506662cccc1688c7160e62fc97a8fad2d1a3db4c268a3b1f4e5b6cc448aef1dea5acc46584d131755acecaa91f51e6e39e4b4f8461299a5acc83d8db32af20a848cd933f24e23a8cc7693752672087476a93b51c1655cc73997f7285239f4abf56b391a247d479b9389217e416c46587b309a209047f68bcf189a5334077907b23364cfc9388f7b043a390c409971f2d66328464795db294a653cb339901297e59eccb2965b1f6e2eecc97569f91961ecc268969f27761aacbfc543d996261f4a1e8395073243342fc8ebb2f95380e2b988cb09a23bec95894ef2ae5541e7f688cb0f66134446882411e6e533473c907b23363bec9b096172a0e4b8ac5dc8cb0f6623441208fed23ea3cdca668e7920f6466c9388efb0e9262eab8fc34d048208ec97a91f508c23cdc1d7837d27b56466468823b2b6a6464463971f23ea))))) (q (q (q (ReplayFast.packedGroup 6 0x233c4338c8f217e0ccc46892431bde3eccbd78eb709ea2bbc23b8e9326ea416c890937322465d1416491751b7a62bcbda5207918e23449f494cd1cda3ecc73c94d52d0a328446587b309a2234420588cf0ae6219c9f48bcf189a53347368fb31cf203bc90394d51ed608747e18f2131863d9c5dd936121324e9460787270f461e84a2e90ff250a207c41198011da93a46c9b96d0ae6b3d8c5999389157255145528f03118642fcab795b529b239a4c8c88c111a2231caec939529aa233cc16938915722a9478188c3217e55bcc5f968d1f4e2c1c19997351d2200aca368d47214609746508d4d2d62568451d802b179e3bd446895d9272a11cc23b8c8f066631345dd946b04ba4c6484c8c0f059e52ec8908aef1b7e0724c3a9023329e5ed2748c8d11186231caec939529aa4e2455c8aa51e0642fcab798bf2d1a47d49f48e6d1cf25a147488a3b31113a465dd88d127d2231c97a95d9272a0f848fa8e6d01de232c239847729aa233c2b98867305a3e9c2308bcf066631346509099181e3a440fd82cf26563adc27a8e9326ea43f4988962f2c913a4646380ef1cf2104c26888cf0ae611847488ec530d63adc27a8e932b0643f40ea9649032e58bc14588dab0d71ecc46795e3332e4cfc93887c930d65d8410e9611075d5cd646888c72bb24e54a6a88cf305a4e2455c8aa51e06230c85f956f317e5a347d391f5179e0ccc62693cf2aa25334015946d1a8e44646509734ad0b232c46788672d0a5a1a7b1d5b529b26464aa28b331ec665244604f639182234446395d908024e54a6a8f63069a0804c16938915722a9478188c3217e55bcc5f968d1f4e47d49f48fab18462f3c4658333189a5c8497a8e6d1cf2488c5778a3b2db6622477a9951334252fc804839f25b64224b42c6d32d0966865e78ef517765522ca4c86711a2231caec8401272a53548fa93e911962a94461938931865c847368e7926c2505c51d80372c621b4cc44968519424e2455c96db1f56308cc168f03217e55bcc5f968d1f4e2f3c77a995111a2231caec8401272a53549f4846123ea0d341008b07189a2eeca35931925ea39b491180ef27b60df457783af20b6552410994bf25b24754ca496a8ae431004b905949945665bcb2d4fff96665514ada94d911a264647ff840b329223447ff840b2a8a230cc8c95b529b2231caec919b1ec6323c9c488cb106a3284c168b3315722a9478190bf2ade62fcb468fa723ea39a45e78333189a55441ee94cd2da23eb4015946d1da22eec1308d4d326e303c84c99a132425682ca4c8c111a2231caec919b1ec64e24c168ab9154a3c0c46190bf2ade62fcb468fa71f66535446788cb106a328455c8aa51e06230c85f956f317e5a345e78c4d14766224ca487cb2ab2303c7505949a9aa233c46588351942630c5e78ef50f6615cc4338c8f106220dc4688c4d26c22eec84c9319181e1c2c74a94cf274a1b5c39387a30f422f9c86d96631cba61f4ca45937919e219c3969374b00f4e8c6ea99969fff6464ada94d927122ccc55c9545154a3c0c46190bf2ade39a446888c723ea466c9e794cd28da00acaa893e91b0657647b19389119620d4650982d15722a9478188c3217e55bcc5f968d1f4e2f3c1998c4d22325cd60fd8bbb04ba3534b5895a12132556460754d9a712551446188d129b2233c200991911965cd448394e327a63ffcc0395b50402230444488cb0f5e0ccc26885070d065decc9b95d925593ffe46388d12e6a5764ada5735a9b2233cc8c88d12e6a11eccc15735b232536446797351112234420095b50e2a4e54a6a9247323223444678401272a53541a695b504020cccccf8ffeae6b2344a6c88cf323256d4463973529820d5c9f95735a7125514461991929b2233c46394d52b6a2344b9a84012472080438a83331ec651ac9f4991511962304268919b2fd2233c1a68401040241bc0ea8f7b2f5661443a4874725c621447109360ae6b230446794d5119613440cf81a30392539c4688401247208043d7871506660d347b1919b2f565decc2887472e6a491cccf908922c23d741ce993cb0a33c8414995d4a9b35514ada88d116665364c2896d706c24aaab6bd5b511a26144aec88c6a557232c46195291112234409787af0e2a230495596d709a214a42968e7b0da21ab4a2c92711ab9614646894d908f66144aa288c30ae6232c3d799192b6a3eb47b78fbb118e41bc21d88892a52441c7c28f992fa63c5c01582571a723ab2be9d0512c9219ccbe984c92fd25b5abe9c8cb0f5e5f4c7ec86a922724fa4a7c946d1d595fa6bf488caa9b3232ca6c9545118654a438a999b0f925b5aa6cc8c72b6a2344aec94d89d97230c41485fd21d9536646593891182551455c8aa51e06230c85f956f1cd2231cc2888670f5e1c54ada833316663eb4a6a94d931863b2c3e593612bc65aacbd792a31a7648142a980b32b3e3f245778d98abb347d49f493d0b0a355144618573323256d4a73985129de5764468938911960d84433871511125cd446195290ae61ebc46092ab2dae134434185291cf61f2436886ad324655e4938977cabb3230c38a88cb2a52666c3e496d7adae2302c28d4e72a8a219c9ba88c730a24e24c8c95b51c0656d44339375276a231c468812d025e4fa4aec4e039196230426888c30ae653bc468847b10ce3e5470186d12a7e) (ReplayFast.packedGroup 6 0x234462694d508ee11cc0d981ab0f26534c3698bbb19425bb498c846130c25ebc6079887191e233c46388d127d23fcc0779087328a65c28f2c8cb118213447e3c083010e2344a6688c127fe232c9f495d91fe64bd47e3907b1cf241bc8cd94810a0a1d248f25417a7125514a6c8a3b16666224463808701062a9446195b511a242f4a0b95072bb25302a83c8c111a208ec9e8908520de541aa0bc083010e234485e840124722f3c9c490bf15723c0cab7974b14765b6cb36968d1dea60b47d388c127fe0ccca6a9179279e2eeca0b95d5263228ac0498dc114965874986981d15de2c1c78588d108ee231c5e788cb189a40b4cb798e1297e31348ea94d511a2328480496a930c264a28b9d31923b64e2455c8a3b2db623444639465191e2c1c5e788cb1e0642fcab78c4d15de416caa494bf2bca3d7c82f9173216232d4982965b14564c5ccb78fb7292a5e9cb34581d8802232c41a8f9b066613448649361282e607401b96310da63d9c86f95f310ce4fd402f9424a9b32304a6c97352b6a6464aa293890d06232c3d984d1118646c4467952910ce23441b0847b27d20ccc99c980d2bc636cc7d993d327a253849a2928122f61c749b04fb391961ecc26888d11f663e14baf92712ae65b4471b92b0a36323441b0847b27d246c4a7094c0a9b32304b9a90ab29b256d4c8c88cb27122ae4aa28aa51e06230c85f956f2e962cccc1698c51942665cb90954b11a255144619997119e15cc433973527121a0c46584d12b6a576472793892a8a230c46788cb318a3284a6c8bcf15722a9478190bf2ade5d2cada88d1166660b462699569c9f3eb4c1594e71cea393cc069902aa972c14aa5968d1f4e595480f95a115de4aba80fd82d1f4e234420593891186233ca94857310ce232cc628ca10d061ecc80f9525181e1c2cb4093a3300e578c2d3852d27161e6ca4c87272aa2211c87f8f85255a58947cb5525979e31345dd9098ae43665c46597352712551446198c5194242aca6c95b532322ae45528f03217e55bcba58b33305a5c849c497352a8a230cccb88cf1196631465094d932322f3c55c8aa51e0642fcab7974b2b6a2344599982d189a5764cab9394ae432c14aa5968d1f4e59549ca901f2b422bbc957501f979e233c43388c30ae64e2446893e927a239dc5dd95b72a52232caf1805b025e04b4acc93d3268a60b47d38c8f318a328434187b309a20ccc62690992632303c385917b03425e54988932926d24bbc80f99032746598c231922719625a241cb9490acab233c8558bcf11963c0c85f956f11a23134aae8c0f234e2eecb2a95a12131655eaae8c0f234e2eecb36968d1f4e42645779956b32f232cb9a93892a8a230cc6286830f66134485594d932322ae45528f03217e55bcba595b511a22cccc168c4d08020d349e7919b1ef61604ccb93892e6a232c26886832a8a230c468840132320d349e7919b1ef615ecada9721040253649f48fab18462f3c55c8aa51e0642fcab7974b166660b4aec91f52a4a4bd431593951cda535491194cf333e568cb5a8aef181e471c97f8a3b26126034b8a968d2db614b4515995732064674c43907eb32f2c14aa5968d1f4e665c9c488cb09a21a0c46188d108020d349e7919b1ef616043d9972104024fa41998e7f118615cc43393890af6232cc628ca115722a9478190bf2ade0ccc46894d52aba63446078aef234e2eecaea91b725ee2f9cc47988d2d4a53dc37e907d270939feb38951d1cee578c9389573043a39fc95684632f1e5652ccbd96b2d02665caf194d51132226c99f92712a3a390c998953b0bde496cab992b3306e4ab427e84f71c3a3dfaccbc7b32d025564ccb95e3327d65ae7d58c23181e5c545779009255e65aac9fce3d24e15cd6ada94d91f5664645e788cb27122ae4aa28aa51e06230c85f956f11a22cccc168c4d118e2c1cc5f95d92d1a3e9cb9a847b1dde51941b081651efa4e547d688cf191e219c577975f1f0a61344608a3b20de1344b6d98891ef62eec82d8ef5291a3284c9f8c0f2e7a374c46588c10f664e24aa0973d2bc6169c2969616ae6b2304aa288c327122ae45528f03217e55bc5999735234e456ab9ac8c711a256d4a6c95d92e6a481c1ec8fad15de072461193892a8a3ffc7b18bbb305a2ccc55c8aa51e06230c85f956f317e5a347d38bcf2b6e39a47d58407082e651c20588cf10ce323cc8c8c4d26323a4473a973d181e426465087c51b963d22748cb3315723c0c85f956f317e5a345e795b711961344468840710ce2c1c46393e925ea3db451d8f7b2db65524a5f9965291a3282b9ed4e7119e15ccb9e8e90a91b1f14402928eb2cb52945e788cb2cf66594811992f2cb65234b3f5207aa8a230c9c48ab9154a3c0c85f956f1666481c8d3915aa40f4e24b9a8f63119e219c7ff982d16662ae4aa28aa51e06230c85f956f317e5a347d395b529b2231c8fa88d12bb264649038e75224232843e28f9b251e3d9cb968854a2434e24ada954511866464a6c88d1118e57648fa8b3315722a9478190bf2ade62fcb46982d1f4e3ffc7b19735240e2eec8d388d12e6a101c205954511863d8cc168b3327122ae45528f03217e55bcc5f968d1f4e56d4a6c88c72bb22c1cc8c8bcf189a4264607912129aa3eb47d995511d2144866268bcf305a3e9c84c8c0f0e164c640158e751dea)) (q (ReplayFast.packedGroup 6 0x46e4b4c8f67181e39d484c94cd17a25244b719164b14342b4650978d119e323c9c488c3217e2ae45528f032ade5d2cb6d966d2d1a42ac58292b72b4260b49ef97892aba32c465983cd314260bccaa94d53186234423b89070d0615cc20c8235066631349e78fdb1e224e6c8b285fb00be4ea451594ab209600dc83290ed2ac24ac4b408c0ea407017c901911d29ce5042aaecfab305e2344626966331ce4c64607955d17a154de8329662a7ff2344a6c8419046a4ffc46395b52a6e5764ae05537a9b25e34a9b95512a8a230cbb496d12ede28ac5dd88d1083208d49ff97b906c63fcc599938915722a9478190bf2ade62fcb468b07118e323c65095b5066631347d591f52bb239b47d6802b326e5fb45778c0f2fbe610c8318eeaaa6f4ffc46394d911a21064ada95d920f56366460987d31b24e6aa75c8c32d12593c02f85fb21da5394bca53ff96664e2455c9545154a3c0c46190bf2ade62fcb4688c729b25e346478ca111a208d485695b5066660b462693ff04364fa48fa846114766224a75953707ba0d94a668ff3005651b49b88bbb04ba60bc138826917a2565c98c80672d12598aa9bd82d16664e2455c9545154a3c0c46190bf2ade62fcb4694d92b6a231c9ff8a3b311253ac230821b11a25e34650823506663134a509537010e00aca3693711ea25eb411a80672fda39c2bd6d7ad05e209d41348bd11776098484c82c5181d528620c93e923ea528473653ff96665514a6c95b5118e234420c93e923ea4ffc0438ff3299a52829ffc8c723ea60b49c48ab9154a3c0c46190bf2ade62fcb468a3b311253ac460871529aa5e344678867191e32844688235215a0ccc62693ff2aa20f74a66992b10b600aca3693711102428c12e96b117764464138982f1da22f44b689319105220acaf795c3261a529458388c714563c2cc348aef2c8e5b3cc7091fb297e42829ffc8c708c247d49f4821b083208d419994a12a6e39b401593712fda39c403392899ad24a240d1819f1e4d5366aa288c32b6a23449c488cb29b2020c9ff8087118213443d990fd08f63bbc7f894650d060a8422b93e91fe64f44c3197d91cf241ec46790032c0a466c6d994871d46514aa32d4d90106234404390fd1fe211ec46588c10f66134447c93ff2b6a231c0b294651ea6232ca6c88c109a243f446388d108f63f1cada4f538542116c21e844527d257647a9907b20de07540ed8413074e497c6f482f0a8a7514c7bd5465979e2ccc9c49545118642fc55c8aa51e0655bcba594d914765b6cb36968d31123bd487e88c702ca234404180871fe211ecc168fa7119623043d984d111f24ffcada8c4d19421164a328c8f1d2e56d4a6c90fd118e234423d88cb118213447e34e97b2aa0a849f495d9294a3a5c7a9907b088a41bc0ea81db0826497c6f482f1073632c45dd9172a8cb519446850fd9196536446087b32712134404393ff0106551455288c32b6a234459990fd0d0653349f48ff327a239e4b02908327122f3c46588c109a21eccc1690bf15723c0cab7974b14765b6cb36968d1f4e5b94c6293ff26121a0c46893e91fe639e4b0294ff11a24fa47f9808327a2021ca668fab1d26328461193ff11821a0c85f8ab91e0655bcba58a3b2db659b4b468c4d0c56118497a80ef27b63dec8cd907b076636b4a6a847708e606ac6c998ad1d2a061c6078bbb1b925c5451595b72d06493ccc054ff960a42ac62694d531a21e4c74a94ff29ee65ac2d393452889420e83d919b24e2420c99f50fd91964e24a6c88c109a243f441a8b332b6a55144618ab9154a3c0c85f956f14765b6c4689889282e42f4ac188cf10ce231c47c808727d2576497a90d720de57d47bd50fd966656d4aa288c327122ae45528f03217e55bca6c8a3b2db62344c449417217a560c64788cf305a5d2cb36968d1f4e2f3c77a9955160e231c46588c10f66134447c808727fe020c6268ca1299a4fa423095d91fe64bd483d90d701de4f6c8cd8413082e41bc0ea8f7b24be5b8cb0490fd1b222bbc76980dd1dce3e1c7028fed272a2eec20393192a9252fccb24e0591961ecc268948722a6381410e8e431ce60ebc9e58e2b1b920f4c6a48198ab074e2446094d52b063e6cb425583835606cc46888cf0ae6323cc169389217e2ae4ba5966d2d1a3e9c5e78ef532aa231c46588c10f6613449ff8c4d19424fa47f980ef2b06421c749925f1f261a1c57799a1297e59ecc3e91650ce653ba85ec8c729b24e2404380832a8a230cada88d1217a402497e8f9b245e23044688fed04765a7c9e8906f210948beb38829f043248ba97ed00929b2020c04388d1217a56d491c94171f56308c9c4954515722a9478188c3217e55bc73488c7305a2cccba58a3b2db659b4b468fa7119623043d984d127fe32849f495d91fe659c4842907b01de3fb483781d503b6466c938933f1ef6582410e8e4325fa3814b8f944b29464dea804d417118e536446080832a8a230cada88d1166653544839009303a5ae47a550098366234448394d5305a4e2446190bf15722a94781956f2e9628ecb6d966d2d1a3e9cc448bcf1dea655446388c10106313457799a1297e402498e9948a82f4e24aa288c329b2231cada8b33217e2ae45528f032ade5d2c51d96db2cda5a34c44941723ca233c4338715179e3bd4463982d1f4e232c46087b327fe) (q (ReplayFast.packedGroup 6 0x1f2c8c8945932625dbc4409827257e4e12c13d79920de3d6c92d9826ae47232c2689723119d386e70d97e925613c6e6078b3327122ae4463927d11a212040459743154a3c0c46190bf2ade62fcb468a3b3112621c5e78ef52db65c2c467871524821f2cc6188c126c2219c42b888110f6490c78d840b11961ebc2b98c8f047a3ad47d388cd065632847348b0717764c64986930727a65e4c9588fad082e1414bd796ab21a6539c0e4975514563de4577942127c200dc6fe998929564e6cc7097a523ae668c86e8faea60f232c46084d10e2a490c20587af24fa120404597431186233c2b98867047a4c1caec88cca60f3eb47c294e7260e4afc94a94ef1ce640fc89c5723a9de5c8a78dd27d11a208f44638481119a57649ca54a7847a232c195808b2c8209740fa93d11cee529c78d95e329ce5214a779460ae1749f4468823d119a231c24084012bb24e52873c8c30ae6230401b90e72e163b2c8768673269a636ac45c7ad311549f693e8035039656d444f88d10812046c88797d12ffe5e349bf8235119e642443394ed2ada3f2cc899547119a3d9c80393f11cea411abe8c8c111a256d444f97d10e16232c93e811b081200d40e5852f27ce1eccbff97f3200e4fc46c48d6928bd5f4646588cd11a249f420495b5221e19ec44f97d124fe555c8cb81cb006a046c9f8833311825824bff8f172236448c93d85531ce2234493e95b52fa2443c33d96090666072c46097ff24f600d478d911b27d21ecc26896e30236102444f927f27e24c5498d82012b6a19ec44f97d124fe00d4c0688c10812555c199811b039655b41c2908d225e3fca98dcff326365184abe8f372a624cfc8594e719ce2233c74192b32c91443e93e88d102361024ada910f1c665e349bf82352e62233a719c8d12b6a443c93e81cb006a046c2048e3327e2401c465870b11a2102401a889f11824b4c29787b32ffe5dccbf98e931b1253a4944945ea21f49f40e5803511a2046c2048e3327e256d44668333221e23344688e33118e1184997510f91965ffc887532fa4fa56d4be88333039600d408d840927e2401c46092d30cfe5ffc7499609265e56d444f917922194cbe9978fed28be017c8dd532f913e4cbca7b97d7223656ca8ddc0ad014d38ceada93e7118149f6ada88c327ce2302aa3c66b113e551c93e5027a0de409a9a6d34d1c65377e7d28ddf31b94b3e61192cf23764c2cb158c2b27ee63ba7f9d3151fe64442adad3892b6a551446194d927fe4254a9088d127fe11eca6c82352b6a47d4c4e8fc0aa435484a0a82a111a211ec11a833308020d54b29910729c24f447f2808300b63c541709736a82b233c43388c3118e2344777847b046a2304341941508320d84bc994792fba4e9aa90c8c70542234423d823506664e24a9091852f1a10649618fc128de0d84c09821b08ae363446797b907fa627475694911dae230402d934101ee54bc34190611b6e3c44a1b83d2b13b04bc096989d27a14256ada88d127fe11eca6c82351f8251bc9e8909523ea515a84ad5b527fe536446388d108f608d4a378fc123ea4f42a2bc8891182515c84a53ffa9b24ffca6a98292f1a233aa6ad4d929aa5e3446754d5ab6a551446194d927fe231c46094d50f8a219c7cd88d1046a1064bdc951f06c647d4aec8e6d272a39d49478f670ffe216cbac8ff30f8a219c9c491f52bb239b46c18f6d28da523494794f90ff23deaa8fc8d10832576483d54d5a9aa47d4468951f1a8e5332a8fc7c508c2086c46884190ae6219c11a8333279e547c9478ed10ffe20749db885b1a8a0edc7eb96bca7ff4ffcaa294d92b6a2cccaae94d92f1a233caa288c327fe54a443388d1083208d4ada97e111821a0ca6a978908c2630c9b091f526f253349218e751ecd4de610d88c126f252840bc8e7528da565c73794f91f3a467abf0d7b92fc255441b18f491fe6189c81995d91f595f8646884192bb241eaaaed0ab271228ec58292b72b42230c85f8ab9154a3c0cab7974b2db659b4b4688c12f1a233c4338c8f11a210646508235215a0cccc168bbb27be5574bdc97e12aa20d8c7a48ff308c62224441887d0436358c09783df27a25664a4898e7105220acae1942d1e0655bcba596db2cda5a34c178c4d2cc64194515904ab1cf60b45dd93df119e54a42b988d1046a42b419996d131ce3b449db96889ac75e3446788671e92222410d8463305a2eec9ef88c32a5215cc4688419046a42b4199939527ca4a3cb688ed1276e639c6589689079a0bfc6b19202afc35574468823508325e4c83d978d119e230cbf097b9271242fc55c8aa51e0655bcba58a3b2db659b4b4690ab160a4adcad0982f305a4f7c46086830ae6219c65090ad066631349f48f111fe64f4473b805b1d56230434188cf118654a46478a2b2f2a539c97992bf15de61dc9cd95db2a6d5e56bca931121da53ac99996631c9a4c643e4921b17a24d84b889368a85b32c4659968907a250b26b1cd6305de0d049d458e7919e219c7a488891f5660bc6478c4d2cc6639c98c8c0f17a21c2cb4093a329321eccaf1852d0f353aae46088890f62640c2968eaaaabb4e2446190bf15722a94781956f2e9628ecb6d966d2d1a60b49ef90ab160a4adcad088c10d065e34467952910ce323c65090ad11a23134a6a978931864d8410d955d196262841ca95512486) (ReplayFast.packedGroup 6 0x4e343d087a331ee55441ef992b2c02590476896d11aae20a4c0099591f2d63de650970b0e16232c46087b3177662c46068b33118e49f4468848101165d0c5528f0327122ae446190bf2ade3ad4c5f968d1f4e2f3c51d98891dea4c64c4391cf191e14b49e986d327164da401b90a7271a1e8cc7b87a1047a0cbc986933b081620a491394790b860974a429617082e3c341499801334e3d9299dcca12e161c2c46588c10f662eecc588c0d1666231c93e88d10902022cba18aa51e064e2455c88c3217e55bc75a98bf2d1a3e9c5e78a3b31123bd498c9887239e323c29693d30da64e2c9b48037214e4e343d198f70f4215cc268823d065e21a499d970b0f461e849c488c127a6232c3699369006e231c93e88d10902022cba188c30a5a4e2c2b984d10f6608f419788692582231c93e88d10902022c94d9743118615cc11e832f2e1621a420383db24de4db4919821906463b446b3833f2dfa43fa99dd3d1258249f44688481047a4c34463808b19425c2c38588cb11821ecc5dd98b1181a2cccba18aa51e064e2455c88c3217e55bc75a98bf2d1a3e9c5e78a3b31123bd498c9887239e14b49e986d327164da401b90a7271a1e8cc7b929b14565b6c1978e69160e101c1ed846124de4db4191933b15de0cfc173998920463f446b395352b923a94c5695a323f550ce611926f26da30ac191833f28661de444c901107be5334b2094db1da2561aa19d27d0116234411e832f090249bc191833f26da323c097938927a65d0c4618573119623043d9870b10d21e7c3d087a3202255441ef94cd10a25804b2094db1da250cc72e93b52da2396ca8198011c263e5a808d3d3119623042688ca111a25d0c4619011261a1184468812f080e0f6cb4a81c9253635a488f92f5015e4be46c396bca0230974879919b267e4cc4b0b86fd052e1a1c808964f32f95a566509695204665f2942d2852531625651d88c1160e5984c4a986cb34f3a2c97551fba3ae47eccd358f7a7122ccc463927d11a2120404597431476622455c8aa51e06230c85f956f317e5a34c4396db065e2f3c4658e69160e0684c7b8aef1ad221ec4409989262e668cc6c95c92c8e475c718d1f9334d4b06b2090f304ba3b448cd933f21b6585c96086fd1c6241bcc008e732f324ec2c58d27d11a208f4197970b118e12040459743118662c40b282a925da0d8477794ad25364d049b288cf05a20b34222930d23ea3df446895d9118d3df67be984d1eb63de46de94b8a3eb102ca3c94f5882e53d2986c8d107fa104c87958b1a4fa234411e88c7090262c446588c10f6649f4468823d2e16231c240808b2e86230c9c4930d0f221e348fa95d927d23eb49ca93f308165cf473a85a7279d62c6467834d2bb25302986d27d11a212040459743118615cc46588c10f6608f43858869271248648fa95d927d24fcc7d6939529ce102caa08f792e7a578c73a85a71bd64f3ea6692f5279d5c2eb85927d11a24fe446650e38ce6438ab85d27d119a303c59993891572231c468848101165d0c5528f03118642fcab798bf2d1a3ad47d3970b0efe1e349868c231f56369c51d97152db66224c4388cb11a2233446388c109a2022c240829d06564db4c58833f23263eac6078ca12e86230c85f8b33160e48e4aec8c8f1f5a4e540e681c907fa408c5778fd132fa416cc63530d918e49f4986970b0f1a1dfc46588c109a248e6468834d119a48e44658481011608f420082012982538cbb3812f025a454c20984171e3a637c10e923527a24bd402d977725364eb42248db911b54c36b8588cd118e49f4468848101165d0c9869389118e49f4468836102ca233c3c6877f0f221204045823d1c3657649e74dfd847a232c46084d111864ce49f5961726664294913928f21da37f47cb54efa4fa234411e88c3119e15cc43388cb118e1204a7793332efa466c78696e0a61b49f4468823d181e2ccc9c48ab9118e12040459743154a3c0c46190bf2ade62fcb468a3b3112621c5e78ef51182233c2b98867191e5c2c44d88990f1a1dfc3c887871d6a3e9c46588cd065632845838bbb26324c34bc298e123ae5c8c9e985a712aa168c7d6939529ce102c8758aef006e4dd492e94ef276a39bca5598752d565e94c3e959f1f5e591cc7f5723a4fa234411e88c1118e120404597431186233c2b988672e161e3446695d91f5a4e54a73840b2e455e169c48b33118e49f4240808b2e8628ec55c8aa52db6303c78188c3217e55bc7348b0715de66229e7c8c111963e147b69616a32711848fa88d102ca0d84a56929b2682111446d9193279e5e146e18219076963fe4668c0f2cc263fab85cb33118e49f4468848101165d0c5528f0327122ae446190bf2ade3ad4c5f968d1f4e23341958c0f19422c1c11e970b191e576cb8588c71e362334468836124fa12041548165267a11149a0808b25361c54ba188c3119e15cc11e88cb271223042688e1b260e4e54879919b0826105c8c993311d0e529c6e98dd7304e5164414882b1eed529e46584d12fd21ebc11e8481011653d4a5381f5006e4f4473b95e32e01576e611829d1f5662c4aec936d067e28ecb8a8fad272a5b6cc4481cd03920ff4c43902315de3fec7e8905b2bb65a5c615997d02ca0d84c384e1b91962304268816511864f4c70d984d1c065372c13c8c3119e15cc4338dd31bae)))) (q (q (ReplayFast.packedGroup 6 0x15ccc58970b323e1e443c68dfcb23f234493e848111862304465991f242e1f2c11e938909a254149e991911d324ba46eb87b3065e1c2c434945932622204c928df30f1e1dd487990e721c6466c41493312bbe3ddc9a690791da244fc37c8262b24b220474c938927a6230c46588c109a21ecc93e88d1047a0cbc43484812a0a37cc879919b267e4cc4c92940f0ef6438c93a540f8e16230c3cf940f21cd4db69b6833f1d6e43cc6cf87910f1a37f26cfc8cb2712230426888c724fa1204045974311864f4c8cd93310ae60d8422c812f025a3d04a568165253608f4197936d06460cfc75b87b30e1621a46cf87750da24a4446588c109a21ecc38588690d0e45b48b785ef109654149995291a5223a2c9758f6520de3c34981953b1c4e5f9c9995291918621a4871812f24fa04b47a093d30ae608f419788cb252244e410e96451dc240a444794a928b239dc27a93d12f22531a6cfc8cb2712230426888c724fa1204045974311864f4c8cd93310ae61ecc11e832f267e367c3bd90e31d8a41bc34390d9334e4a426cfd3d31196230426887b30f3e585c3d087a320de1a1c86c8d9f25d643dc7458f8b2f2d4afe7d6939529ce100420595411d964afc83d9551251e5344b9f507b918615cc46893950802102c43495411d9641ec461857310d2550420588cb118213443d99295118615cc43487cb2a0a38ba94ad5e3252a4cfa765c5a70b464e8a762c8cb118213443d992e12ae54a46948825d1d8a00dc7688ecb1cae3efa75bc3db1d6e3fec8c88dc5266d4d3e4688481047a0d84986808b1d1a56b4200934f070653d26f9c8d107b60b9c1d5538ba4fa2344240823d28660d84986808b065e04bc0968f410646231c0b2929b295a11649c493d32e86230c2b9970b16662a947818ab9217e55bc75a98bf2d1a3e9c5e78a3b31123bd45dd931931623034c4391cf1196230426887b30e1621a465086d30a5a4e2c9b48a2b006e62546f98c8f15de37f43cf87a10f4663749c488c127a6232c3699369006e14b493e88d1090208f4a198361261a231c097812d1e8252b422c816509a21ecc197970b01161e843d19801271223049e988cb0da64da401b88c724fa12040459743118614b411e832f0646101c88f819d21764db41748d9f21f56006879825d2336105c99f86fd0526585c8379801334e4362c6ecc2331ba4db419f8c2b23ae593c9e988c7080e0f6c7fd911f1b8a371c0ce83b505ca3c9ab27d0f304ba428c8cd9271267e0a5c37e96171c86593c7d0906f300259e48ed8ee52f324ec4af28c8f119e2f3c5998b07118e234499191ac9bfb231c22c88d106c205949c493d31196230426887b324fa08f443488c30902022c42695051bfa4414a77511f9196230426887b3223e3d946de906f1eb6496cb0b93eb1d1620dc2aa8f42a8672344097938927a662c446588c109a21ecc93e823d2e161c2c43488c70902022cba188c328660d34200930d29c643cc20b94db11964e2446084d124fa1204045974311864f4c11e840129c64cc43d9832f0e16374c6e886d30a5a5fec9b494852c2e00dc837868704ba4364bcc829325d63a2c94888992925536e81c93d125ea39dca6d93b529921de43c6889911365cccb358feb1c9660dc83794e521b1532690d9558a867231c93e88d10902022cba1970b316250cca648c23191e5c2c59988c724fa2344240808b2e862a9478193891572230c85f956f1d6a62fcb468fa7179e28ecc448ef517764c64c588c0d310e473cb6d88cb19422c1c51598951856605c57791d7262e405c6588cb3262664bc1e891f728623a7ccb65017a3ae2344cbe8faf202e30e275bd26f08c204b4097870b10d2102c1ed93a31cee13d475b97af27a24ecc7fe8e9304323b441788d6721fe0c24a1b54c991a204bc9c493d3118615cc46588c109a21ecc93e823d065e1c2c434991f242e1f2ca64919125d24864abb960108c621ec440879111324e341b183df25ea439c414934d2c12409c7c950e7918615ccb688ed104b600dc87385df21d94e3693e87790f22118c9c493d31196230426887b311a208f4240938d21e6429499f9331324a49d6948927530094e3674c88cb118213443d983db251e0eac1d9881f043a4d348a985e72c1150ce64788d1025e4e249e9970b1666231c93e848101165d0c5528f031572230c85f956f1d6a62fcb468fa7179e28ecc448ef517764c64c588c0d310e473c46588c10f6608f4197870b0da614b49c59369145600dcc4a943327122ae459988c724fa2344240808b2e862a9446190bf177628ecc448bcf263262c460688cb1456625446093d30da64da401b852d2716323c2b9970b1e0655bc75a98bf2d1a3e9c77a9887239e13443d9823d0e1621a465090a7271a1de444c889b31b257248eb8faf1dca47e4824840b105259047688fbf0e9e1d4c3a198012901412693e823d10d2231c240808b2e86230c824955107be5034b685049a4fa022c11e832f090249bc19182e7118e11849e988cb11821344ba188c320922eec51d88c124fa0cbc9c488c70902022cba188c3217e2a945998b07157251749428ed1257236d45779679264541261da83af23360f6c99f80e92f2e09742fb9048a71b4e2446093d311961b4c9b48037118e49f4468848101165d0c461852d2716374c2b998b10f6608f4b85870b10d2) (q (ReplayFast.packedGroup 6 0x3f8cb7196171ce63b947c24faba7122ae45528f03118642fcab7974b14765b6cb36995d16665a348df8fa7119623042688da70d06233c855927d11a212044668c0f1f5660345dd8eab18465c548728fab27122ae45528f03118642fcab7974b14765b6cb36995d2d1a46fc7d388cf1b4e230434188cb301a3aac611971511a22eec93e8481191e2f3c85595d9160a4adcad0988726322bbcafc50e5a1ca219c2b98da724fa2344240808b27123eb4c1594e71cea41aa872cb05256e5684c438aef179e4c6464795f9119d3b96aa89600a69b4d34b0455f9abf23b928bdc32b09a2022c940878922f5369e6d38e3f24f9369e46088c327ce369acc1d98311a1369e93e8da711a21204045832f21ca62248f082b1056a47147da984f2ce147168e28c23311242b459993891572231c93e88d10902022cba18aa51e06230c85f956f317e5a345dd8e6921ca0cbc6d391e10562469cc23982f1d6a4f7c9fc8c0d30625b9c5838fad15de416c46088cd10d253dcb53833d2e163c947cd88cf191e5c6c7f08573259e49f40458fad119a21a4a7388cf0ae655047cd88352476578c73792b124a239d4bbf52cf97a24c6496796611856475c46694e72a82233c46188d1233620bc41995c12e265c74a7293b128ce17e47a192faa3af475c75f8dcaa3af475c61188d11f5e65f474f962b2d1e47dac44cb3327122ae4463927d11a212040459743154a3c0c46190bf2ade62fcb468bbb179e56dcb8590e51f5a2bbca738eb527be47146d38c231cd22c1c51d96db3112416c98c97451caa43242009394a1933e6c46088cb106a134486493610f66233c6478fe11b9638447838f952d3e4344af18e0920a138462b988671f362304465883509a243249b087b32a824ac47084dcb90ce23447928dcb272a5d64a468f6d1ef5439693e88d1065e231c6d3848101165d0c46193892e16468c93790e511a210047cd88c1119620d426890c926c204bc9e988c7069a45f487993d125ea0ea473b90712b1e3e8a872d0e5119a21a49c488c724fa2344240808b2e86230cb858f9b065e369c46091a3119620d426890c926c249bc1918f9d27a6233c3e285732e3662540b2979920de5b8cb1a5895a38a308c9c48ab91666231c93e88d10902022cba18aa5118642fc8728c0d17760cbc51d988923462f3c98c970b1196230441a88cd1456625461593d31d8221a446787c52e365b74781956f317e5a347d28eb527be3bd4c4391cf191e475c5838aef2f8e47dc74f91dd1de658ac7ef97df311d5e6643493891f362304465883509a243249b0927d01165e64aa08e119f463844a33588fb11e46a2872c8d12bb2231a8e2d1c521ca233cc26927d11a2022c8e2832f2345613693e88d10902091ca6083591f6a0cbc04591e1309e3b0a872d70b110a1f14433927d11a2120487291c5048e6134a6083551e916136463970b110a1f14433975924fa022c468848121ca5d0c461984d11824714a11900124fa4fe44685001ad4e15cc43395410f8a221438a8f9b24fa4004cc5877925f6519aa11d27d11a247149fc88ccb31749f4800998b0f1a508c95850e5a38a49f419788d10116468acc5c7b124fa4004cc5878d28463f8c8729245081657828e2d27d2e16231c468848101165d0c4618f9b1182471446588850e2a5adc3c686d12bc6485ca6e940b119a4ed4467924727a95c2e463927d11a2022cb8592bf1cc20cbc8d1927d11a2120404597431186233c2b98247230e10644348fad2fea4f94a73955129a238ba8d1c24723453b96ae491d7179e232c6508c2b32fa3b94c979976a57f231c93e88d10902022c11e832f257e233c1a6840129824c34879812f025a105cc5881651e823a3482e929b06460cec46d58b1a57e233c93e88d109023e24648970b1666231c0459743154a3c0c9c48ab9118642fcab78eb5317e5a347d38bcf1476622477a8bbb263262c46069887239e5b6c6508e69160e662493e88d1047a4afc467834d0902100487993892a3a232ca718f8919225c2c59988c701165d0c5528f031572230c85f956f1d6a62fcb468fa7179e28ecc448ef517764c64c588c0d310e473c46084d10f660cbc3858869214e5fa47e1921724e21e343ba8f551c423f34a5785f71e7e3cf427b980526663b44bbd5271918e49f4468848101165d0c461970b1182232c9c484d1257e233c11e840129c65fa4c588c0d16662a947818ab9217e55bc75a98bf2d1a3e9c5e78a3b31123bd45dd9319310e473c6488f89069a547487990a71f86485c2b387b30e1621a4938933f1c8655243bc930326663f3471092baaa93234493e823d257e233c1a68481080243cc46588c109a21ecc938970b0e1621a43a38856b313308c577905b331255246159017313665f295dc74725753f0e9c48b33118e49f4468848101165d0c51d988915722a9478188c3217e55bcc5f968d310e2f3c5dd93191196230426887b3047a0cbc6508b070da63f0c9b4933f1456390c01b989521465724b3c91d715de5f1c71852bfa4fa234411e970b10d2231c240808b2e86230c2b992bf118e49f4468848101165d0c46185733162230411e832f2e164f4c097812d286605947a0836108b252b494d8323261a4e2c9a7936d24fa50cc463816511a204bc0968f4108b212041b094ad01164a6c9a7938b047a0cbc19197431186) (ReplayFast.packedGroup 6 0x5fcc9349677250e5714a1758ab91a262acc0893d3046a106446088c9113e1c2c92195279192227c9f39526b1572344c0893d31192227c38598ab2fe62302c55d3d3119262ac5158ab93022402cb7597bd24ce3da455391a710d21c2c44f885710a632444678409006a3accc2e9243179e232c6508c0d305a2eec59888c114764b4c33f852f09a255a48f997572f3618bc91592691d9e466cb468b07296e4fc494391951e564f7cadb90b515de4a3496c8c2331ae5a74c748c4d1f52377ccb09664a3434f4c46498ab30ba2ae475991a11662501c5e78bbb2d1a56dc6069399320e469c8e19319239e52948ed91e31f0246bc7af95e5297e377c85398bd160e4bfab32d4a52cc9377e98c8c231bbd3da69e988c9113e19ac7b488c0a4cf4f4c464889f30221c2c92192672fde230297fd3d316622324c558ab91d66617497f968d310e2eec5e79319119658a47ea8d352b9252fcaf28f5f20be3e048588cb5260a527cb5091f8af7b5bac204803527a6232444f98110e16490c43484611196402cbde917724325134a0990c529ce3b3c46092d30cfe58fcbf997572e925a04749850524d2582427a940527e2540ca2f80ad0612560489283a52a793b3e3d2832f1d9d5ef69e988c930221c2c44f924324ce5fbc46056eba7a6232444f88c30cd63da4460500ba0162342a21c8c9113e6112805d00b083208d4c0893d31192227c385924328861024bab88c0a8874f4c46488c327ce2302805c8d1201660449e988c9113e1c2ca2198110e164f4c464889f2016102401a88cb06665bacbde93d31192227cc08870b2486499cbf788c0af7b5ef490c944d218a539c460867f2fe65824934941b1b9a4fc41678d50a887233ca4497f311815fbe46497f32fdd5bae9e988c927ce2302805d00b27a6232446185a52d962302c08c8d130225bac4668461288623049e988c90a5e19fc11a8333113e4f9c8c090c5118616d4a7380352bd2588ca0d5811add6106411a93d31192227c38a92433022230c2049757118160469e988c927ce2302b75d6eb20174f4c44f88c8add75bac46688cb201623049e988c923e64f9cbdb8fed3021402e46593d31192233446788d10666402c2da89590b6616c42d28f67118600d42049543321251348a7922b280a4fc446096092fe63734a2f500ba7a65b2c4605543a7a623242d885b31ece490c93395432fe62302b75c8cd2dd6234410093d31192402c46185a5229a2302b75c8cd119e2344b75971711a25bac11e93e927a62324460867f23e6484446199271cee629ab8bc8d1047a4f4c46488cd06660c84b8b88c3006a1024a2388c10cfe5b2c29785b5245635a46aa927cae2f23244339413286a14cc3c49716add74f4c464847906c22304b7596caa4fb402c01a9622a7a74f4c93e88d1090248349e9927d11a2091c24088c108325ee4bfa8363234657049fc8e3f11854fe646793d324fa23449fc88cd067a091c6d384810ae654a4b7996811cea3b0a8d1d3d324fa234404591a2afeb4f4c93e88d10902022cbfa91a3865e468a9e9d3d31c7e49f29e9d3d325624f4c93e8fab1b4e23441b088c3119612049c488c10f66232c4608683301a1344468823d29823e1446792c710ce578cc3252b191864e242d185a724fa369c7d588d106c2232c24088c10d0613443d9980d2562578cadf88cf10ce486c99c823d1f654f4e9c493d31b4e230c465994d268a2302ca6cfab329a23449e983611f56233438588691186232c6d3927d11a212049c4823d2c9623047ce86832d025b8c7ab884d10966344adf95ad233652d49638e6eb1a3232cc6888c309a21a0c92d968110d2233ca94857324361f24af1852d26d252d47f1879f244e39cc3d08dff21d245547a64f57ad02232c268868311a23d5caf195732336489cad6976f2da2233c73986a11fc55b8e46084d12dc61dec970594da7124f4c6d388c3119623049a288cb24fa23447d58da711821ecc2688683025e4f4c22b82b306c2230c240808b27d265349e894e12fb2233c94090032a521e3c8bd4fab9f56230c9f388c09f57369c461938911963eacc6288c09f57234493e84811f560d34a608fab11a249f4937812d27124f4c6d388cb090208f420090392de6538c9e88f9d118239dc34184d1258e578cb0b91532ae64d843bd87910f1238dc7098e0d1c7a561c8a4923d2ab24f52a60c8d1047a53027d5d27d11a208f47d54e759cea4e8a7d5c8cf10ce230c2b98b331b4e49f4468848127123eac76588cf11861c2c9c48ab9154a3c0c85f956f2e9628ecb6d966d32ba5a348df8fa7119623042688da70d06219c2b99529191e32845e790ab24fa234424093d3268a496ccac93891196230426888c31b4e1a0c9e9925b268a234493e88cf0e16219c2b995290f666034af193e927a2016c8bd81a1265255cc791883726d239bc90d93a3320644d4996882b10fa1e449a65959981a6034af199591d5623044659345119e1c2c268868310ce15cca94980d2bc61ecccac92cb2ae639cc35196012aa2489c81f90db1ca244ea755cbbb1d5655cc9778b052b6e308c41b96d9256e5b9cad093192cc230ac8dc87c91fc63f7c9cd997ca373230446587b3119e54a4341980d2bc646e47a496010f22226443e934c9d974e5420588c10d06233ca9488cb0f666034af18ecb27464d146ea93691bd6))) (q (ReplayFast.packedGroup 4 0x583c2999412a8370b14a0d58aba81210dc46893d311925024a7b88c106c2227cbf75409a812234411a93d3119262ac4638419113e483c46095692a4e3d9c9215409a7a662ac46488c1118e5024468823d11963fb484885b32f6d424646093d32121502646088cb27a6232426888d13156231c33d94090a5e1ecc46180351ab60ccc9109775119e5f94c0693ef113e0ccc46893d3119250244618409006a1ecc29784d10cf64994915951932121b446e6956728c24cfa6adc8d127a62324c5588c72812230c20488cb119a356c467834d113e5a06463968127a62324a0488c3081214bc33d938324565464bab96f5285e4a346f84d5b918e233446588c9113e5a04464852f11a2356c93295191bde1c24a1f847927295ec6464867f2706356c9348fcb2f6162ae46898ab302259dcc229443046a4f4c464889f0e166064c0d9703330649a433f88c0a8874f4c46488c30cd6510ac22d6773156604446093d3119214bc33f88cf10e608d444f870b308a606473393e70f8a5c0c91690c72fde539c33688c30b6a0db41b7942f0812440cb8791972c3e3b448ab881531163e7ab3bd8ab30224f4c464889f0e166064b81967706aa5fbc4605677a7a62324c08889f3156611433588c311961c2c434981b1d9e19b4a7388cf0f8a399c460867f0f66) (q (ReplayFast.packedGroup 3 0x4b646488a3b2341630e9e988c9315645dc44f88d1229a1024a0494f7119e630c90c944d283608d4bd888c0a8374f4c464940911a262aca7b9177229a227c46798c324325134a0d97092aa2232c76788c12fe647ccbf78e77063e4a1c8ca8da31db241348cc541ba8365fcc460514da7a6232446193e7118145dea0494f727a6232446888cd113e45dc467914d29125fcc460514da7a62324461889f0b4a45344605177b1564f4c4649409119a227c19982a3053e53dc4689177286a490446187cb006a1024930944d218a539ca0293f1118219fcbf9945f1b9a3f2cb0488caa3e7232444f91f31bdd50d6464889f286a) (ReplayFast.packedGroup 2 0x118a22fc46893d31192227cc619177046a558cb6588c0a2ef45dc9e988c931564c94c618f892e1255446508a2b113e23448a68409006a21a4a0494f71196230433f93e72fe614bcb4097ef24d248ac55394891d9e0c7c9f8942f15de4a1c8ca8c4d070e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008001000000480001000000000000080008020000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008001000000480001000000000000080008020000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008001000000480001000000000000080008020000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 77, 87, 103, 156, 175, 178, 204, 219, 234, 243] 0x8040008001000000480001000000000000080008020000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
