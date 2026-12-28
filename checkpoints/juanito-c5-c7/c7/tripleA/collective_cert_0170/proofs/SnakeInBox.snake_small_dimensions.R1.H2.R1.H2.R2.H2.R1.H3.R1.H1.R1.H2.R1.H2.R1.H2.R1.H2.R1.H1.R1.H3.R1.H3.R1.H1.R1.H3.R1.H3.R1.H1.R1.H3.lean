import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf7de83ce)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xced96242)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x124641274)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb65652c8)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ce12266)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12781e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13ae6e280)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1722d44c895)) (.fork (leaf 0x18e23c43883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xca13422805) (leaf 0x103e00260)) (leaf 0x1ce31c43847))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xd8daa248)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13d8ca)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xc157b2f4)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x11762726c)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xed5d3254)) (leaf 0x1161b9)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14685c)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 33 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 1 6 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 39 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 36 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x14624c42883) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfc5f13e0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xd45a1246)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x129e4c276)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbb56f2dc)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1358ba)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe75c738c)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x144e82286)) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x119882)) (.fork (leaf 0x15a2744680d) (leaf 0x158880))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x108609264)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xdcdb2362)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x133e604be)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc7d8830e)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11e635270)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xf35df258)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x156ea6290)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 3 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 25 2 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 6 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 19 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 47 5 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1021fc3c871) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xfa5ed25c)) (leaf 0x1822fc5c8b1))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xd1d9c336)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13b846)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb8d6a2d2)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xe214426849) (leaf 0x134838)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x128820)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x142854)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x106605262)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xdadae24a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13165b27a)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc3d802fe)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11ae2e26e)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xf05d93b0)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x152e9e28e)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 21 2 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 2 4 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 24 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 18 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 4 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1021fc3886f)) (.fork (leaf 0x3105209411822042804) (leaf 0x1528f4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xffdf825e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd65a5246)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12c6514a0)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11d80a)) (leaf 0x17226444819)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x114e2226a)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x14968b288)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11a804)) (.fork (leaf 0x1a62cc4b893) (leaf 0x2bb))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10a60d418)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xdf5b724c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x136e6627e)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0xcb58f240)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x120e3a272)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf55e33c4)) (leaf 0x1822f45683d)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14a864)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [68, 92, 12] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 32 2 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 19 6 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1c628c31823)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf8dea3d2)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd0599244)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125e44274)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xb7567236)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x10de14266)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xe2dbe24e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13de744e6)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x19226444885) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x105603262)) (leaf 0x1a232462849))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xd9dac248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13065927a)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc257d23c)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13783e)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12b826)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x15069928c)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 2 1 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 36 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 5 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 45 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ce38c33863)) (.fork (leaf 0x113183) (leaf 0x151872))) (.fork (.fork (leaf 0x10613f) (leaf 0xfddf425e)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd55a3246)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x13c848)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xbc5712e0)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x113e2026a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1298a2)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x108177) (leaf 0x144858)) (leaf 0x2023c4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1a625449883) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x10960b414)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x12689c)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x134e624c2)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc958b240)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f63746c)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf45e13c0)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x157ea8290)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 3 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 7 2 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 31 6 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 19 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x19231c24847)) (.fork (leaf 0x14621c42883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfb5ef3dc)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xd2d9e33a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x128e4a276)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x11c808)) (leaf 0x3283505a09c13025449014)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x110e1a268)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe5dc4386)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14267d284)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x19a27446885) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x107607262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdbdb035e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x132e5e27c)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc5d84306)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x138840)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xf15db3b4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x153ea053e)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 21 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 74 [73, 76, 78, 90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 15 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 41 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 37 3 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 6 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 46 6 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19231444885)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1538f6))) (.fork (.fork (leaf 0xca12422805) (leaf 0x101dfc260)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd7da8248)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12d6534a4)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xbf57723a)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13683c)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12a8a4)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x14be9028a)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xb45612c0)) (leaf 0x13225449885)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1338b6)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xe05b924c)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x140850)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xccd92242)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x122e3e272)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xf6de625a)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x14b866)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 4 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 1 2 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 8 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 32 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x17626c1d81b)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf85e93d0)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x122814)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xea19431825) (leaf 0x124e42482)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x11b806)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe1dbc24e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13be70280)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f4588ad)) (.fork (leaf 0x19222443885) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1318b2)) (leaf 0x1d2344648c7))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd95ab248)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12fe5827a)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11e88c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11862926c)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee5d5254)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14f69728c)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 33 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 14 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 36 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1b634c2d853)) (.fork (leaf 0x14621441803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12f82e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd4da2246)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12a64d276)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbbd702de)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11361f26a)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe7dc838e)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x145e84286)) (leaf 0x2023f4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1a625c4a893) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x108e0a412)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0xdd5b3364)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1346614c0)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x120810)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x11ee3646a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xf3de03be)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x1576a7290)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 10 4 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 31 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 19 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 47 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xa213424845)) (.fork (leaf 0x1021f43c871) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xfadee3da)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xd259d338)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x128649276)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb9d6c2d6)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10fe18268)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xe55c3250)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x10c175) (leaf 0x14167b284)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1c2364688c9)) (.fork (leaf 0x15a2744688b) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x106e06262)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdb5af35c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13e84c)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc4581300)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11be3026e)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf0dda3b2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x15369f53c)) (leaf 0x1201c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 21 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 2 6 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 15 2 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 41 4 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 24 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 5 6 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 46 5 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1021fc3c877)) (.fork (leaf 0x3105209411021441004) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x130830)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x124898)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12ce524a2)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xbe57523a)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11562326a)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x14585a)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb3d60234)) (.fork (leaf 0x1a62cc4d893) (leaf 0x2bf))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ae0e41a)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xdfdb824c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x137e6827e)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x121812)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x121e3c272)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x12d82a)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x15e6b5294)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 4 1 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf95eb3d4)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd159b244)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x126e46274)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb8569236)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10e615266)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xe3dc024e)) (leaf 0x1722dc59837)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13ee764ea)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x13623c45883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x105e04262)) (leaf 0x1d236464849))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12581a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x130e5a27a)) (leaf 0x10f1f5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc357f2fc)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x119e2c26e)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xefdd8256)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x14785e)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 36 6 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 30 2 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 46 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1021e438869)) (.fork (leaf 0x14a25442883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xfedf625e)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd5da4246)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x12be50278)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xbd5732e4)) (leaf 0x1722644a819)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11462126a)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xe95cb252)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x10c177) (leaf 0x148689288)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1a626c4b893) (leaf 0x2b7))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x109e0c416)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xdedb624c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13f8ce)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xca58d240)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11fe3846e)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf4de23c2)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x15aeae55a)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [74, 92, 12] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 43 4 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 31 7 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 19 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x19a32c2684b)) (.fork (leaf 0x14622c42883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfbdf03de)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x123896)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12964b276)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xbad6e238)) (leaf 0x117195)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x111e1c268)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe6dc6250)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x143856)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2023fc708df)) (.fork (leaf 0x15a2344280d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x132834)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xdc5b1360)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x13365f4bc)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc6d8630a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11de34270)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf25dd3b8)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x1546a1540)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 3 1 (by decide))⟩,(bitC h 9 1 5 (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 6 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 18 7 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(prev h 46 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x19a31446885)) (.fork (leaf 0x12e23c44887) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xca15426845) (leaf 0x102dfe260)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd85a9248)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12de544a6)) (leaf 0x1fe3bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xc057923a)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11662526c)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xecdd2254)) (leaf 0x3703e05c8b61682a04c038)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x14ce9228a)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb55632c4)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10c611266)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xe0dba24c)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x139e6c280)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xcdd94242)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13a844)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf75e73cc)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x161ebc296)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 4 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 29 2 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 17 3 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 1 4 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 39 3 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf85e925a)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xcf597242)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xda19431825) (leaf 0x124e42274)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xb6d662ca)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ce12422)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x12789e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13b66f280)) (leaf 0x2023fc7d8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x202384608a1)) (.fork (leaf 0x14e25c47887) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x131832)) (leaf 0x1a2324638c5))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd8daa352)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x12f65727a)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x11e80c)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x117e2826c)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xeddd4254)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1468dc)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 1 7 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 11 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 36 3 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ae34c2b853)) (.fork (leaf 0x12621441803) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfcdf225c)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd45a1340)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x129e4c496)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xbbd70238)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x112e1e26a)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe7dc8250)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x145683286)) (leaf 0x2023fc708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb0559232)) (.fork (leaf 0x1622844888f) (leaf 0x158900))) (.fork (.fork (leaf 0xa213425845) (leaf 0x108e0a264)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xdd5b324a)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x13466127c)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xc8589310)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11ee36270)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xf3de0258)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x156ea654a)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 3 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 28 2 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 12 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(prev h 47 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x2022043f871) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xfadee25c)) (leaf 0x1822fc5c8a1))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd259d244)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb956b2d4)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xe214426811) (leaf 0x10f617268)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1288a0)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1428d4)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a2334648c5)) (.fork (leaf 0x15a23445885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x106605408)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdb5af24a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x13165b4b4)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xc458123c)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11b62f26e)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x15369f28e)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 2 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 27 2 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 24 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 5 6 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1021f43c875)) (.fork (leaf 0x3105209411821441004) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1005f925e)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd65a5348)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x12ce52278)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x11d88a)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x114e22442)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xeadce252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x149e8c288)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x11a884)) (.fork (leaf 0x1a626c49883) (leaf 0x2bd))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x10ae0e264)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xdf5b736c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x13766727e)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xcbd90240)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0x10915f) (leaf 0x12163b272)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf5de4258)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x14a8e4)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 22 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 7 7 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xe21a418829)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf95eb25a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd0d9a244)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x126645274)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb7d68236)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x10de14426)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xe35bf24e)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13e6754e8)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1822f45c8b5)) (.fork (leaf 0x13623c4688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x105603404)) (leaf 0x1d234464849))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd9dac356)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x1306594b0)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc2d7e23c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1378be)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12b8a6)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x150e9a28c)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 24 3 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 11 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 36 5 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 45 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1d638c35863)) (.fork (leaf 0x12a23442883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10b13f) (leaf 0xfe5f525e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd55a3344)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x13c8c8)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbcd722e2)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x113e2043e)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xe8dca252)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10a177) (leaf 0x1448d8)) (leaf 0x20238460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb255d2b8)) (.fork (leaf 0x1a62cc4a893) (leaf 0x2b5))) (.fork (.fork (leaf 0xba14426845) (leaf 0x109e0c264)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xde5b524c)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x13f84e)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xc9d8c240)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11fe38270)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf4de2258)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x157ea854e)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 16 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 38 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xe21a428849)) (.fork (leaf 0x12622c42883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfbdf025c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x123816)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x128e4a492)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x11c888)) (leaf 0x115195)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11161b268)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe65c5250)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x142e7e284)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1c237c6e8db)) (.fork (leaf 0x19a2b446885) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10760740c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xdc5b124a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x13365f27c)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc6585308)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11d633270)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf1ddc3b6)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1546a128e)) (leaf 0x5209404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 34 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(pinD h 3 1 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 24 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 6 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 2 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 18 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x13a25446885)) (.fork (leaf 0x11e22443883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1025fd260)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd7da834e)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12de54278)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xbfd7823a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf216424819) (leaf 0x1368bc)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xec5d1254)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x14c69128a)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xb4d622c2)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10be10266)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe05b9370)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1408d0)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xcd593242)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x12363f272)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf75e725a)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x14b8e6)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 11 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 4 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 17 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 44 5 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 1 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 26 2 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 8 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1422741081d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf8dea25a)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x122894)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x125643274)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11b886)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10d613424)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xe25bd24e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13be704de)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x19226444887) (leaf 0x15587a))) (.fork (.fork (leaf 0x107145) (leaf 0x104e02262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0xd95ab354)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12fe584ae)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc1d7c23c)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x118e2a26c)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xeedd63aa)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x14fe9828c)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 24 2 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 36 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 5 1 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1ca38c32863)) (.fork (leaf 0x3043085109211421841802) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12f8ae)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd4da2342)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12a64d498)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xbc571238)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11361f43c)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x129822)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x106a0b) (leaf 0x146685286)) (leaf 0x2023f4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xb155b2b4)) (.fork (leaf 0x1a626c4a893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10960b264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x12681c)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x134e6227c)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x120890)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11f637270)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xf45e1258)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1576a754c)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 10 4 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 3 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 47 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xda19426845)) (.fork (leaf 0x12621c42883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xfb5ef25c)) (leaf 0x1822e4588a1))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xd2d9e244)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x128649490)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xba56d2d8)) (leaf 0x3283505a09812a24842014)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe5dc4250)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x141e7c284)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2374688cd)) (.fork (leaf 0x15a27446885) (leaf 0x15787e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x106e0640a)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xdbdb024a)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13e8cc)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc4d82302)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11c63126e)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x153ea028e)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 21 4 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 34 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 2 7 (by decide))⟩,(low h 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 41 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 24 6 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3105208c11021441004) (leaf 0x153876))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1015fb260)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd75a7248)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12d653278)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbed7623a)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xb215424819) (leaf 0x115623444)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x12a824)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x1458da)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb4561234)) (.fork (leaf 0x1a62cc49883) (leaf 0x63e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x133836)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xdfdb836e)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x13866927e)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x121892)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12263d272)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x12d8aa)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x15eeb6294)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 23 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 4 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(finish h)⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 38 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1021fc3e871) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12e82c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd1d9c244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x126e4648a)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xb85692d0)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xe214427849) (leaf 0x10e615428)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe45c124e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x13f6774ec)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x15623c45883) (leaf 0x15687c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x105e04406)) (leaf 0x1d232444849))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x12589a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x130e5a4b2)) (leaf 0x1181f5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xc3d8023c)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11a62d26e)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf05d9256)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1478de)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 21 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 33 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 2 3 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 36 6 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 5 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 46 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1021f43886d)) (.fork (leaf 0x18a25446885) (leaf 0x152874))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xff5f725e)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd5da4346)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12c651278)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xbdd742e6)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x114621440)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x148e8a288)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb355f2bc)) (.fork (leaf 0x1a625c49883) (leaf 0x2b9))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x10a60d264)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdedb636a)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x13666527e)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xcad8e240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x139842)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf55e3258)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x15b6af55c)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 13 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 38 3 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xe21b42884d)) (.fork (leaf 0x11621441803) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfc5f125c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd3da0246)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x12964b494)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xbb56f238)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13583a)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe75c7250)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1438d6)) (leaf 0x2023fc7e8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x119802)) (.fork (leaf 0x19a2b44e88d) (leaf 0x18c711620))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1328b4)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xdcdb224a)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x133e6027c)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc758730c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11de34466)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12c8a8)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x148860)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 3 2 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 6 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 31 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 47 0 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x16a2944a885)) (.fork (leaf 0x12e23c43883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1035ff260)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd85a9350)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x13d84a)) (leaf 0x1fe3bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc0d7a2f2)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x116e2626c)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xecdd23a2)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14d69328a)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb5d642c6)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10c611420)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xe0dba372)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13a66d280)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xce595242)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf7de825a)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0x1626bd296)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 11 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 17 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 1 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 39 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x259c40389689c0737bc6f98c851bda264c4c8895f12c225344a789411256380446588dd11da23f44868905120e039c26587ae9c03253c4a689931322230c46280e9099a1eba6fecdf91bfa263a6fcc9811b8a260a6fecdfd1bee37ec4be897f12ce25a46fc890f125e32044af8dff929a200c4a74c81990225126fcc96912ce24143fd89069bf737dc6fd89149bef37dc6f688fe9bef37dc64288ee9bef37cc6fb88de9bfb37bc6fe4df39bde37cc4664def9bde37c445c4def9bde36fc6f588a3114a226444d888b10ee21c43ee88729bfb37f46f98df71bf637b46428965190225144b1894f129a233446f88ef11fe2454497890f1222241448388fd11da237446588c3118a03bc26787ae990337ec6f78df11be637dc6428ded1a5632046fa8913114624b445c8947119a24a446f890f11de23fa6fdcdfb1bda24026fdcdfb190a23c26fdcdf71bf623826fbcdf31bee23426f9cdf31be222ea6f9cdef1be622a26f7cdbf1bde22326dfc8851b7e221a6facdf5126937f66fe8ded190a37ec6fb8df11be625244a589351a5624b46408913120223c447088d11176229c6fac8990fc6226a640c935120a1fdc4834d2b926a246c3fe891c9bfb37f46fb8dfb1bda32146f88def126224cc48d891d1a5622ec46888e111e224044898915120a23fc47788df119a22e4640888d1146028444c4c81910a32044434d2b9be637bc45388a91136223469588869bfb37f46f68c851bf637dc6f88df31bde37ac48b8919120a240447888e1119e234446188bb114e22a444c888f002221c443b4df79be237dc45e4df1916237044594dfd9bda37f44814ded91ea372c47b4dfd990a37f44794c8591ca370c4734dfd9bf637f44714dfb9bf637dc46988d5118622f44588c85116537f66fe8dfb11ad37f66fe8ded118137f66fe8df1115d37f66fe8df5112d37f66fe8df9110537f663a8c7310dd37ee6f68df7117d37b66f88ded115937c66fa8df1112937d66fc8df5110137e66398c7110d937de6f68df3115537b66f88ded112537c66fa8df110fd37d66388c6f10d537ce6f68def112137b66f88ded10f937c66378c6d10d137be6f68deb10f537b66368c6b10cd37ae6358c6910c9379e6f38c2c9bd330ac6f3c7c11851376e6ed8afa9bcb376c57c4de39bb62bda6f0cddb15e9377e6ed8af29bbb2bc46edc7b915dd3766004882b0015375e00488290015375600488270015374e0028825000d37460028823000d373e0028821000d373600488090015372e00287f3000d372600087ef0005371e00087ed0005371600087eb0005370e00087e90005370600087e5000536fe00087e1000536f63e187bb0fa536ee3e087b90fa136e63dd87c30f9d36de3dc87c10f9936d6394800a9b671c9c0054db18e4a002a6d7c723001536b6390800a9b571c7c0054da98e3a002a6d3c71b0015369638c800a9b471c5c0054da18e2a002a6cfc71100153676387800a9b371c340054d9980161c2c0044d9780161c240044d9580161c1c0044d9380161c140044d9180161c0c0044d8f8d5e001a6c6c6ad000d362e35580069b131aa40034d878d4e001a6c2c6a5000d360e34a80069b031a4c0034d7f8d22001a6bec68f000d35ee34680069af31a2c0034d778d12001a6bac687000d35ce34180069ae31a040034d6f8cfe001a6b6c67d000d35ae33d80069ad319e40034d678cee001a6b2c0070cea00126b1c0070ce600126b0c0070ce200126afc6630005357633080029ab714fc0014d598a7a000a6abc53b0005355627c800a9aa713dc0054d5189ea002a6a7c4e30005353623b80069a9711d40034d4988e6001a6a3c471000d351623780069a8711b40034d4188d6001a69fc469000d34f623380069a7711940034d3988c6000a69bc44f000534d622680029a67112c0014d318886000a697c441000534b621f80029a5710f40014d298876000a693c33d0011349619d80089a470ce40044d21866e002268fc3350011347619980089a370cc40044d19862a002268bc3130011345618880089a270c3c0044d11861a0022687c30b0011343618380089a170c140044d0986060022683c3010011341617f80089a07002417e800a9a03002417d800a99ff002417c800a99fb002417b800a99f70b4c0024cf985a2001267bc2cf000933d6166800499e70b2c0024cf185920012677c2c7000933b6162800499d70b0c0024ce9855e0012673c2ad00093396155800499c70aa40024ce1854a001266fc2a300093376150800499b7001414f800699b3001414e800699af001414d800699ab001414c800699a70a2c0004cd185120002667c287000133361428000999706340004cc983160002663c189000133160c38000998704d40044cc18266002265fc131001132f60978008997704b40044cb98256002265bc129001132d60938008996704940044cb182360002657c119000132b608b8000995704540004ca982260002653c1110001329603280049947018c0024ca180c2001264fc05f0009327602d8000993701640004c9980ae000264bc0550001325600080530005324e000805100053246000804f0005323e000804d0005323601f8000991700f40004c8980760002643c0390001321601b8000990700d40004c818046000263fc021000131f600f800098f700740004c798036) (ReplayFast.packedGroup 6 0x5da7dcc15102c236ea7dbc32b0f893ed63df865d10a6196a7d9c4310f593ec63e38f531f593ebe6f88e089f5b1e643e34fab95fa18bc57f4fa98c461eb27d3c1971c513e962f887b69f471ebc79b810701023e127d0c49f094236e27cfc3d71b6d3e763cd87c69f37067c09b81be9f331f1c3ca884f0f353e5e32e87be9f2b1e543e34f778f5e01b406b81089efb3df47bb4f93871e0e143bd4f918f523e3e33586f69f1b1efc13f87df05053e2e2fc86010f6a065c3d94f89838a1ec27a5cf4b012603027c3c6650db61bea7c2c0d501ba36da7c1c7b30bee16dc2d84f5b82b205346dd4f4b9e9602fc3f88f5a9f030e6c1e04f7f832e06a42c34f7d843e17ec3da4f7b8d621b4437d4f79844a1edc7bbc6030f653dd6043806b018d3dce3d2872d0eed3b6e0718edb1b6d35d637d8d750ded3dc630486010f6605340d28ede9edf054c0ab87c89edb0a0440b827e9ed7176c7b4c5f90c393d9e24085530b053d963d781050fea041a7b1c7ad087220e42194f539ea61d5c3d94f618f6606a40f74f5f84f61efa7aec4df0f5d3b1e1c082391d8d3d6e03c8db69eb31d7c1ec87c69eaf0e0c1df4f5584fa1efa7a9c3a30f893d4608687ae9e9f13b43d74f4d8f663d242aa81a90f693d2e06087d901893d260f687b29e8f18042fc87b30f6a06a40f64f4587821f127a1c5490a9e3d0610587b49e7f1efc11f827a9e7b08cc13d4f3b8d3a1a646dc4f398f5e137441d84da9e6f040c3d74f3580e601a46db4f339b3236441af8f270f8d3cc63e3875d0bf21e843cc4f2f849a1ef2796c6f70df21afc36a8db89e570e141c385809e5307ac3d94f278e6e1cec6de4f258f5e3b846dc84b709b93c8e335866f06e93c862a287b69e3f1bdc42e86fe9e3b151c78dc32902e53c662a085430f953c5e3d684590c4610c278ace0d037214042c34f1385220dd2788c5490f693c3e772837c9e1b04e409f8ee49e17146c29c4d0582e6341418d8dba9e130afc3de4f0783d21eca782c6c91d813c0e3d786c309da136277ccef917453c0677c8ba09def3bdc5fe4eff9df22e9277ecef9174d3bee77b8bfe9df32e746e88b9e9def2fe46eb8bfa9deb3b846dc854d0b0d3aee28d8eba9d9b3b345dd4ef39d9a2ee2778cecd17793bbe7668bbe9ddb30641af8c1a9dd706f43d84ee98f5e136426d8d731a7a36e2773cdd506113b961a9834b1b753b8e2ea87b49dc311fc2498db89dbf07c43d94edd8f620e140de4ec58f8e101476283531b753b6e25d80e50f693b662a381789daf0dfc40583789dab199c37b4ed384a21ef2768c6b30d7a36e2767c7b1032e38a2766cbb51ba62eda765c38f1d931d243d84ec786460c22762c4051a421022761c6c11d831cc43bb4ebf8db236e26afc139029a05e26adc7c70f321e5c6ad8d5f0f953af63cb87c69d77144c6de4eb98a92161275bc5490bbe161275ac17102e632cc759cd131b753ac6197803102e13abe39983490f7d3ab63e387b31af235d42d58da70f253aae68f8d2506f93aa639a873b06523a9e1be881f06ed3a966bf8ea39a7636e2750c7b30b6216ac2a68e9f9afe36e274ec6cf1b713a6e3d9854b0a1616c274cce0d0a0206e42c04e97894a16ba74acdb90d9e1d6c3cb4e938a2a147c6de4e918d9e1ad437e4e8f85ce0b8c37b86670f7d3a3603881bc9d1700a403b80be9d130e141c7877c9d0f0b0437c4e85879e1da43e34e838f8e1d643d087991b561df2740c7b50ec613242ea4e7f88161f1a73ecdd71b7539ee0e187b09cf310243e34e77890e160273ac2530f7939ce6338c769ce3319463b4dc99b922dda737cdc916e939b66e48b729cd737245b84e699b922dba640cc811465399e6408a309ccb32045174e63990228b2730cc811455397e6408a289bfb37f44e34e019c0226ca72ece011361396e70089ae9cb338044d64e579c0226aa6fccdf9131939566fc898a9ca737e44c44e519bf2261a727cdf9130937ee6fd897a9c9b37ec4bc4df79bee2572725cdf712b537ce6f989269c9337cc4924e0f9c1e242a723ce0f121137b66f688fa9c8b37b447c4c85990a23aa721cc8511d137be6f788da9c1338244644e419c12231a6f8cdf1116d38fe6f888b49b7f36fc4454e3d9b7e22226f5cdeb10f138ee6f588769c7331a44314e378f861d2a71ac7c30ac538ce3dd84269c631f041d24e2f8f820e4a716c7b9048938ae37b86f91ade216c6dc4e29838e1ec2713c7ad002a1f5400b4e258a923884711c39b0f6538862a485551c3f07bc3d94e1d812601c415980c49c371b6434b4e198466093270bc6c50bea1dda70ac75d0ef1384e1a883591b7538463d88071038537265b58dc916d932065128dc7144d37ee6fb89611bf63202705c095012e1ecc6db84a91b9e36e26fbcdf31bee382a6fdcdf71bf624ba6f9ce0f1be624326fbcdf31bee2442707c905120e383603a87af092201ec3d64e0b925625044a18d2b124937ce6f98ded11f937ce6f98c8511d937ce6f78df311b937be7048def1195382646188c51c07380c23087ae9c07012c22e87ac9bfb38046fe89b49c03269c6e689a89bfb37f46fd8df7134626447038e01128a24b4497891b121e027c4824e019bf237f46f78df3190a37dc6f689a31c0e26944c68e0512f2257c70088cb11ba380c47688fd1221381e4c989910ffe24d2702c9931322)) (q (ReplayFast.packedGroup 6 0x3eda825d04b1df53fee7fd8ef6a0972fbc8254ffb97da3fea828d0512099414e829904e9fff3ffc7fe506ba0d641a2828d0511ddd414e8298ef09fff3ffc766506ba0d63bca828d0511765414e8298bb09fff3ffc5d7506ba0d62eb2828d0511df9414e8298efe9fff3ffc77c506ba0d63c02828cb8f20a1414e5c690529fff2e2c7ff506b971241aa6eecadb1bb9416682c9042a0b7416c82a505da0ba415a839d07320dd400e8019000a0db41b45519070a0eb29ec83a4c8199024112733ce6720c9399673290669cc7398c83d4e619cc241f2802d0051422397a72bc9951cad393e4b58e4e9bdf37bc7074e439c86391a6f7cdef1bd9390e7218e449bdf37bc6424e439c862364720889d1c7d38f671e8e3910e93d667ac8ff69e5b1a843de4e7398be39cc62d8c5918ae39c4631883718c1424629a90909fab3f543e25013a0261eba815c1cb20553bd677a87b09d233a447964d059a0a05e2756cd771d59409e24290269fdf3fbc3d84f9b9f361ec27b3cf670f613b1e6ea8ec69ed73dac3db4f738bde3dca7a3cf7d1e8d3ade75b87b0a207383424b51019c1a126270dcdd11c3543fe1df87c49be337c43d74df99bf21eba7a9c75f1ea543f60e187b09edb3db43df50fb9ba60b5287ccdcb00cd43de6e08040a1eb083c3da50f384121ed2878c2050f6943be30e87b6a1db371427250eb8ba61ed2874c24f0f79439e1df87c4a1cb1e4c3e350e3802e1eb2870c5ab0f65437e2eb87b4a1bb16a43d950db8b661eca86cc5b10f65435e2d687b2a1ab16143d84e31a05e38c2869cdc108a143466e684fa9c17022470550cf9ba21a5a866cdc50239432e20387c6a193081c3da50c788061f1a862c40d0f8d430e32a87bca183375438950bf83821ec26e1cdc300b942f61e187c4a1770f1c3e250b989b61eba85bc4d90f5d42d621c87aca16710dc3d650b1820e1eba857c5830f6142b62c087b0a15704243d750a982161eba853c27f0f7d42966e782a6a1470a0c3df50a1820a1eba84fc0190f59427600a87aca137194c3de50998ca21ef284bc7af0d8a13b426e5095833a15743d950938f6e17a4276861ca123380c22b85370f5e1ddc03882e51e6d423e32c87be9d0b3d6474287b4a11b1efc13e827b0526381a845c087012636da844cdcf0d0940563de82bb052200ac70c4ff18e7e1cf43e5502fa05e3fc26b3c4d91eba359c6c29014a10f0ca40b850859bae0c5a6e3cdc7031d420e2a48f4ca103380c22d827a9b7f36fc450507f9b7e227a802d005146d41f68028a38a0f7401451d507995222a5283bca91152d41d65488a92a007400c55f5073a0062b02838d003157940068008acea0df4004568506da0022b327ffcfff172d41ae7ff8b949ffb3ff45e350699ffa2f127fdcffb17e93ede7db8c049ff33fe46064ff39fe630ca7e8cfd118753fd67fa8c4aa0cf401451e5065a00a28fa831ca91153141865488a9aa0bf2a4454e505da0062b0a82dd003158941668018ac6a0af40045695055a0022b52829cfff173141467ff8b9aa09f3ff45e4504d9ffa2f2a825cffb17ed41267db8c06a08f3fe46075045a00a2902821d00115ad41067fa8c4c9c0338044e2503f9fe630d281ecfd1187937f66fe89dca07715142a38374a073148c28b8dbca06f1ec480d8581092a36e281ac137027a36ea819c37506fa0a3466587c8a06333a467180c4a05f0e743e2502d883a10643e5502b8f6a024c0ea90299f0a082a813ce0d091a02fc812c0290f59403e3cf900ea0471ec40408e7aa0430f143e2501f8a0e13f46de501d80de02fa80dc7b10b0a35042c0501982761eb280bc07d1b6d40566a58db8a0271bec26c84db1b163b82808c171027a3ad2807c6cf0df536c66d88dbca01b1f1c1e687b49ea73d4c1fa879aa017350477150099a86351c7714edd9dba32dc73d500780da36da726c5490b0d37ee21a87ac9c771b043cf87789bd71efc16c8f8d1c0f095412d87c89bf333bc67d810a9be333ac67b810a9eef1ebc7bb81091c1303846db4e058f021ddc3af83f09beb37d449e4dfd9bfa38067008e051be6383c6f68c851bde38246f88dbf113e22646fc899f13223924052891a9c0b38146fb8df9133e381c49e4e059bf2268472a899f1c0a25d26facdf51a56392449f4df59bea36fc44f8df11c1237bc6428ded1c1e34ac4904dbf9b7e37ac71c886110be38ec43887d710e537e66fc8dfb1c96253c4a68e4d12ce200c4b45005832a28d2801cab91f4a2aea800c7b715963df45644fff9722373c5c94ffd9ffa1efc3608bc29ffb3ff43d78bc305ca2f027fecbc30d962f027fdcbf11baa2fca7dbcc031f6e30027fccc091bb2302a7facc4718923fd47fbc7650f693fd66248f59188d3fce61787c51d9630c27e8cc3718723f447f8cf530f8d3f467e887c49fdf065c0e14fed9b763b9418d83769fd73b9473f4fe982ba05543e44fe795fa189457f4fe596222c4c31e86330f953f8e00c800f001a1f227f0c3211eb53f7e01481709fbb022c04887c89fb73d6c0b94fd98b5e1eca7e3c7b50bee3f1a7ebcdd31b713f561e3839b1f613f4e2a781a90f653f4661b839d18713f3e2c387b09f9b316462e4fcb87360f1a7e4c6370c623c627e3c5491dc53f162a48f829f871f141cf83c29f831d241f3877c9f7f08343da4fbd829e052c3e44fbb9eb6) (ReplayFast.packedGroup 6 0x22c703908a9d2f158474b517f86aa0d346dd517d897a12e46dc517b9cc229328bcd0e11a8e43628bbcafd046a2bfa804c7c70f661ed43ae8ebd1d3a156c8048fd89ec338847b087b4a2eb1ebc7c290aaa2e717e47c587b5043e387a748c2951d2145c611790a4a2df0a441bd516d9d3a3a7a8b5c7af08ae120c85b4fb59d3a1bf26c7cd8f1f6945a66bf8e2aa07327dc81c89f4a2cf34447a9915d1b753f863de82911e5d3f6e3ed813f1fb53b662a38ed91fc205c28b2c8990066226a8b1ca431fa629128b0cc1b1c2630628afc9cb02b6272274ec6d51d3945766e68f26a2b734446dd515981523d228abc94f01be25328aacf491a2e3b7a74fc6fd10ae1be279ecf3d0f7d350e6a18e9ea2a73d6c78351518f5a37ec41e90b4a29f38a40bb8cbd1d6545360cc8e28a28b384c7ca5149979a45245e74ef798363c9c60c4ffd9b7a154428990de9c7f1cc43c04c859c1a01fc85651498dc645227fccce91dbd36fe72c8dbf1ca2396c4e08ff91cae279c8868e61190a39744e189d713da38046fe89db13de3954503904f1c7e3ff4501904d14ae294c77b8a6f14d6299c780906120c641dc82b8ef91dfe400c7fb90551bbe37845858b09160e2c8458e8b19166e2ccc5979065169e2d2c8a2514b84823b9a7f4cfbd1fd236ea8a4c6e11b71451e5918b1f220e2cdc5998b4d169245168229143a0e22e0c5c0910920d62f9483d500d8bee18048065141a10a36ea89fc7c7227b17e43da513b9eb605da810c3a1204144e6018832d02e134be3de8445213634bc6fd51378f8a40c489ac2b3217944ce6918eb4a2630af43e2512f9e4644b614b87bc9cd339a45be512b965a2d1a894cb2d168541d65818b149c87390c58d4ddd96062c6a77ecefd1bb941b68368ddca0ef298c83b5069a0d241d2893ca6320e940168028a489def3bdc5274def93c627ea7dbcfb7140144364f18a00a09326f44e74e57937a27527f9cff31cad393e7278e56a0df41bc721ce432087410c77ecefd1ddf3bbc834d0691ffb3ff477bcef71df73bec7dbcfb71cb3396482450139aea404a72cce591ff33fe47f9cdf51fe536fe6df910ca0ff41fc6f74e49a0fe39226f9d07f1be5449683f910ca0df41fc8374e43a0fe390a821d07f20853bf683f8efc9ddf41fc7775069a0fe41a27fed07f1ff93bde83f8ef69df741fc77d4fb7a0fe3eda824d07f2091396683f8e589ff341fc7fc4ff3a0fe3fca7d7d07f1f5d40fe83f903e9beb41fc6fa51238c1e1d3a890c6e50935447e3a08526a23b1d04214511b8ed61d3288cc22d0759445e1168394a22b0bd4179511385ea0272888c36502cd443e1b282469bef0e9c0b24df39be637da886cdf312ad3926724910c9f5f3ebc4a9503fa07e254a6f7cdef12a544366f789589beb37bc6fa507da0fa3152820d04118a5442e83e8c529bcf30846f34ded983e379a825d04b182d41ee83d8c16a0a341446f65109a0a22f6a833d06717b537265a98dc8a0cb2d4c832510796a24192882cb2716753fde5928b3a9c732c9c59e4ddb9bb62c3a82ccddb1619415e82b8b0ca0bf417c82c4f01a0be3c02779cef31e0138fe52d8a729c832964539504794b229d2640ca0b190139565068c809bfb37f44f94e4b9c9639526fbcdf7208d321672590469f5f3ebc49c4def9bde24e281fcdef207d391662b8c5c9c7b21c471e503d90e240f2707c87320793fee7fd8c14a0a7414c7074deda0a62f72835d05317ad3ffe7ff906a9c8f3ffc5e94e0f9ffe2f62835d06b17a9397e8358bd09bdf37bc4904df39bde37ca7d7cdef1f5d41066229040a0fb310c8204ff598823fd26f3cc271bcd37a66128de8a0972fac825507b97d2412a828cb8720a1419e5c290509b932da46e4506596ce3722737cb651cdd41165b18e6e9cdb2d84736507196be39b2735cb5d1cd540065ad8e6a9cd32d64734506fa0de2c5a721ce43160941be7218b009bb72bb46ed505795d6376a6f2cae91bc941565738de49bc72b946f14ddf95c6378a6f0cae11bc1410e8218dde9bbb2b746ef4e439c863772821ce4315bd416655b90589e032ad482c505b9566416a77ccab120b54176557905c9dff2ab482e5073955641ca801caa920e53bf677e9002a0db2a948014e439c8641b277ece43154d417e547905e9de72a3482f506195164182766ca8920c1418e54390629de32a148315077950641da83cca8120ed3bbe7779078a0eb29f483c4e439c8641d2777ca7f1c87390c530506994ca390e7218a469ffb390c5254c8194463202733ca211ccd413e50f8e669ccb2874732504d94363992731ca191cc5398650b8e629def3bdc730500594263982721ce4320093bde50a8e439c8627e277dc9fd1c87390c4f04fb793ca390e72189cca0932744721ce431375396672189be9cbb267472e4e5b9336396a7fccff91cb1395e4cb8e589c87390c72b4ff99c86266272ac9771ca9411e4ba8e549ca725cc7294e5192e2394a7f9cff31ca1393e4b68e509c87390c7274ff392de390e72189509beb390c4aa4df39be637d2724ce491be9390e7218936a07f24ec721ce43123d3ebe72189229b7f36fc7d7507fa0fe3eba738cc611ce13f466318e709c7b217c71e503d90c238f26f3cde7207937a66f48fd09bcf379c81f4de99bd23fca825d04b208d3fee7fd8ff8a097412c8244ffb9ff6))) (q (q (ReplayFast.packedGroup 6 0x3e367c690a72146380c7d9862b0f5936c66d18db11f294a3e3339288a51b308c7768deca1732c4c31c8b109d031ed42a48e809b1f363c85c528ba4fa0e143bb5289868e1efa943c5f70bf21ecc1cd87c69cbb0d1418f837499030ddc1ba83451dc946267578374a2d334ec8b486f8a2cb32ec75951439ef243ba935c75d1d7949a6934926b2285480e93592692405451e934926b228d442693592692211462e9359269231547be8f79165231136fe8f7926b22ca49a46df5053a4d6414a7ffd26b1ffd397e9358e5ea0df47bc8b2906ea08747bc8b290429ddf47bc8b28eee9df745948f78efa9cb347bc8b28e589bfb37f46404e559bfa395283fd16520fd39268b28e489f5f45947d7503fa2ca40fa6fad1651be93ede8b291ef1f6d395e8f78e569fe745947f94df39be63972892d1652249390e8f791651c8541469359050a09749a48255049a3de412283dd26920f53fee9348ffaa0cf49ac833506ba4d641aa723d26b1c8d41a68f7916520d13bf68b291ef1df94a168f789c0a50747bc4e14e019c02276a928d2510f614a0615e8f2ca4ff1ebc8ba8f850d8e474c3df873123093b563608ed4a4fb0e3c3e2527b8052421a93cc50502821eb28adcd2122b53f8e3d6828d04d609bc7f152778f660e7c6898e1ea4eb3a746dc87671d7949ce28c85110f953ace6928eb2a4e346443d6526fa30a1eb2936c35306360df26a7cd7f1a9e36e436687ca9cd7400473591ff2251392e7068e0309a642826ffc7630ef142560d190950f6937f670089df1bf937ce8b28df312d2259c6ff8e4aa3ff2d548ff8b56a4d72ea493587bd22622eaa935cba90d422eaa934cc131d5e3042700ce0123df47bc3d689b9028226da8f7c9b90a0a26da725d1251c9545de8bb91ef0f7935b66b78d6d1f65499e15d8f44991703842618db71ba23b42670c0910116422c6708c8aa4b3066c92c52658c4e3eca79ec2911e7a1efa931cafd04762bfa930c1431dcd40a681487b4a4bf3b943e3525d908e1dea79ec0491e79320e79b8c832155496e15d90e6a4b3021c7a44feb9fd61f1a92bd03d083e38f292ad0b51f6635146b88e9ca4a737bc802525180fe3baa927cca11e9149368598d3f1f65492e27886f6a49313c49224c7b98f61f22923c37910360df2922d12f06e9490e351869f21ce0c9c3de52419a4a3efa91fd0eb1a96437a91ecd491a9a3b8a91dc6d51d7948e691c87b4a0631f1481882b31e8948e675d90dea46f461c86c5235856636da8a6c137229948ce81a8d111c3d48c66e586cf1e7548be1d781af1c3d48b616d82e1211548ae6d68f94a4530e7c70f512fa25e1bda913c6650db61c02745ce8b077a46d28f4c32523d148967018f62a44736243c3878d1d41488637d88550df9487e85b8d3d217148763d784571e7242dc6c59190a43742dc85c8d3d1b163cea90cc7af08ae123485b52179a36456a77ac3971e89345668a90bc9dc31ec47708ef51ad242b2789c3271e25485660d915d183144265918b37169a41148328b832212451c83d8b0717ca37848359003170241e48388a67169229345998e61163a27fc5898b110c7640e2901cbdf2405484e5bd866f16f140563de8327202945768ae8e12a4232c4c40c8b10a41f2bf41218afea41b290c84a8a44a41740bc85e5209929e12ec4a6517ba00627fc8bd9078a40f2934533517ba2f6299a902cbcd179e0bb41758db6a40746a48a352019236025448e51ff9682207459f51fd8dba139c37d51fb9d3a368a6a9cf631aa614e28fcd03d23ef108c71e51f59ae647b28f9c7b102763baa8c2c7bf08b646128f8c7c70d8247928f7cafd0c562bfa769c629218143a687488151da538b63df87ad0c5e38b270ac5e11c2947b674e8f3b0e0147ae5a08b3f04c2095c3e451e9863a36ea8e8c03123a1368e6d18f949ffb3ff43da4da39b463af28f3c3a11e9142c673a8f85216147962f18e14a3c7400c5c08de120e22c1c5a591e196322cba8efc4a51c1547761c69170a3b740f42128e3ca3b33e148e951d78f161c028eacf371006043a8e9cf510fce42aa8e4ca67239143b636e90eca3a30aec05f4e7585b20b7c6db4cd38f7a0a3c1bd917f19a6343473a51cf9682097c59f51cda11603128e5c91b094a24728e4d0792005471e3bb88510efd47163ae85e10ef5470e5288a6aa3831ef48c2c7bf0cce461274bce970f65450e6ee8b35169e411483a8b311696450a8dfc4ff0f5946f66e88db8a37712a46dc51b9865a3c4a8dbd0e51c2645be196916ea36b04ec7ef51b38c4e42228d8cd491d3946be149802f1b8546b602280470f9146ae2f1875d0ef946a65e686df179d464e2af9192a34f025c6db51a58f5e383403b90b72347115c3d651a19d76156486f519f9d3a3af28cec72b0e5e36f27ebc4a91fae36da8c3c50f230d46268928e511cb627048c4519b8f7e0a341bd8cd12145466617490cca32f2d0412e8b3ea32b0adc8b85193884243428c8c47d091e36e2666c7bf2302333440a8f54a31f10847b1518d93963ee44e4518b963e2ccc5a790451706442483d8be520d62e048388b4916962d0459f8b2f04ba2c646db8b1304962c426a1cd8b1a8546264e98e571396393c2c7891d20fd461e2858dbca30b188c8474ccd8f7e429c7af822f2301322e7aa8f5f191633343e451838bca1d743bd51818122) (ReplayFast.packedGroup 6 0x3e8e3d78fa31cea0b7c036930a9bcf13b43db532d8f6e4cb43e28de71e9e186c27687af04261ed4398841123e13d3e10b8f4e9bcf4cb40da87c50ae215ec93e84ed10861ebc10b82130f6a1d1436087311c2a1de43e3876106523e0e3e290bb205e0e6c7c187b3230e4c740bb532da6621f142bf857d0ae215ec93e932d0d82379c3d6873108b634e429c87b709da13c442184e906523c0c03891d125024b3c87387bd0572199c311927f0cbe1c046978d5d0f694cf67c28db70f6a035c99dc75d0bf23b8a6f3d0170f89327e2fc92a0a02f4c7419491b4a3834c743e28329217607340bb4cdda05e435a996c7c50f6e13b4278932d10864cc466e84110f8d337636083e519ba1ed43988e149d173a746d84cdd8f8a20b4398931d0f5e01c43e286c119ba380c13b8e8b238133763e287af00e244dc7a88f8519ba02fc7d4931d08b63a2c3d6532da6621f1427884ed0f5e01c479b8e030c2a104441687c7226e3ddc15c90db017e00cc0098fb30c5e1eb27bbd24f1eee4cb43da52d180664b4480b8c9f017d405e01992d1017e33a480b51c1a3a247043d64fa980623ea43de52dfa5be1eca89fc3cb07a644fa7d4c03300523ea47d952df89523f62650c0c726123282884cfe722114bde97b8f5e992b325496f4ffb9ff6379a700ce0113e14a0e70089ee9be737cc94153399236247490091df0f654cde36986d70f954cd60d48197215d4cce28287ad028a14043d8533182461ebc27787b69fc70a4c7f14f3f89263cfa93ad2750f8d42c685887ae9917035c645521b8dce486a8b9c60122e5459e69091669a5f34bc3d64d679ace1eba96cc02925b14c0e98187c6a60f151498351bf80e246fa746ce8d0f613bd62088ef4a29b45343d851af832646ba8d2c0712349477615a91dca1b701f486d5261868a49827c4cf890f61497692e877ea3a7474c3d751dba3b61eb2997cfd31f7d4cb63ae8ee2a657078485e53298cce47b2993c7c51e360ca40f08f44a3c7478c0b952ff965e2cc497f8b2aa3c707841e452d9806600c478b87bca50b42f40f081729cb744947288e5b250a1ecc53c92011de241fc77f8e4f1bbe395c96c8b0913fe2c747308b33149a2d3c533904520f2478c95351a38f6617dc8d15303843a4c0a8d1c54921b13afe3688ebe9fcf483c7f387bea49f493c3d7532580e201dc99291a30f5d4c967068071258d4c8e81d87b6a6433b241ef931f9eb21df298ec5470f6d3b2693e8ec8a6371edc2fb90eea633391c5f3531783c205bc0634e798f8e3de473c53158f6e16e430090eea30b1efc3609184a6273b0c3df53118bde3b443bb530f94864254522530d827a0e4411e8ee6a6171ebc10991d8a18f1f1c73c8831218d4c2605f8ce5018d4ad63d981972569436e15c838d2149454e8a987b29d47436475190daa60f151c81d883106f546fe3d88e0d00de46fc8565305843640ca981c39b1cfd427e3ed909ea5d34ba43d7530186521f1276bc34b1dad3fb609e81371dca3fb476bc3411dad4bfe594921120e9484e5a58e6f25d6484a927c21322e9438e1ae87c89c4f1eb4713909d21c6009c64387c8994b329492752fd86820d1481a8dbb03323e22909d28d24264bee5c092a6a5f31cc435b8778a5ef1efc02380450f660dec851919b1a463dbc8088e1f1e5231e466591ac990b1ebc64292f580924ba2805cd3d2015382606b8e08a5e7348469190faa5e3034c3e452ef86964042976ce6f254e2e04975d0711cda47fc5a252e9a152200479b52e782fe39f293cc52924f23e2484a819725c13e267c487f9217d4b966e58db6a5c7106c20b8f189f471ebc1098fa2a5c31ed43ae90dea5bf3dbc10c819703e54b763ad8db89cef13fc73b52dba33a36f43ac877ca5031f1494090e6a2d71ebc275916a994332846db5267a4ce1f126d4cda51b523eb296cc9e922be41226c1d29f0a71436686c8d8321b54b5e3628778a58f1ebc27685f3258d4b563d091aaa5a71ebc79b8f5105c23e12968c03301814b3e8738ce321754b3681781d321ad3cfe23f84ed1f6937ae0488093010e022c3df8e751bd6012479f908a9d973b2c85d52cb8d8a1bf2964c6c50f5d4b1e36290b6a0a3441c5a6904517062d248388b8120a22d148008b7f20a6412c5ef8be4a58b381c6db52c3929e25349048edb0f694b066dd8319072e42ea73ed039252639f2929d00320e62a8489391c324a54afe6f492bd97c24aee7fd8c1ca57347ac5a452b79236022448e52739cb64a1277ac3191de9498618f838b24c146868d087b49abb357493952b5a1163d2288bd117029149861209260a5673d8486a52b184861eb2957c635219d499e1939266a38727dc28e89f4a41b3be482d8aa11de248348e152a79706414483592a6a46748cc58952ad9e261ef28d0d1a11b7948ce31d8b109d6704dc09e8d251d6648ca8bbc7b3069645da955d21d0f5949463d8813b24a145de7728f5b0332387a94cc7b109fe123494c88492159483e90791770f594aa68289053254f2f9483d52a5a10e342c75a52a39396461c4e452a18f8e1d748cf529f8a0213fc94ed02502e14076014901ca5371ec427f90369fbf3c347ef52998f6213fc24690aea52f1a847a250198066112480c9086a52b1b1427686f6a2c7290c52291630aaa1ed2949c9f713ea14740c287b4a5231ecc86d884f21ad)) (q (ReplayFast.packedGroup 6 0x2ccc8028b4f224e37248368ddd165e4bb65a592eca7331ed40d087b501aa3d027d5ce0308b63e8c3df52fb9be6395494191631fce4de4503904f14aa29bc8238f0120ae277c4ec89eb140641345288a6b20c23be482a8b0b220a395c4f389ff1cc2293453390631dfe377c5848b23166e4c3c8018de1160e2c7c5998b4f1b92483c58c91ff165e4bea987d163261d4b5e2fa92d6a41f37cc9418e5526f23f9c8b18e41140e413c52a8a6f1e02415c7fb89df13b227ac501904d14a229ac8308ef920aa2c2c5908b3720ca395c4f389ff1cc2293453390631dfe377c5848b1d16662d3c82292a7170241c45a58b2f16322c1c6f09003261f41e483b8a77200a457c8248deea1d343a43de4e55a506283c72a52839be6277c9415163a2c64c3c3d84fe79fce1ef49078fab0f7d4e5e3d684490c523eca9cac1711abe47a2715c6d51c553da63db85dd1ed14e4e01981709be737cc9c8c993266226429c7ce491ca2394c4b3915720fd481e9bc87b122c629744ff8e6514a229ac7788eff1bbe2c248a38b071bc2400c6f790791cc6481a931c69b1b713eae7d592630f594e360658db6a71744b437b53899d5e4912909cb3316322d3c5978dc924254e1e946910aa70b1cac3b08778a7072f3475f8bcea70313243da537f941e4132908cb23166e2ce4594921116394af68358e4717ca4af29bec69f1da94dee35d8778a56318ac95850c99d56432297dcb49168a39bc73692faa0470cfc1a18dbaa00f1ed43d88f890426401c8118f85206a0f6c7a04cfd9a0633f4722910b22c237b29bccb7b225a2de29bbc72f1ff94dd68178f44a6e748643d653718cce1ef28e3cec9070a471a9b7c645219d45563d98b41167e473c12b82611b763f748aa526b8f8e182c9354edb9db63ce29b6c5f5234945c615b82df22e136b63bb8dad0ef54dae3bd88590ef94da698e85310a5214cc6c153678a8a1eda9b2c7b100ee47ca9b1cb1920e22cd45a453618f6e1e847b5535f86fa0dd46678d110f9205f46dd4f098d423c229aec7a70eed3ae62db8eb89abb1f1415d8d5ca6b7253c4a680e1194145ee3da8a9f238645ea9a0c7af0d864d029acc7b31dbe2044794535788be1efa7bccf6b21de3de43da5355890216229a9d28f1e454d463d98f6f1c3e3ca410c80990f913de67a0821f1ef21ecc30687c69cef39dc3d8534f805202fa9a6d31d269537666ec8fb89bb7123401487ac9c0329e46f989d71c0227ac504904f14aa29bc7668ef91caa390477990551bb62c2c8928e5124e6274c4f38a05209a29445358ef11dfe377c5848b231c7241fc7279049221a39845268a6720f2400c6f08b07163e2ce48328e5aa69740d489d53498f4e1b043bc533f868a1efc3608321068a04f4757931d267d438e1ad90e2a6870d14190813d1d5e0dcc9a1534784261ed29a2c80d217d4d0e3df86c1267d49be014803124dd4d0622f90b6a67f44e48da926fa4de1ef2896c66f225935763e2832f1e8934be01880c2a32b17bc396877ca00f1ec40cb8fef2046401a89ecc811dca207c1be533d9d9242b2992c137033e07226eccdd9230d343e98e832902e1349e68f8fbea4fb1bdc94792449b6336c46f3857f0afa15e42bd927d0e8e349c68793250f7a4c7499e53259a4e1a8436287a70dee3b542a390870cde00a401987ad08ae1eb43d386c5258e13847d98213020203fc31587b521de3d7c2e28eaf0a71349e09d81370f5a115c15d87bd0d423d8c69386c50f4e1bdc2708ed50a8e0ca43378d49264a1efa687d31d0652343a693c6c51f21343e99e87bd1a1e1a840bb817100524b640588f630f7e072436287a7197a138437b8f911a9219bc992cfb50f8e1044640533d865e00c40b84d0fa10e00a422b87aca4d340bc1db9287073605dc91bd2370f6536c693e8db10652439a6d8d27d0af615e42bf8de71b6249a420890ef0f8e3dac3008f8b1a1e1b143da87b3043e4cf4992813b206a1eb422b84e101be43d46938f40a64b4c940e4533da432405c3d64db1a4d206d4877931d065242f40b892870f6a1b14109921900521eb2934c7a3258710443e34de79bce13b43db4d0f8c021ecc3e2839f217a343c8b94dfda41e37f46f98e491ca249cc4ec8e01140e413c52a90471de6415c4f58a03209a29445388ecd1df2415458589d313ce27fc7308a4d14da3bc477f8ddf16122c8c71c8df51c9e41246f7900514d241e48018de1160e2c7c59c9065258636dc834919720da451c934932d96564844594533ba6761ed26f3cde70f8a15c42bd87af265a1d146d884110f8d36c610b87b704261ed43d085f925c214b42088db0a65b1ebc6f3932d0f7e4cc43e2857f0afa15c42bd927d082220b43db87c709e201c48e99137267a3cdc89e8cd7057242948ca90bd04ce09b413987bd25a23e3289ec7af23a64cf4985913d1eed4cf616c82df26793c0e1d082b1217936c63e3875d1c2a144c3758db09a731acc3ad87789bcf379c99685710af649f43a287c526621edc30a87af0f7e0ca487392cf1a72365c7d187e71f0534e63e29331263a1edc19487bf0f5e4b3c87385450c2a34e47d187e71f071ebc03882b9249d34e685d902f0f8a1ed469c83971f0604f409b90351dca0d041be4d398f6a1f1c79892e11d523aea6cbc7b51b2e1d8491c51f18f6a1f1c79892e10e763aea7a7c0712615) (ReplayFast.packedGroup 6 0x40146f68cfd224e3bdc8368ddd165e2d2c9758e6f27764ee48358be51ff62f8472393c71cd641bc8ed8029276a05c498b8174a82b1b1c8d489df238a1ddc3bd87b515421d6c1098ef9141e297482a8ec30e5e398453593bd0f7e2d5c9e58ef1220a39d45338eff010e41e46ef80c720064efc0148de124221eb49e4906525362c7c85c8b33169e4fba7ebc91b123a472c95b8fd6a82748146e59382a8231e9c3db540fa00a449aa06d0231e1d502e93994099ca2394c4b4920920fd501e83893ba9c4f393c824509fa7a24bea9fcd3f90f89321e2b68551233a46aa997d32f0f69324e3d680491922324c06d8c8701a636dc11f909f1c4d5016359875b0efd500e1a08eb4a8031d6c3bd4cdfa176337c7a24e198f6e13c43d193149e7b3cf43df53f9890e4fe4245847b1cf31edc2f584f10f4e4c743d687bf009215141948e791d3a4c543d993f727fe1b1c7da92210d4649ec3de87db1c314fde89682911d8e1be29ffc7bf27fe429c1bd8f5f1a4609049fb53ff86820d149fb4e798f6e1f1c2a2841106524c743d68e7906fa33767868029210d39e63d684110682207c1a2837700523ad2763c69f0f793dee9de93e4a48f2f849e38e469db3357c76c8d0502da3f6a87fd3bf1bc22c749e48b3316322d3c87f4feb8f8e0d0c19f8feaa60f1f1c3cf92a0998343cc6608f40a2db1e8c8b650ff965e4e828dec7b51f0a46f2790cddd166a4bfc5a78dc925d94e4677b8deca37b40a466090f2a70325349f3938123794afe5f292bea7f31edc9fc87c70f424e44278937d0f7a0c9c3e253918f6e4fe43e387a127223c84245847b0d8213c474e8fb50df61a8c98e912d0f8a105487f83e706e94ff61ac8f2706a20534742cdd51b754fe63db93f909e21e9c9be87bd064e1f129fcd3911e42103c3db86c1263a4fe43db85eb108213c43d390ef0d82103c3988e8527fa1f12742c5eb1d0a40343c093e90f654ff624387ad0f6e1e9c278937d0f7a17ac420802d0e624c7487786c1081e122c23d93fd24924c1c92386a309561a6c8968f0d27ae36e49d88f7b1d8e05e480787811cf23b940a8856d19b94ff63db8f7d081e0d0c19f93f70f6617dc98a8feb027205e49fdccbb197a3efa9fcc7a707de0fac92486a321fd4fde7ed913aa7eb03643e453f3a0024f1a9f8ce43165d4be63ad92f8a7df308c83c90031bc24f2458c8b2f16964bac9768e6f277637b49dc906b183630645f28f331ff640e45f08def1c8e40149e391271cd641b483a5387a70e3f329f6ceff22124fae6ef93bea73f1ef45948fe5273d47267308de1279647229f4c7c507363b2a909c7bd165242e490953e7929e38244a6539f96664e7a9f2c9df13fe39849e58a6720c64c3c77f90031bbe37849d6d3bf27924eb29f1c6c126b94f464fb89f503064f429f0ce6127954f7e949920f19f94f767e4909aa7b741fc727536b8f421d749b552e793ee4b9c4fa53d999ee33ec73c53d787363d127f5cfeb072e36ea9ead00327a737849e450c5902643129e8c17b0f914f3e0bb87db1e354f369078deca7234e443d387b69c8303347a853918f8a4e443db4e0196824cb29c8cf2109e24df43de832708f6122c24387ad27223804360931d1c821f1c3988779276244b41bb83751a360d4c01693b5210d39063608e9d24c61bec3bc912d2311380670087a70f6d38063e286c108221edc3e384f124c61cc43bc53918bd61eda931c75b24c645b28b1c5c321a9481e60d8dec9fcf3f9c9035379a6f2458c9c88fe71c0145ee8b1917aa5ff3f9c97f5273a72249ca72dd16327223f9c9bc8e5a9bfb4de49c891631bf94a9e9bc92a6a0a34de48285253a2c6494a901d3792405451e9bc9146a213458c9bc9108a3174de48c551efa72247ba6dfd3911fce4de46df506fa2c64e447f3906ea087458c9c890429ddf458c9c88eee9df74e4477d4e59a72239627dbd3911f6d39a69bc8e689fe74e447f94e4fa722393a82ccfe720b141d67f390749c87458c9c88e429bbb3f9c6ee5067a6f2419a834d39122c641a277ed16327223bf282bcfe720ad40168b190049cab39548b18e40a08f458c72a9046a797458c52653c99fce2c1a9e3d37916fd4a0e9418a069be737cc4ec53c5a50628229e1d16314a14f068b18a54a77f3f9c58453bd9fce2c2a9ddd37917014ee69bc8b82a76f37cc4eb53b5827204fc6dd53b39fca4bea8f0d0b923c14e064a7915727013dee7bd8ebf1b721a6c37c53b18df635d46c48db8a75f1ed42ed8fc6a75b2c8c71c932ca6c732d465b8fbe9e0b17d4782532da6f22c8c58f8b39169a41146e492a7228e2e049969362a7570a348d653a9851a0a4c7b753a7a2ba0dea9d2c13d1d19387e0cb8e109ff33fe470f53a38066030a9d0cbdf23524bb292bce551be64a0c7f3939122c6281c8278a5514de4494728927313b227ac501904d14a229ac8308ef920aa2c2c4e989e713fe39845268a6720c63bfc6ef8b09242239047809059220a1eb483f8e4f209237bc8029077200637845838b1f16662d3c6e492ed165e2c646ee8fe520da495c777539f96322cbc976539d882244f2976d37925d939ae8958e6aa73737cc9c891631fce4de44eb89eb140641345288a6b1de23924728927313a6279c4ff8e61149a299c83c905d1bbe2c243da8aa122ae400c83f8de11c9e2c1c8248b1f1bde)))) (q (q (q (ReplayFast.packedGroup 6 0x328c87b87c8994303cc4a687c70f3e38349fc87c523a21ef4363922716522f7c7e88e45189e30fc88591a9253a1ecc61189df0f5a120424a8e9d28861c04896866706f61efc5ab82df0e7635643d684950f664fe47068e0b19421ed4970852d1c29328639d87370f5a449472892731be627ac9e28a770f6624d41098a0f14ba43548278e551d921d149e0913725463c9c81c8a6f1fae274c8ed902d14063b3477e8e591df6279c7db904d20be398c9e19057279629ac5338ef120f2416c929905d20aa37846f193bd27924efc8828b1f1bba48445998b2f1e422d3c5a592eb208a4eec9dc906b17ca3fec5f08e47278e39ac83a92fb96263f9422992faa13f1ecc9fc943f0f8a1edc2db87c70f3e1804849896921de38348e88b290f7a2f7c56c8fd11c8a313c61f910b235229dc61189df213e32843d694490902125475783671a7230646dc8ded0eaa42e495090091542455c9748213224a283c52e8e51230a39549398279068a0d041348ef31be62d5c8c68b3f20ae27ac4e98ff7278a279c883904f140a4dfc9e093c314de29ac7668ef11df23bfc82a8ddf277a4efc9088b1d169a2ccc8228b49280e4a9a650c7b30c0216dc3cf93f91c1a00a49e78ca102e242a409f80490f7e3b0c97c8d730ada1d146ec8ea2a89313a44b487b30f8e18042db8b290f7a2f7c8d4879f253a29dc61189df1c1a1eb424084951d3a510ca2487010d823b443df8b570eaa42e495090091d7a2a848ab92e904261dbc3b89125141e380c52e90d51b06394472a854b24e63bcc6f9905713d63fdc9e2904f278229bc7668ef920aa4ef45908b3720ca512c60c837b1bda099459f8b4d208a4a9c9dd907116922ccc58e93bf1bbe3bfc7788a6b278641345018a0513ea279c29089d31f92272c2cf90cea8971eb43de83511e4e37543148eb50066426e859909b1a6e3f22a24c7b30f8e1e7c30087ad0902125474e944309e613a489686f506f61cdc39d94490f6a1d748e285490e8a48e2a24c66716ae19943d987c70f3e18043d68481092a3a74a218d5912d216dc8d48a7727f224d4706915725d2084c8928a0f1c0629747288e5524e637cc4f593c5209e4f045378ecd20be415c70590d50e8a36f4951903923b640b44e98a031f5e279c8268e4f13fe4f0c8248e6114d637bc9e58ef1200a299c893907720e64bec82d905d1bc62c4c82a93bf1fee2c749de9211166641945a793ef15421d749838ebb0eaa17648688db9098a142478c52fb8c8e190c8594e0b8ada152c8ce8776a13f4fe43d9943f0f8a1edc3e3879f0b6e180487784e9212625a470691d116521ef45ef8ad91fa239146278c3f221646a4611893521563cdc65087ad0902125474e944122ae508406e9125018a3944939909f1d5e0d9c69c8c191b724ce47058ded0eaa4b7c83f90cf254215bc7278aa114ba42e47578e031b06283c7e492fb288f14844fa509f89021254a2087b30f8e1e7c74e94431c1a4fe48e887bd213e44b4333837b288a1efaa20c7c70f3e1ecc740944120115116a1080cd28565092a21c7c71f2a43943ad94418eaa36e2650d34f194250840708fc78f6a1d747e3509f9c1a4fe48e88b290f7a2f7c3e391a90f3e1ecc61189350902125474e87010d661b0476887bf141e1d5485c8047254240248728aa122ae508406680dd224a0314a1594252672394496f8c1906f641fc939856f1bda0a347278a5d213d50fe20887c4a87b00a476c4f578f8a50847ab8f84a82f4fe4706934f282e3c2479f4e859c8a442c2fc8aa10f6a308c4ef8d2f1d0950ee722910b0bf22a843da8c2313be029c15d8e859ee22ca49ef8e8527dd50e623f849309aa50de74e9220a82f4d3c15c802900923dd473a90a925d2505a6f5c0291bd6031aa1ac0250122031aa19c5b714f2277c3d9915f13a6279c824910d1cc24f2c5339079200637849e48b19165e30fc722910b0f8e4edc4f58a05209a4f0c5358ef11dfe377c9df8b1f166600943e28329184602ac5ef93a127be4fbc6f68dd518363d6c89d9161284a32dc10d8ede9c7f1b0471f54318902406c8da87aca85f3e2ca16cfd321a950ae01280c318fe05caa14d1ad0f9203647b254278f7a507401882311d6950961b0836323594eae753837f03224eaaa11d1d30092328416c8f36a8430acc15c8f8499434d3c01482b919414a76999883f2539507e69e92a0a83b1ef40188fe0a8373a9c1be87bf1d5e4f8aa0ccf091e7e0ae470691d323b2505e704933aa8033b44a008db8a3b3383478482b91e7e476288fc35d06b646b298bd197271a47aa715ce2b0df14f368928e5124e61b1c73a8777256e1cbc296919d20fe3bdc4fb92331c9e4f3279fc6c51e7d32163da821321aa3f4c80d8a5d141e2a847618b570f7e449449a87b3240241fc72992730f8a0e7c1cd91a9189e0ca461f8fd118462b643db8969190a4ba472793170f5a380c6ca8d931baa1cbc3148e3526224c746c185410aca42e488f93df1eb636ec78e817f0066149469b90b2a62f277c3d9915f276e27ac9e29125126a480483f8e5324e6274c4f38a051cce4f047279049221a39949e18a71208e29e4766905f20ae29ac778905b20aa4ef48828c3f0f8a0e6c722910b073e0ca46118aa11dfe283c6ef8e61277e4f2c9088a6720f2400c6f093c9163e2ccc5a78dc927de48cc81c8def2736) (ReplayFast.packedGroup 6 0x4b74a00877721721cbc9f752dd9c1a4fe48e887bd15b2277ca1f915f276e27ac9e28935240239244b48e5124e6274c4f38a051cce4f041098a5d14de3b349bf93c314d63bc482d9055277a283c8ab907f1c9e41248868e612796299c83c905d1bbe4efc9088b2924a637849e48b1f16662d3c823905f20ae44145ab90650f5a12542408fd1082239146278c3f22162f7c3e38745213e4fbc7ca90b925b9489e3d6848108221f1c24a8e9d14f2277ca1f915f276e27ac9e293f9126a480472487b71e7e25a4728927313a6279c5028e672782411c8d48e0d23a22ca43de8bdf15b24a74a1a86c701fa03cc91092270e02253427484f30cce41fc3df8b571c9e0b6416f91af2092422c8e6910d076a0acc7328e75278629c4766905f20ae50542bf856d0e8a297497d8daf9efa17e47a481a70f694bee3e38ad90f6e4bec3da92e10eba38546d78da31ff94bee4ef915f276e27ac9e28e491ca249cc4e989e7140a399c9e0907f1c9e41248868e65278629c48238a791d9a417c82b8a6b1de2416c82a93bd220a1eb461181a7141e3d242a08e6103ea086410d81f7279627d48f58aa114ce37bc92b91071dfe4c3c8028ded1bbe400c8938ef7277e3784836902d24224f246ee92fb169a2c7c59a93ee994310443e387b71e7e25a47e88e45189e30fc8858e0d27f2474459487bd253a50fc65087ad0902125474e944b0d8e489c38086670f7e0b6416f91cd056639d49c091d91e2250629c0c7ad0902125433387bf05be4e049fc82d921161b1c3db84110f8e180474e94431ab243bc27984e923522f7c56c915f2402308c49a89df1c1a03cc7058eaf06ce0d141a087771c2a3064507913b0afe1d143da8aa11bda29740d3925721f232e473e4e0ba25a1edc3e386010f5a120424a8e9d2886356487784f309d22b64611837b0e76382c3da875d238a152486f87451d75382e3e387ad0902125474e94430e76277c8af93b713d64f149fc893524023924728927313a6279c5028e67278241fc7279049221a39949e18a710cce2d5c82391a917be084c5078a5d1c16398453590d5279641843a28a6720be3c9c81c9063261e415c8ed902d1dde416c82e907320aa377c6f093bd277e4f248829211163e41945998b4f208a4ee497d8b19165e2d2c97593a1277641ac5f28ffb17c2391c9e38e6b20ea41b455093071d76169c86852fba5f61eb2a25ce0d27f250fc65087ad090210443e384951d3a1edc3008f3f23a21ef4a2590ab1f8e3abc1b38d391b721d549508ebd0f6a3d64a1080c5012a07440f181e703ba433c7df8177217a18e468f8cb51a1645027e3ce0d0f8e3cfc79b8e03215618049fc8ca10f5a120424a8e9d288647443de94351f8e1c043608ed10f7e37443aa804725423af43da8f590ee2476406694451b0603141bd81d103ba0a347df817b28513f1e896866706f61efca12944501a23f1a650c029279e078c063544b8f6e10443e3860121de13cc2748f3f12d23f447228c4f187e442c8d48e0d27f2474459487bd17be2b6494e943f22be4804611893513be1eb424084951d3a510c6ac944b0cce1bd465087bf1d5e0d9c1a283410eee385460c8a0f227615fc3a287b5154237b452e915724ae27d465a8e7ca8971f1c3008e9d288635644b491a916521ef45ef915f2402308c4ef87011da21d549508ebd0f6a2a843b7877122ae4ba41098a0f1c06297486a8d830a96168ca2590cf18323f246f6852113ea495a650c4110f6e1f1c30087ad0902125474e944321de13cc2748e0d27f247443de929d225a199c33286f506f61cec84f91c50f6a084c70590d4a13f10443e3837b0e7635643d693f9253a50fc7068ec90ada1d1489b915d1e4e40b467987b51d764b82679c36106c61efc3d691d10f7a50d497488011c06011c02294251fba086c86680c5018e0ed415c8033216618ac8518ee719e605ac6db81a703e550fea1f84150f8950fea1f83290f8950fe3d993f91c1a50fc3e3879f0f8a47443db87bd0b6e1804877909f1ad63c2442a86990de61bb49a787ad090247b4a00875b1d92482c75e509f8f664fe4a1f87c50f6e16dc3e3879f0c02424c70691d10f7a427c3638ca128823abc69c87771c2a1de47648d730ada1d143da8759226e3a8c8c393cf0f5a120474e944323da36e43c2866725be1efc8ec80c4a8831b1c70693f923a21ef43e3879f253a51043d68029279e508c0b887bf027e3b0c97c8667252247d2a20c6c71c1a4fe48e887bd0f8e1e7c3d98481092a3a74a218701225a199c1bd87bf06c60d848e987e7235e5104a1080cd01b250ac3e44ca1a13e1b1c9fc87b3287e1f143db87c70f3e16dc30090ef09e613a484989691c1a474459487bd17be2b647e88e45189e30fc88591a9184624d44ef80f3129a328475783671a721ddc70a8779183215fc6b9856d0e8a2a843ac8ded14ba3a8c9518d57230e283c9e78f1b0f5a49bc24082d91d3a510c99c8da72072495a650c0f3129a1b1c3d987c70c0216dc70693f90f8a474459487bd17be1e7c7e88e45189e30fc88591a9253a308c49a8ca1269e00a48da93cf0566031c0b88a5d027e283c6e187010d9e4a448f68d731d863ae486a87bf16ae2a842a593cca5231ecc69d8d4128624a443a28dd89b8705c46598c7f01e603f4896866706f6370c3df8cc922fe44cc8b28e750106)) (q (ReplayFast.packedGroup 6 0x394493989d313ce281473393c114de3954766905f20ae3fdc74e8c4f1fa2391488591a9286a455c9bf907f2786393c53590491de2443482d9055277a2c8459b93a70d8e1b0497487bf16ae01140239065141e39849e58a6720f241749298ddf1bc24efc9e48b1d16322ccc5978b4f274237b460d8c1906c60d84a1294451fba086c85580c5018e0ed4a198f4903f62a829d3d1a917be47143bb87011542199c77f8b571bbe41949df8b1d16662d3c507872f1b7f39849e59416994332843e25419a2de4b761a283411eb5328620887c71c1a4fe48e887bd0f6e32846b58f0910aa1a649a787ad09023cec74e8ed128021d6c8078ec9217a40bc30a8ebc994330fc20887c715b21edca1f8c231e7e25a46508a7926b61eb496e8481092a3a74a0c87b50eba17e46d187b50eba321c97092390a5a1d148d554199c1a1f1c3db8f3f27f247443de8c2315b230fc4b4935b0f5a120424a8e9d28323cdc85589df22be4edc4f593c5126a48047248e5124e6274c4f38a051cce4f048238fd11c8a313c88591a916522f7c94e915726fe508406e907f278603148e68e4f14e202548248ecd221a417c82b8dbf1efa17e45508ef920aa4ef488293a70d823b443df8b57141e42e47308b2127962cdc53690651de23bfc6ef93bf163a2ccc5a7902d285e459c30a8e2aa2cf42e489691670e5e18a43be90c10f124dba8b3caa113be505c52e838d21b6072485e8fc304e608f481a837b22ce4902816c57f0e8a2974a0b53a78f8e3a7430a92209b7f2b644ef915f276e27ac9e2893524023924728927313a6279c5028e6727824dfc9e18a71208e3b3482f905722ae41fc7279049221a508405f803301ba473470187c71d3a3f447228c4f187e442c8d491d116521ef45ef87b7184643bc2748dbf0e021b0476887bf16ae283c85c8e611fee4f2c5368ef120b641549de8b21166e41949d38cf314ba43545339079205a41749298ddf1bc24efc9e48b1d16322ccc5978b4f2742505c6f68aa10aa23bda816c7ad0f7a1cbc314909b1b0533cea10838d21b642f4136902f21ca5114139837aa82f299c9f753a79d924e9c13690a49b7f50848ab87c71d3a3f447228c4f187e442c8d4915f2402308c49a89df225a199c37a87bf16ae283c9d394010eee42e4757872f0a5a0dec4fb9445183643946f6902f0ea242f496d838d238a476c52e8aa11b7d4e9e3e38ec90e8a42f4852902f04e608f49d390e4a8333cfc9fc8e0d0d8e1c0433387bf05b20b7c8e991cd28420acc3da94190ada47129adc9df22be4edc4f593c527f224d49008e491ca249cc4e989e7140a399c9e090470f8e46a470691d116521ef45ef8fd1189e4d3c01491b505720acc0b8935b14ba3f6c83f8a6f19fa283c7278ecd25264134824905f13fe4f0c82b8e6114d64f2c7788a6720b641e482a905d24a64ef46ef8de1220a4efc9e49211163e4e6c599875d169e37249d08b2f163248cc64394170f7e489e3989348a5bb10443e387b70f5a120496e8e2b0c2a38349fc91d10f7a1eb424084110f8e125474e92dd0e023b4485c8dd10d821edc71584f309d23f447228c4f187e442c65092271e7e4a74a1f8cf30f6a1d746d18f95205a1df46d59376a05b1ed43ae856d0e8a48e2679cb570f7e1eb453c89df22be4edc4f593c5126a480472489691ca249cc4e989e7140a399c9e090470822391488591d116521f1c56c87b7286a308c8ab92e904264dfc83f8a0f14ba4f0c727854114de29ac8248ecd1de2443482f905b1cc2415c82a93cb1fee4ef45338b2120f22cdc82e925320ca377c6f093bf27922c7458c8b33165e2d3c9d08ded19fa306c60c942506ce0db439e808b043603141dd83b522a63754679902d1ded4b767e884111c8a313c61f910b1942489c3d68495090229e44ef943f22be4edc4f593c527f224d49008e490f8e1edc79f89691ca249cc4e989e7140a399c9e09047235238348e88b290f7a2f7c56c929d1846199c5ab92dd1efa17e43da8aa122ae084c9bf8ef320fe283c52e93c320ae393c5378a6b20923b34778910d1df23bfc73090551bbe4f2c9de93bf14ce4414908907920ca494c6f093c9163e2ccc5a786151f6a3b4485c93df27de37543a28f5b190a4aca96ece0d27f247443de866d0cca199c8968fd1082239146278c3f2216328491387ad09021f1c24a8e9d14f21edc79f90ef09d21bd496e87b50eba471470a8f951d5e427a96ece0d27f247443de866716ae1efc4ef943f22be4edc4f593c5126a480472489691ca249cc4e989e7140a399c9e090471fa210447228c4f187e442c3e391a916522f7c56c8c2322ae4ba4109937f20fe283c52e93c31c9e29bc53590491d9a3bc4886905f20b6398482b905527964ef4533910520f241749298ddf1bc24efc9e492dd06ce09a460c8b3f228e37b296ece0d27f247443de866d0cca199c89687ad090210443e384951d3a4b74550875d238a427c7ca52dd9c1a4fe48e887bd15b2277ca1f915f276e27ac9e28935240239244b48e5124e6274c4f38a051cce4f041098a5d14de3b349bf93c314d63bc482d9055277a283c8ab907f1c9e41248868e612796299c83c905d1bbe4efc9088b2924a637849e48b1f16662d3c823905f20ae44143338b5720ca19b4332912d0f5a120420887c7092a3a747e88e45189e30fc88591a917be) (ReplayFast.packedGroup 6 0x43fa650cca10bd61eda716ce2d19b2026a650cca1082a1f12650cca10f89504689693b099434fe465094112662383420883290f8e3cf466887b3269e4a743de8eb100620aec697817303c242f46858ec3199b021c04987bf1cea3d6c0a681530f7a00c408f81210f7e3f84a0c8341045e45fc8d68ccc99a31edc30085b721dd4a769fc8ca1282210443e3943912d23cf48d48fd117be2b643db811f02424cc449a8c3f253a15dc2db8a5d14f233446b58699274e3b0c7db4cd1a7f232843db8411253a16dc53c857714ba30fca0887c7287225a48d48fd117be2b6408f8121266224d476a8fb70c2233427dbcb570f7e277c8af93b713d64f149008e491ca249cc4e989e7140a399c9e08a6f208e3b3482f905706524d3c6278c23090234f469f87ad129e383c01493cf26fe3edc77d817102a64f0c7318fdb23d629ac9e58cfd141e3bc4533929320d2416c83c907320aa41746f093bd1bbe4eb2668d3f9194250449988ed516ae1efc56c89df22be4edc4f593c508221f1ca1c8969126a48047248e5124e6274c4f38a051cce4f0494e857714ba29bc82387b70b6e29e4766905f20ae159c7e88e45189e30fc8858329269e3cf48d48bdf023e04846118e2b225a334424a8d6f0f5a47143bd86fd00524f3c3da8aa10f1605c40a9915726fe3be460d8fdb23d641fc9e190551bda4a4c5078e4f14d63dea668d3311daa10443e38fb50d8e33443da92e10eba14b43be4cd188221f1ca0090b916ae1efc56c89df22be4edc4f593c512d224d49008e491ca249cc4e989e7140a399c9e08a6f208e29e4766905f20ae46a45ef8c2322ae4dfc83f93c31c9e29ac8248ef1221a416c82a93bd164238e46688eaf06ce0d141a0877d1832283c7ad875d1bda3c6c5508031014a2ca4923920f073e27dc4fa907582fe36ea668c7c71d3a1efc194934f023e04841bd8cd115421d749838f95205e0d441b08363284a41d43e490a71ebe07dc0fd825b1ea63d247ad823d211533461bd8b570f7e29e49a787c723522f7c56c811f0242308c4ef8eff1bbe4efc9088b1d20ca334483a8c1b21ca37b481792a702e605c40a9814d2852466c686917ea54f2d5c3df8031014a2ca45998b4f208a4a9c9dd924720e2054c95c52479e0e203c7945075823e04841b08363285133465ab87bf184603dc8538a0f19a239849e893cb1bde299c8029079224e400c8368de120ea4f2458c8f21166a2cc46f68b4f1696306c82292eb06c64ee49dd91eb20d62d145f29001248e3fea94ecf3d06524a743e3941128623de46b5869928013de69fc87b728224cc48778f7d0f8e180479e8329253a3dac3da942f1ea63de4a1894391c1a3b5471587bf225a4ffc3d6849525ba50ea7a9cf1b014a3b7a9ffc7bf065201249ff543b8f6e1f1c3008f7d06520dec93b87bf12d224d490087b522ae41fc7278aa1187e39247289273269e313c7e8811f0242500474e8dd1217250ec7a980a5014e05cc0a981e1285242f41a692a49ea71efc3da86011efa3dc47a48edf02a650a48cd917f06c208f47a99028a8772b643db87c70c0229e44ef915f276e27ac9e289d313ce281473393c1208e3bcc82b937f278629c47668ef920aa4ef45908e3906520dec5ab87bf20924434722910b269e46a45ef811f0242308c07b8213214e3d7c5078a5d1a4633447308a6b27a24f2c7788def14ce3bfc80290791bbe449c80193bf20da37849088b1d2792419458c8f21166a37b45a7943b18363a141b180a5230208f475a4f79a6621b1c07c80ed0ef63d647bc4f3d8f8e0ca49fc94110f6e4cc47068ec90aea43bc30087b31e7a1ef401882bb250a34ba79ed3f90f6e1f1c30087b31ae63b2419493311c1a3cf47848699217a4e9c24087ad1b5f00a49e781e101854e9e74e8ed124413cf63db87c70c021ecc99885751ed61ed476483291daa1efc79e834506823d6c78d80b7014a3f0c7b88dba9e7b4cc49fc87c71ae60ca476487b70c021ecc89a8ed50f7e4d6c56c8a790afe297472a85751ed62a84779905713be457c9db89eb278a1ed449a9201271e49cc4e989e7140a399c9e0937f278629c47668ef920aa4ef45358ef11dfe377c9df8b231c7248445ab906522ae41fca1c89691c9e4124886934f1fa239146278c3f22161d148d48bdf023e04846118f3d0f5a12047da93a71da240bc3c78751217a306c81c80a705760ae46f68daf165236dc8cb8fe69e7b2d5c3df8329269e395477990571dfe377c9df8b231c72308c01493cf1e7a05c40a98b291fb647ac67e8a0f27d94e9e76a87bf1ae61f1c8d48bdf1c563a747da912d1da21dbc1bd90b91f3a1cec58e915d06c6509481c91eb1ebe37bc5a682311cc6283c59493cb1666505a9adc6c71cea372c7da5135874244d29a7c02502ae05ca8a3d0551bbe37849de93bf279244148a34ca1994210543e2543989a250e2a1fd39b1bd93286a088ca106521f12650cca10aea4fe470687c5082247443e387bd287e35ac7848699269e500424087aca87f32843e287b70b6e29e420887c715b230fc2ba943f18463cfc4b4935b0f5a120424a8e9d274e1ed43ae85f91f2a1df46d18dab26ed4e9e70693f90f8a474459487bd184650fc20887b7194216dc53c8c3f15b21f1c79f896926b61eb42408575092a500485c857714ba277c8af93b713d64f1449a92011c92))) (q (q (ReplayFast.packedGroup 6 0x3b3482f9057140a41349069055277a44149e18a6b1de246a45ef89350e561cbc9518e851dd643f489b813d040249fc7d18e75242a2a8486d8ded27da099c59f4e85a24a25a472892731be627ac9e2904f278229bc72a8ecd20be415c502904d241a41549de9105278629ac778838d07164c2c90a8ce7012e37b4588891d164241fc59b8e4f20ca412487f512188221f129bbd3770f6a46543d9884d19421f1c3ae9445250b479492e872f250a35cc3a9919ea88b1ed43e3875d1ade13543599444a32b17bc3e28415232a32843d887c51c1a44843e387a11d0a474415d832f00624cc498e8efb1a5e343c0b98f691efa3e2c049813d02b207843da9007071a3fe2742cca10f8a44843e387a1232a1ec470687bd1d0a084c7678fef027604f41d7838d0f5a3fe48c290ef1df61344a194e858f8a0ca4650919522421f1c3d087b50bf21d747b4900b09a23a147648d73233e4404817849d217a448c7848e371b3a366c6cf8d3923ca36e437a8d809d0b1ef43e2854515b22a7c6508a5f13be457c9db89eb278a44843e38a0f209e4f0453787b52386280c82693c314d6418477c9055277a24d4900940924e6274c4f389ff1cc24f2c53390631dfe377c9df92111caa3c0482b8b29220a1e848ca8f6909a225a43d890170bf21d7480591a917be3f447228c4f1d861df43bd8c3f16ae1cbc2968d6f0dd63b448859065233e368c85c87551d0a2c7453c8df51666393c5a7904927dd448620887c4a32b1f1420a8e0d19421ec43e29195065e00c415d8d2f0f56024c8908213032e3b3c708813d1d920e347618f850f7e151498e81732832078c7ad81d51d66348410851219c1a1f148ca832f00620aec98e817322423b24995512199421ec43e291950062383419782bb1a5e47443d587b526ee1f1c2fc8d0f027a4c740b985450eba0244761877b199a35bc890537788221f128cac7c5082a32843d88e0d232a3b249bb91951ae632849d087c70f421ef43da875d0bf2448680587c7233e165c2de85c12242440c88084d1286d46566508a5f13be457c9db89eb278a1f149d087c7141e413c9e08a6f0f423f447228c4f0f7a480449a87b11caa383461f910b232a1ed4550915704263fbc9c78ecf1e0241fc8a683b9075e0e341c59273266604ec4e987ad13ce28149bf93c314d6418477c90590a8a308c8b08ded15b22f7c82a91a91d8646149de8b57263a185c9a7943712d250cc7278121023e32549f289f7252639f49e8852d0a564d347ad862922fe34e49458f1b210a35bc01980a50492493492393111d3a3cec2cb8595219d32565a08b3f232e47ac130825721163252a1bc4d508fa123ca1b4ff9832e084c7be860122e63fe495a83db1eb5465662793a10f8e1e847e88e45187e442c6508a5f13be457c9db89eb278a1f14507904f278229bc59487bd240224d472a87b128121d742fc91ab23864dac939877b232a280c5ab89d31ade13546118ad9209a279c4b493c313fe29ac73086b320c24f2c82f8a6720ae418c82d9055277a4414a22915720fe393c987905d1bbe4efc90890650426283c52f91c322be24d4900940924e6274c4f389ff1cc24f2c533896922ae41fc727930f15b21cbc3e3875d0f6238347f78ecf071604ec90a8ded0a5a3bf453c858d0b2e507c2ec4efda76e27ac9e28a0f209e4f045378a03209a4f0c535906113fe39849e58a6720c6416c82a93bd20ba377c9df921120fe393c8248e5520be415c88291a917be494c87f8de124664f247428b1f1df950ce70e930aa88b1f1c805919f220236e43aa91210b8216f29d0c4110f894dde1098fee9fcf394493952858e561db48d04e858f5a40f48ed842d0856467429c543ba25a0dea84cd0c3107242627bcd197265950661969418a86345cc6908f5aa57f116c2e38538a0a73abc398916f0f7d5066a0c81729f774edc4f593c51c92394493989d313ce281473393c114de39545508f011d9a4dfc9069059278629ac7788eff1bca4ef48828a0f13ee2b649cd534386e24d0c1a08fbaa8133924a045051a0a22d14946900122164f1c7398fcd20a631448d492be9b8f06446e352b9a12a3e2c9704efd9dfa3c82671c7bd276e27ac501904d278629ac7788eff1bbe4efc9088b29224a394493989d313ce27fc73093cb14ce41e48018de127922c7c5998b4f2506413c9e08a6f1caa3b3482f9057220a419449a925722124e7c99c8b410cae2cfa8c2c7bf0e62461266dcb3f2659503ea078f209ff33df42fc90291ff2336c049816b256a338c061519b8f7a2a7c9db89eb278a1ed48e18a031cce4f045378ecd1df241549de8e491ca249cc4e989e713fe39949e18a6b1de23bfc6ef93bf242239547799057165244148bd8de127922c7c7908b3320da2d3c8938dc9200a37bc8248e4f20fe253c4a684c709824e7a769c9f7207214b4769519f8f8e402c8cf520f8f6a1f1ca0f933aa57f391c95f8ff49ef74f6c82453ada0f227fc9f08a669b033604861540fa81e41b28f0d2ed23c236e2731c91b1faf247404b8fd69df74cc487752d3842a4b4a995d32b01853ede3b7878d244137fe3598dfe9ad74fcc7234ca18f6e1514650529da4ae37b279ec6c70ede42a470493ae99b337b459487bd126a277c900915f24ad510e3e38e9d2885328698e8ca0a1ff443473093cb14ce41e482e92531bbe) (ReplayFast.packedGroup 6 0x4dc09e91611bda405c3d6832f263a05cc15d87c722ae297c4ef8e0d230a50dc4b491ef13ce35bc76490fd22e242f40d0902f19d2345c73a8db71f0a40d41ed825921f60d0436f91b69adf048408f832f00624cc498e81731a1e04f480b87ad230a3fa456c89df224a1f1ca1b89691ca249cc6f989eb140a413453b93c5209e4f045378ecd241a41549de8e5520be415c9e18a6b026e4ccc2a291a917be1ecc7068ec316ae37dc8d5935d15421b1c6b791dd1fae41fc72793e513ee39f4295862921821934325864f249a38aa7f4cb41167e473c13082571fd137de14881730f8e1ecc75790530e561cbc8bf9133202245946908d131992461c8d690a702c61b1c0768df724ba08a43ae822721e53eae62791950f6630fc7e8884d26ee4484722910b0f8e455c8928ad9141e29dc49a8ca10f621f1452f8e5513be38343de8b290a8a308c1948fab2662047c98e85410a86405c3d69185286e25a48f78e5113ce49cc6f989eb278a2814827904d27824f0c5378a6b1d9a3bc482f920d20ae41549de910527be3b246b98f9b1dd643f4999813d212a06848b08ded1f7634e472593a3014a029c0b9942b217a33a468b8e310756444c04d8d3b23754e8e4ef91251ca249cc6f989eb140a41349e18a6b1de22a8477f8ddf277e48443d69185266224d448d943f16ae4d2422d86c10c46199c76a93b11e124e8c926543fa0fe393c4ef91251ca249cc6f989eb278a413c9e08a6f1caa3b3482f9057220a281482693c314d63bc419491a917be41946b09293231a36eca1f90491e3643fc05b8d151621392e50791251ca249cc6f989eb278a413c9e08a6f1caa3b3482f9057220a47bc4f38a05209a4f0c5358ef10f8e21348e182010eba47944ff93490d8e39845ab8e4b279614e453385d10a3241e482e8ddf277e4844832933921fe34fc48d891d239612a47685339a1723f949d38d3b21d934fe83f8e4f209239644e5903d0b2234fc9504fbb9ae646a45ef87310e561cbc3b9876d0a5a2d5c9108e9d0d9e34f42ec8efca7bf277c8ca87b326ee455c49a87bd22421f1c65087c514ee2ca43d885451f564cc480b87ad286e25a48f789e7263a047c1948c23189e30fc7e88e4522162b6452f8e0d27be4d746b78e851f363bac87e813d034245846f68fbb014a029c0b9942b217a33a468b8e310756444c04d8d3b09524c427ddc13d141e277c8928e5124e637cc4f593c5209e4f045378e551d9a417c82b8a05209a483482a93bd220a3b0c5ab93c314d63bc48d58aa11dfe377c9df921120ca1eb48c2931d23522f7c49a891b1f7641fc05b8e4f02e63584a1f929323193a1652f8a0f13be455c8928e5124e637cc4f593c5209e4f045378e551d9a417c82b8a05209a1ec49069055277a44147618b57278629ac77891ab15423bfc6ef93bf2422419480b87ad230a4c7419491a917be24d41dd838d07163a1409b91611bda3eec05281731fae41fca1f8e4f231a4a4c6b0543fa24a39449398df313d6281482693c314d63bc48d48bdf20fe4e6c7279293287d3bf65508eff1bbe4efc90893ed1dfa465c99c4fbb826e4ccc50791251ca249cc6f989eb278a413c9e08a6f1caa3b3482f9057140a41349069055277a44147618b57278629ac77891ab15423bfc6ef93bf242241943be87590f5a46a45ef89351236030c83f8efd006605ac727862913923eec824852b21fe493485c93109d0b297c4ef9157224a39449398df313d64f1482793c114de3954766905f20ae281482687b1241a41549de910520ca4f0c5358ef1065246a45ef8e29210e05dc0cf80a522c2246c6f6907f1c9e3584949918d287f36ec8248d19162243fa6b0caa1220a277c9cd93e5239e463277ed2a31cfa4e6a9efcec316ae297c50789df22ae449499887ad286e25a472892731be627ac9e2904f278229bc72a8ecd20be415c502904d0f62483482a93bd220a4f0c5358ef1230a4c74706872b0e5e14b495189f713fe39849e58a6720f241746ef93bf242241949ef8eeb21fa04f40d092151bda3bf448d891d239602940538097095205cc85e8e75274e3b4468b8d611b9e4974910903523be3e147ac86df04b243ea9efca0f224a39449398df313d64f1482793c114de3954766905f20ae2814826920d20aa4ef488293c314d63bc44fb89ff1cc24f2c533907920ba377c9df921120ca1eb48c291a917be0e341c592151bda3bf448d891d23964adc04b84a91b6e3b448cb8f9327da1d745504fab8652308c3e3915715b2283c42689350f62277c706931d0c2e405c3d69185286e474c4b4942101aa47bc05f89e70066508c7648d731dd644dc999927f1f563e8c73a90db19e618ac9268e9ca847297c4ef9157224a25a472892731be627ac9e2904f278229bc72a8ecd20be415c502904d0f62483482a93bd220a4f0c5358ef1202e1eb48c291d3284202fc01980c501ba0ca43e391a917be313c61f8fd11c8a442c49a8ec321222d5ca1191ab1a722a8499c8eff20fe377c72793bf24224f7c7cd8eeb21fa04f40b581ff22c227244fa943ea7bf1f1c8d58aa1224a25a472892730f5a46148d48bdf189e3f44722910b13be0e341c5930b1ba2339c9888b1127be463474286290a064932a11c7b10f7e474ca1080c501aa508c3d68b5714be455c89289691ca249cc6f989eb278a413c9e08a6f1caa)) (q (ReplayFast.packedGroup 6 0x49cc4e989e7140a41349e18a6b1de23bfc6ef93bf16462cdc823905f20ae38e48ab907f0a8a393c9cd904913ea40e488685211cc24f2c5339079200637849e48b1f16662d3c6e493ef16262c4431f86411e3136763db8cdb0f663b24861884515b23f448ca85330a5a14dc6ce87c5187e0ca420884151c8a313c5ef910b0eda1dcc95a87bd24ea405c3d68f6319c648bc7c392210e8e189c36e8e1f200e3ecc87584451a6a3c62671c7b32402457c53c91a9126a3b244ef85451846150c2a08845141e18542768de712d2297c70f90df233635549c852758f6e3b243d992b50f7a1dcc3b68d9d21861ec43a39275245d4ad63e28329057600c495a8f1d0fea4caa917c5450f8a1cc43df8329226a4c7466d91951f0e488436e8e9d1b9639d481593cf00de00a49ff932b225a4a1678486f6a05714dc29987ad1b574b8c7b1527594ba1ec43db8cdb0f8a10543958c4f082230fc29685330f6648048af8935218621148ca93310c2a13b430b89691f9e49d48ab907f1c9e412495a8dab0f794ad63e28329057600c485e80c103c23c726d5cad9141e1edc66d89df0f66457c9db89eb278a413c9e0852d13ee280c82693c314e2411c53c8ecd20be415c5358ef120b641549de893524023924728927313a6279c4ff8e612796299c83c905d1bbe4efc5918e390e622d5c90890651fa239148858bdf0a6e14cc86191a90a8a308c98e9195165233dc8ce8dab0aa23d8c9cd8cfd287949d67fe922ba47e47ea6d5cd4d1aaa3a746de8dab2455430e3e384110f89463e8c787ac9b5325a48cd4fa784263e9a95ed1cb1b724f1e48d84a9123933b65079283209e4f045378ecd1df241549de8e0308ae33b2a0cc0312831336e2098cdb0f8d401e3d88f7d0bf23e2c67d9006a00300a499593cea5d7377497f8b3516962d14975900127764f1c95e4ce59c061b1c26b92e8a00f1ecc80383a11e92339485e4cfb8c0233ec3d94d998eba1edc276896909e64a8c30091a90bde2b6450791a11b321d4c6d48da31dee3cc437686eb0dde37b439c8da124ba430c8cd8d7124e945ce2fc87b504263e2c7be87b3075e0e341c591731e924ad47ad83db205546be02391aea587115c7d94cf796521ef45078d9924663bdc87f8dec99df48f47b14cfb873e05648b94dbf941e44346df513f8f6a08547be8db7227e40a28d9c6bd236547269e489ff23914eb69d6900299db4a0c82793c114de3954766905f20ae4edc8ab912512d2394493989d313da280c82693c314d63bc477f8ddf277e2c8c71c89e713fe39849e58a6720f2400c6f093c9163e2ce4790906d224e40146f790491c9e41fc48d891d256e025c7c28db721420b646764ec19c3a50cc92787bf0d8e3b02650cf5907ba1df266accd5194135ae6b58be0a6e33c2415d93710e01503e7278de120924f246f78b1f281d336e3d087b69c83047c7204ced96aa33b466d4e1f8426387a6fcd0451cde47fc5a452a99da21d8c3bd4e6ba77241bc7218b3116964bac73593bb278e4aa26f8cdf11bf2431a675cceb218e33ec67790aa99d733ac67b90aaa4b349643d94ca1856647328cad1950f6d49d63e3860b123624748e584a924e946563e28415232a32843d887c525864a143e384f1245e084c3da84ad1ed14d0e2f787b1217e4d0c84a819906f648e46ea8e12a45f465427885ef0f8a4b0c91784ad21dd48be8ca85ef250a1f1c3e28e0d194213c42a28e190f660ca496187b11efa3e2c2fc8e2921fa04ec09e922f1d920e343d681691eb63b0c23c84890f7e3a74a00834127ee37441bd8d2120514a1620887c4a247465c6db51958f8a10548ca51198f6a345c81a8e31030a4464879822b198e089a8cac7c5258617bc8ca51018f7e2d5c8f5932ca6ef272c6ec89c8a5871e849615195a32a1ecc3e28e0d26ee44048e88efb0c024b0a880d377232a32843d887c514be277c70691010426448c5078bdf250a3b247cd8eeb24a243f409e90950f7a1eb48c28ec90f661f1c3008efb22ae383456c90ef0a8a15042a1832909a213a4611896923a64584a1080dd040207fc06280bf154227d40b589c919c634e48ef920b1fb1338e53b9283209e4f045378ecd1df241549de87c723523f447228c4f0e621cbc5ab8ce31bda30fc885528599421ec43e293770f7a440489187c704263b0c3df8a0f232a1ecc3008efb22ae44945948a7713be383456c90ef0a8a1344611896923a63944a109273017e4f6c775816b1392274c4f39422a7b71ec41098ec30f7e474ca1080c522ae44944b48e5124e61514611893513be0e34a11930b13ce025c72b891d27b5448e20887c4a2034ddc8ca87b30f8a32843da85f72636134420887c70eba51148058ec91ae6467c8808755093a36e48918d390e5e38daa22c7b50f8e1d748d58f690ef61cac39786eb1b4646829bbcca10f624ddc10987b5232a1ecc42687c508221f1ca22875d25094dde50791950f66213449a8ca10f621f14706937722421f1c7d591d105760cbc0188d2f023e4c74687942b02e650dc6738ec91ae643f485e81a1205e33a468b8e310756444c04d8d3b09523a52673c13d026e1514018931d02e6047c0908ec30f7e37dca0e90e91c2e4d741178ce71a321b1c7c2903521420d04022916f19a633243e45437989e1ecc61f8fd11c8a442c42693310a8a308c3d880311a1e) (ReplayFast.packedGroup 6 0x156474b90090d7a1d0c9c28d989d2f1d4c3aa919d1da2479289bc7b100e21f148e887bd230a44dc109927f1f4643f48e98dcf05720b7c85e80c519e640bc74b8e9ca1bf180442292e10a52437a66cc7b719b6430c6ce84e9255e4e4462787b114be13b44b4860123523b242a28c230a8615044228ad9141e3f448ca8e1f24f21ed454f91c30f8a30fc95a8329082244d480b87bd1c8a2f7c88590df212a16942ad8f89254204dc09e8dcf22c24f9c66c50df8f6a1d74300884525c2437c295852d0eaa3d8c8f2923d1da14e4620a87c4a55f1edc66d86172662430c6ce8601108a3f448ca8de7255e29dc3e28c3f0652104420a93691c8a313c7e7910b0e8e1d142a5854d1d3a510c9c88d39257a36e46e887551d7a1d649518dbd1ab6369401882bb018212a475690cea72346743b68da2a55f379c30b86011d92211466d91950e8e1d143e292b5065210443de93691f9e152c2a685a30b4a3a7475e875b0eb236e479d92af1b79367686191a9126a3b243db8cdb13be151461185430a82211498e8ad9141e3f443d98a7922be48046ce87c5187e4ad41948411082a1ef45948e45189e2f7c885939100e2405c3d6918526863dac52f8e1f200e1ed487791e50b7a1af436285bf12d2446c8cd8e3719fa37b46ea8c1b18320d649a54f6b97be313c50789df276e27ac9e2904f2782411c72491a91d922b643db8fd10e8a15e46d890ef1ed625a47c58cfb1f6e1ed45508e512692455c10993251de649cc5ab907f0392415c4e98e4f027a40d44f390491cfa33f48e78a0513fe37bc8268e61200a4f0c9e58a6914e229b483190791d9a416c77f9003228d4d0e3db8cdb0a8a1f1420a8ec90f664ad43de9391202e1eb48c28071187e313c7e884111c8a442c5ef83292402457c53c90c3235224d44ef8c230a86150498e8ad9141e18542768de712d2297c70f919b0f6a33f46f6875d183630641b683590e7640d49a15391987e1edc66d85450f8a10546278fd1082239148858bdf1d921ecc95a8b290f7a0ca489a8d9d141e277c8af93b713d64f1482793c1208e480453c89352186308c2a18541108a4c7456c91950f6229743a3874526d229bc766905f20ae356c9c89157271e41fc93989d313ce281482693c314d63bc482d9055277a441469486110ad234cc5508eff1bbe4efc9088f6d0a724e4c93a89690d8a4b5c91084e11eb21b7c74e80df1a92372c7b1806f287a400478482b91daa36dc3df825905b243ea93acbdf2352277c507939b24ea40e436e92210ede368a9c9ce45221615146118845263a33f46f6943d1aa63bda7b6c7bd15b2283c3db8cdb13be457c9db89eb278a413c9e08a6f1d9a281482693c314d63bc482d9055277a2a8477f8ddf277e4844823905f20ae2ca48828bdf2402430c8d489350a86150429589f713fe39849e58a6720f2400c6f093c9163e2ccc5a78dc91eda4e6c4b486c508aa488436e939e9edb2b6450787b719b6277c8af93b713d64f1482793c114de411c766905f20ae281482693c314d63bc482d9055277a441477f8ddf277e484429589f713fe39849e58a6720f2400c6f093c9163e2ccc5a78dc91fa239148858bdf2402430c8d489350a8a308c98e8cfd1bda50f460c8ef7242a1eb41b3836d23b646147f990491b7e42e49d38dcb084239d4868908102b634340bb4d33941e277c3d9915f276e27ac9e2904f278229bc8238a791d9a417c82b8b29140a41349e18a6b1de2416c82a93bd220a151420a8c4f19b63f442088e4522162f7c3de91a91846150c2a08845238647943ae89ff0d8e1b143608e6112d22d5c9e58e4f14ce412483c905d24a6377c6f093bf2792484458f9065166633dc5a78ebb0a72176470188051a663d940fb81fb1eda4e7c87f84bf21724e9a7b6ce030f7e151420a8c4f19b63f442088e4522160ca43d98c23263a33f46f6943d1836306490a87ad06ce0db41b18f6d21024ac4686823d1a1e4e4c0178dfb230235247a4902f254134a656c8a0f0f6e336c4ef87b322be4edc4f593c5209e4f0452e8a6f208e29e4766905f20ae3b2495a8b29126a480442285410a86151461190c31b3a1f1420a8bdf187e313c7e884111c8a442c3d88329226a1d1c3a293691ab64e449c7927313a6279c502904d278629ac778905b20aa4ef4882915720fe1ef48d4931d232a43bc7b58fcf1f6e2a843bc92d726923bfc36389690f7e2d5c6ef8e4f277e4124908906519ee40e49cd8cfd1bda50f460c8ef7242a1eb41b3836d1aa6355484092b11a1a4e4c6fd53918e8a46a456c87b7141e1ed42fc936123ca15a436292e112d2144c8cd93909ab72b6450787b719b6277c9db89eb278a413c9e08a5d14de411c766905f20ae1ec45ef8845218634e459487bd126a39248d485451846150c2a09195266213b430b89691f9e394493989d313ce281482693c314d63bc482d9055277a44146ad915720fe393c824910d1cc24f2c533907920ba494c6ef8de1277e4f2458f921116662d3c6e48cf7207234a4550939b282e37b485c8ef70aae36e2694d1a90b9a173c2a891e50a724d2477b8ce50f7e2d5c6f68f791e69356e50787b5233615449c850df8f5a1ed42fc8543108a437c75e852b0a321b7436d8f631ab64b8c69492651d3949d650789df276e27ac9e2904f278229bc7668aa11df241549de87b5271e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b244228de70c2249e48ca9095032e1ed4970875d0a5614b428987790d7a405c7b19397247a3a2a9b0ccdb218636743db92dd09e23da46f38ec91c3e1ed26f3ccdb2186367476487b725ba1f1442285bb1bce4c5487793610f6a1d1c7be8f8b1b6233ec78187bd0f6a084c3e283290f66151498e934f00e244e47af82bb00624c9481a8153217a07840648121023e43d43e48cd31a3a349a87ac7b501b2060487a4f038a8a1f1410983290f664c7466d91950d3e4df403890190f7e4c940e484b5027a40d49a791351ebe02541a0935b02a605ac7a483b50192048408f9429051a45fc1bd5165a2ca43c296eccdb218636743d887c51d921edc4228e190f660ca496e87bd1e0616ec27893610f6a43bc7be84150e8e4c748ca936922720aec0188fcf1efe3c747a38d091eb6347468f932f100243c27a3c7bd00621ed47be84f10a8a211498e8cdb232a3d1c3df87310d823a7c9a484b31eb21e3493186fb1a9a44b48a8837b1e5e3b6411b8d249e8f1ef43da916f283a509c1178d211a4b34947c290f09d3f1cc474f878d26914b7666d90c31b3a1edc3d887c509e24df43df88451c321ecc2dd93610f6a43bc7be8329232a4da47e78f7f1ebe4b746ce87b719b6211486187c51c321ecc76483290b7613c48778f471efa4d843da919526d23dfc7af81e102a64df43df869f0e8e44d49ad931d269e39e47ce87f500de01cc79a91af0f5a40a47c2844919f233d425a8f8d219a351c748828d28513d7e78e80ad1dbd3e763db90c31d92367466d87c5065221142dd854509e243bc70c87b31e8e40bc9be87bf0d3e1d1c89a935b1f6e10443a2931d232a39e403780b301f61eb48438449096a351c74e93f71f3a0dec7af8d0d22b939e666d90c31b3a1f143db8ec9065221142dd854509e243bc70c87b31e8e0ed4817937d0f7e1a7c3a3913526b64da4303931d232a39e46a384b5006611242238f1d0f5a07849ff80c905264fdc146811f0db63dbc6e08f189cf3336c8618d9d0f6e15143e284f126fa1efc42285bb21de3edc34f8e190f66104419487450e8e4c748ca8fb51d3a1dcc9fb8f9d1cf20dec9ff8f27089235546a98dfb256242027a3d0bd015e3d1a8a4d14923c1367676490c30f6e336c2a28845263a367430092af19a243bc3d880710f8a0ca42088415272242542c58f891cf604dc09e82130f6a156c79892a11c261af46b491e50dee3abca1d53918f6e336c2a28d9d108a430c30092af21de1f1420a8411065233443d880711d924c748ca9391226e084c7cd90fd03423a5c3de803123a20aec78e811f217a030ca158d1719d238c41d483ab2222444c04d858f094a12a40b18ed1198e332466290531a7247943bc91df1eb203748794e97a32a336c3db90c31d92367442292af19a21ec42a287c50822105489b8071042643f40d08eeb2722405c3d68329263a461474b8b290062474415d91711e3a047c85e80c31a2e33a481a8e311f0a39d46db834104b20f6c1d5916f21f644541a686df05e13a5e3db8cdb0a8a367442290c30c024abc87787c5082a33443d890170f5a46146118c3f189e3f442088e45221646547649137042601c47cd8eeb027a45846f690fd03424ccc8ab939114ee0ca452f91a913be2b6474b8aa123ee4e2c36e8ebd0ede48829c5c7b719b615146ce88452186180495790ef0f8a10548ca8329082233443d890171d9244dc10980711f363bac09e8ad913be46a452f939114ee455c99990fd0342308c61f8c4f1fa2391488591611bda1eb48c28e97154247dc9c58d3917be24d42a18541141e4b5c3b78f8724421b546e78db9257a4b8c9c78f63207a49cc29584531fe64eca6e7c7ad126a277c4228dcf0c4e1d0c9bb8e7d19da3d8c29c8fb31a6e111478c52d7908a34e489287ad0c0246a42a18541141e1de496b8ebd0d7a25a436d86d51b724af472892e320fe49cc7b18e4f0a56114c9d9c9f727654e2e3b687731f5a3af47c38e130d9e1b749c551f79caa3bcc82b87ad17be1f1449a8ec9141e40bc2c987550b2242f448e89cb1e120acc15c938f276e3b546db927313d62d5c6e9919713a64f144f3904f140a4f048268a6f27863b345358ef91de2415477f93bd1bbe44149f693bf0e864cb46dc93c91bc2400c83c8a67279639844ff910d13ee41242958ff323ee3d8a74bc545184630fc6278fd11c8a442c8b08ded03421f1480b87ad06523b244ef875d04023a5c798926b1c261b3c36e86db0daa4e2c8f292d70d8e3b4485092e324494e2e2a2931d1d5e1dcc815837b1e764e2a74bca0f23864a0c82793c114de3954766905f20ae1d743d6918517be1f148d48935205e1d4c2c98591217a24744e58f0905660ae49c7907f276e3b546db927313d62d5c8cb89d31406279c82689ff278648347308a6b20aa4f2c77893bd14ce441483c905d1bbe4efc99693c91bc2494c8248e4f1fe625a48ed919d25ad44de3e29017065218042a28845263a1ed486f92e10eba1ef4296803122720aec9a48f1d026e04f485e87bf1a2e3ec414890351c2633661a0837aa7231ec43e29017082a104466d91951c3e4ad486f87bca55f430c3db8d9d0c0224d47648cdb13be15146118845263a3f448ca933109da185c95787b114be01c49c88c4f19b229dc3e28c3f0652104480b91d11c8a2f7c3d687bd221644dc3da90df0ab6) (ReplayFast.packedGroup 6 0x3bc482d9055277a00bc83f8e4f209237bc8028a6920f241746ef93bf24224cb495393c9163a3784919900320e62a8483492d523b64672917c197042601c470e8ec1018a47347c286c503aa0f6c8e28f409f87336c3db87c5065221149b491951b3a151420a92dd202e1eb48d98a0f13be457c9db89eb278a413c9e08935240250249c7927313a6279c502904d278629c48ab907f1d862d5c3df90c323522f7c6278411208e308c56c8fd1187e3f0c91792b52526473c67e8969165227fc7278e6120924f2c6f78a6d200a4184534905f20c6415c82d9055277a4414968933119a229e483c905d1bbe4efc99693c91bc2400c8398aa120d217e496a875d23b640f471e919d084647ea968c2130f5a336c84892d0a3671a748d952d180e2336c76082df25a148be66d84ed0d8a48bc70b52d1a26a01c466d91951d823e0c66b90a5217a4ac49688fb29f871edc1098071032e072409e8329108a40d47ad839f1f863c7415c80ab016e50cc79484ed19a150266ce87b719b615143e28415108a3b0c5ab87bf218646a45ef8c4f25ba405c20883292402457c49a89df263a2b647e891950f6a2a7c2fc92d528121d74299852d24e64974970923f13a61af476892a113ce379c3aa875114be30fc53c8d550f7a4ad41c591c8a5ef0dec97b8d2321454bde1bd9333206a3d6c8088d111e523ea404592f69b933e9c8d587b49aab21143da85f925aa1d7429b872f233a48e46aa8f62a0cb41946e491ff16993de63df8b571ef14b763db8cdb1b3a211498e87b125ba1f1419493691d861efc6a387bd202a4ad489c82bb0062342ca0e8f1d045e05347179117028d351e3d887b719b621146ce919521864b743e28c3f0a8a3b0c5ab87bf23522f7c208930119a229e452e920122be24d44ef8c23263a2b646a386bd0d3a471437b90890c4e19243d68b291d1650f26a3ccdb1fa21edc2a291952186367496e87c50822391462787b1108a0ca49b490ad187e442c7618b570f7e18448d490af17be2b6450789df22be4edc4f593c5209e4f0452e8a6f208e4c046688a791d9a417c82b9201126a308c98e8de70f6a2a848ab938f1df249cc82a89d3277a279c502904d278629ac7788eff1bbe4efc59192111c7241946a38171227200a45948e8b227637549b0869925b650026a3c7b719b6277c8af89352402430c6ce87b1232a4b742a287c5082221141949369215e42b43088de70f6a4e3c93989d313ce2a8461f8ec316ae1efc8d48bdf189e4c046688a7914ba308c98e8ad91fa2351c1d78d0b23922ca46ca8e8b0d3250f47ad94011e3a491c6a680a1014a3d8c67285370eed472650789df22be4edc4f593c5209e4f0453790471d9a417c82b8ef920aa4ef4502904d278629ac7788eff1bbe4efc5918e39184600c4a0c9133254a2cfc9498cfd23924cb26caccdb0f6e430c6ce87b1232a4b742a287c5082221141949369215e42b43088de70f6a455c7e88e45189e30fc8858ec316ae1efc8d48bdf2602334453c8a5d2402457c49a89df18462b645948e8b1b29351e66d87b7218636743d8919525ba15143e28411108a0ca49b490af215a18446f387b522ae2a847e88e45189e30fc8858ec316ae1efc8d48bdf2602334453c8a5d2402457c49a89df1846150c2a0931d15b2283c95a8b291d1650f43d68d950d421a6485e9401205e351c6a68d4b0aae3d8c876852b0a6e114c22b8fe513ee1ddc4b493790dce37b48728c191dee3fc431484451bf536562a2931d287a1eb45948a0f13be457c9db89eb278a413c9e08a6f208e29e4766905f20ae2a8477c9055277a24d490087b5271e49cc4e989e7140a41349e18a6b1de23bfc6ef93bf164638e44228ec316ae4844832832926d24cd48d48bdf18464d846ca8dd50e5e18a47ad877d1c2e430478e8969006637ec7d98d4d0a56114ca008e9d1c6a27dc85c86f90aca396c322911d1bda306c8b087851972433c6968e32a6c32ca450793b713d64f1482793c114de411c766905f20ae3be482a93bd140a41349e18a6b1de23bfc6ef93bf164638e47618b572422419483f8c2326c24b6e6a68557207a4b6c7f9904919ed3a2e50793b713d64f1482793c114de411c766905f20ae2a8477c9055277a1ed49c7927313a6279c502904d278629ac7788eff1bbe4efc5918e392422313c7e8929319fa473c9cd910912d21cbc70b5361941e4edc4f593c5209e4f0453790471d9a417c82b8ef920aa4ef4502904d278629ac7788eff1bbe4efc5918e391d862d5c908906523522f7ca008e9d21724b2c58e89691666393c5a790491b7d379e96a875d0aa6154474e8da323394b7620a87c4a6031ec442291950c2e42b498093689b3b430c3db8cdb108a367427893150f66430c3db88451b3a4b746f393610c221f141948411082a3a2c3de87c51d9249e498e8cdb232a387c8da84b105761ed485e875d1ae240bc91e92a09d171edc6ce936121863b246f392dd0c223a2c7c48137027a04ec9be8e1f0f694bf636d86650df14df666d87c509e24df43df931d20321054764884524f246546b8875d0f8a1044422927909e2336c8ca8e1f247a4bf26b8c6bd1ae2479429b8fb2a5fb1d743e283290a8a4c749838e9d205e3e549fb90bd1c2602f41bd8f1d02b24bf291ed23f247a14ac85a4e8b99b6430c6ce87b726c21f1496e84150822)) (q (ReplayFast.packedGroup 6 0x10546278fd1082239143008a77126a277c6118845263a2b648ca91b3288a455c10994231df630fc8858f9b280a4ccc29991391d1a385c59489691d0a47bc4f34f9b826e067c7145405a80a2b6496e8a7719e6297c66d90c31b3a1ecc3db87c52602283c4ef88450c02508c77d8935232a15142088415202e51148ab87ad236646c44b491ef13ce449472892731be627ac502904d278a413c9e08a6f1d9a483482a93bd1caa417c82b93c314d64c7419480711f360eeca15838b071a3f447228c4f187e442c08f812104263b0c5ab87bf23522f7c61191611bda4a9c59480311a5e37dc78e8fd723563fa483f8aa11c9e4f9473e8d910c523b4c3278fb2a54f1edc66d854518463f448618d9d25ba1f142088e45082a313c3d988450c02508c77d8c3f22164c048ca90170f5a46cc8d88f9b071645846f694051ec62b6453b8cf314be283c4ef8935288a455c4b491ef13ce449472892731be627ac502904d278a413c9e08a6f1d9a483482a93bd1caa417c82b93c314d63bc410980711d862d5c3df91a917be4414742852d0e561cbc9538d651a9a352477e875d0bb14a9e7618b570f7e46a45078e9d2802358c3aa926b1df9501656c92dd14ee33cc52f8cdb218636743d987b70f8a4c0450789df108a1804a118efb126a46542a28411082a405ca2291570f5a46cc8d8896923de279c8928e5124e637cc4f58a05209a4f1482793c114de3b349069055277a395482f9057278629ac7cd838b1fa239146278c3f2216047c090821300e23b0c5ab87bf23522f7c611931d0a6e3a14a028b29257a3ac4018907f026e3c7472791611fd24a9c6f651b18f5a115c8d88f629f371edc66d854518463f448618d9d25ba1f142088e45082a313c3d988450c02508c77d8c3f22164c046799195202e511410980711dd604f47cd91611bda43f408f812122ae44943d691b314be395476187bf17be0ca453b893513be150c2a0931d15b2283c4b48e5123de49cc4f38df313d64f14502904f209a4f045378ecd20be483482b9055277a371c7b193c716520aec0188d2f22e250ac85e8f1d19d23e146fb91ab0a72328488c53c7941e277c8928e5124e637cc4f593c5209e4f045378e551d9a417c82b8efb23de279c502904d278629ac77893310f5a44149e391cb0836108c6a48d451c7a43b472c8fe516422cdc83290fea78f3b0c5ab87bf141e3a74a0093c721721d54590926b166e50fa6e3ca0f13be455c89289691ca249cc6f989eb140a41349e18a6b027a084c0388ec316ae1efc8d48935263a380c295853713ee46ac3bb940515421b1c95e8f6520fe50840fe81ff1c9e50ac9f291cf1fd247ac81a83571b8d508e66d90c31b3a4b743d987b70f8a4c048ca8411082a405ca22821319e601c453b884515b2283c8e88b2928464ccc2998e8d1c2e4f6aa11c7b719b6430c6ce92dd0f661f14980807123a22ca420a91950822405ca228213108a3b0c3df87ad212246cc6798a7715b2283c7b191b127b6465466d87b72186367496e87b30a8a1f1420884152602405ca228071042633cc77591d11652211476187bf22ae449453b89df18462b64507896923a63944a109273017e05ac4e489d313ce508aa22c7ad2366180442287b5288a437c2c5855b260d33ce66d87b72186367496e87c50f664c0480b87ad00e2151420a88451d861efc20883290c024c748ca936919a216dc2c49093266251142a691d104261ef48e991b301aa3a74a008dd11f0a3e8c73a8cf2a6031edc4228cdb0f624c0466852dd9b3a1edc66d8545108a4c7496e80710f8a0ca420a934f1d8650243de9139057600c48e88d2f027a333478e54098f6e336c4ef915f126a4804a04938f24e6274c4f392dd032e084c8ab8d9d0a8a1f1420a88451d861efc80b87ad17be313c7e884111c8a4c74194934f00e2430c6118ad9232a46cc7e18a5f1c3e3e9c8a683af071a0e2c9999161187e3fe48858ded245e4cc4090811f1df632546eb896920d31b1422b90689baf283c4ef915f276e27ac9e2904f2782281482693c314e2411c535906120be415c99990170f5a46cc49a920120fe21147618b572352393c824910d1cc24f2c533906320b641549de92a71ec6375c949930f27ca41745508ddf277e2c8c71c932d2792378483992531dde29e471e859708464c1a6ebca0f13be457c9db89eb278a413c9e08a05209a4f0c5388a6b20c241248868e612796299c831905b20aa4ef4823905f20ae4ccc80b87ad236621147618b57206a3d6c6eb8f1d0066029479485971d063ecc31490391b7a4f948c792a115414a9e507852b0a6e27dc8d58aa127c948be8ca8415202e1eb48d98213108a336c76187bf00e242447608f63236313b43629221236213827e1d1951b3a1edc66d85450f8a105496e90170f5a46cc50789df22be4edc4f593c5209e4f0449a920128124e3c93989d313ce281482693c314e2455c4228ec30f7e430c8d48bdf189e4c74194934f0822411c6118ad91fa24da47e183af07760e341c581bb187e44ec89c8d0f02ee4a4c8e78cfd165227fc73093cb14da418482f9057245e4cc408f8cd114f23bc482d9055277a441495389690d8a115c834d22109c246c47b152a796ae441c507915f276e27ac9e2904f278224d4900938f24e6274c4f38a05209a4f0c53889ff1cc24f2c536906114f2) (ReplayFast.packedGroup 6 0x1edc49a8f9b22ae2a848618a5f0bde405c8fe8ec925164a747618eaf12d21efc8dc8d750f7947f61949217a502485a94ec9df0a82150c2f78bdf22c20ca46118c4f1ce23b24827928b1f263b0c6d687c71c8a3abc39791890eb61efc95191a923724914973912d141e1ef4594869d0df630fc95e86dd253a442a98ac7b104263a3498e8f9b0652430c98a86c70d8a1b0464192e91f0642ac3df8047018a02fc0668ea718f24142746c7b1027a0e2c7465315a3a21ef498e87b70f62084c7cd832921864c542768d751d1a04f49409217a1763cb490b4d758f6e13b42f78329209e4a2c7c987c71d5e46243ad8f23225e35d48fe8f871e76405c938902aa62b47443de931d0f6e1ec41098f9b0652430c98a91f31d1a1eb409e91851d4e46bc8e980d9019a508482893a5804a02fa98ac5ef21861ec481890499d920e34761930b0f7d490e3d887b504263e6c19490c30f6e13c42a3924320921b043df85ef262a1f1c82793a52739490e3db85470f620ca492193b90bde413a9dcc7b709e21f1c2f79314a0931edc27885470f6a41243e385ef262941263d882131f36430c2f784f10f620ca48278eeb027a3b947968376a09f3b241c58ee52835419e1948ea70066112480890670f79399e6868f54a42f491490b8376a0973b543de4f2da25a1bda898d1311e593ffe7098ee528854b7677b8e511bd941468bf87c906ae4142925c7bf0d82492a95dcdb7240a3de2833c3411e254c6698c90669ad735ac95d4e739bde37b4802910b224e39cc83692dc9cd339a47ff4e5f9cd2397a833d067209541ee833907aa78b4f147335283a506413a72bd3c5209d37ce6f989eaa76f4edc4f54e4f9c9e395a7f9cff3209139be73793b89cdb39b49dd4de59bca4ef26f1cde3277d399e73393c0a09f413c9e04e659cca4f0a826d04d2785394e7299272a4fb1ebc70490aaa6bf3aac9af5429a8521eba8f8c5ef23e13e3e7c7927c9d6718047594fb78f063eda7f5c82f1fd54da629793689e7f1e8479f4c8f991e324a7c1c2b31f053e6e7cd87b09f4f3e9c3d84e419c821eba9ebd3d70f893ae62ed8eb89b27364c6cb521b8dda486a7e0ceaf1f81491e92387b2a35f04848d74ef59dea1f12728caa12506413c9e08a6f0f6a455c8928e5124e637cc4e989ed140641349e18a6b20c23be482a93bd13ce27fc73093cb14ce418c77f8ddf277e2c8c59b9079200637849e48b1f16662d3c6fc8e551e02415c8829065273639ac8fc93829f431acc7d084b4a0a30d3c6dd5045966e48445955071969241c49dd8b4d208a4ee47768c2320a14b7662892eb1bd23fd27edd045277147a682a93bca3f347e43d65395a39e4cb26afcd5f272a47a47ed4d619542277c3da9157224a39449398df313d64f1482793c114de41fc7278e5713ce281482693c314d6418477c9055277a3bc477f8ddf277e2c8c59b8e551e02415c3df8b571ac148a63d98f5b245236ea6ceca0f22f6494c8ab8f7aa07f114c28c85389a5701fc09d8fa69f5f3ebc695903e9d273a4c2298538a3cf024c8f350c3a186367496e87c520321edc2a28415108a336c76187bf0f7a0a448ca8e190f6650c42788329263a405475882bb00625064999813d283a0d9c8998235268e12c47d98e030a6e429c3638776a68f1edc8778f69268e3aca80cd1950f6e336c6ce92dd0f8a21148618e190f6650c420a8329263a01c48da87ad203246c429984ff1b9146c68ca87b7082a0ca498e88451c321ecca1891b50f5a46cc038841119b646c467d86110b763e9c6aa5019a32a36743db8cdb0a8a1f1420a8329263a4b7442290c31c321ecca1891b50f5a46cc9a79019141e277c8af93b713d64f1482793c1208e3b0c5ab87bf14f246a45ef8c4f1fa210447228c2315b24ccc09b813d236245844b48cfb0c2216ec52f8c3f14de442c7668ded20be415c6aa9157032e387c89283af071a394493989d313ce281482693c3241a29ac82a8ef1277a4bdc55091c91dfe2ca46ef9105277e456410d82192122048405491011e524f247ad8de125264eb2848d19519b61edc8618d9d0a8a1f14208841506524c7496e88451c321ecca1891b526661eb48d991b119f618446aa8ec30f7e16ec70f83af071a456410c821b15b2283c4ef915f276e27ac9e2904f2782297c537904714f23b3482f905712d2455c8928e5124e6274c4f38a05209a483482a93bd1fa22d5c6278bdf235230fc09e9019032e4bdc55091c9165244149e18a6b1de2084c611813722c239148858ded269e46bc84891eb272e4fb28acc7b3032e084c0388f4924b245640498e7522e94bde09e9333232a4c748da87ad2366336c278869f25fa211476187bf0f66151496a875d1d5e14dc92e8fb30d8e18ac97b93f70dba40ac74e4d558f5a46cc42287b51aaa4b543ae852d245533ee8ca87b706524c744228e19286246d43d691b309e2336c8778f691efa33ec7c591731e061ed2a18c8450f6216ec73b90ad0f5a4ccc0148d0e9d6704f409b8f8b0f663df47598fbf22b650c296ecd9d21861edc66d8545108a4c7496e87b30c021f141948411082a3b0c3df930100e233cc3de8eb1057600c48e88291026e04f4a158f1d21d2047c68c90350682334c8b7834f1a4646b485386c701f237dc3bb4cf399e6336c3db90c31b3a4b743e287b32602405c3d680710a8a))) (q (q (ReplayFast.packedGroup 6 0x4c74396837d19961edc2ee872f24d61ecc1cd87c71e62457439d813d1d763e240cb92b8a4d7430c7f78eaf263a1ec439687310f7e46e43de872f0e560dd43e28e3b21ce0df485d8d110f6e332c943902f250244b4935834b073640d47c490950a6614dc687817724d200cc65e91870c2e4e7486e92611dce45a49588fb2a4d73fbc39887bf0e5e1cac3db87c51996430c3d88e3b21764a1c81792cf1d5e4c74396837d06ea17743e38f3124d61d748ae873b0dbe04f49868ee723423e241358263040608040d08fa7a1f636da71dc7b10f8a0e2c7f78eaf21864c74396837d0e621efc8dc87bd1c761ecc7d38fef0a5a1cbc3d887c50716332c3db85dd0f8e17e43ae915d1f263cc47ca86b30d7a35f436e86db1b7248fc695902b1a7a35042ec4e3b9c764cc43db8fef0a5a14cc98e90c31d5e1ec439683750e621efc14987c5071a0df46678ccb0bba4c6c038811f202e1eb47cc904f06ba0d2c8c58137202203dc07581ab02ee02dc0528025197632fc7de8f4521f243dc1cc92c49f331cbc1c585dd0f8e1d748ae8f931f323cc435986bd0daa1d4c2c88db92326467271dc7b10f8a0e2c7f78eaf21864c74396837d1c761ecc6418fa7a4da3e9a641ce3b0f663fbc29690c31d5e4c743d8872d0e621efc8dc87bd0e5e1f141c5837d06ea333c66587b70bba1f1c2fc875d22ba3e4c7988f950d661af46be86dd0db636e491f8c831a5638348154e3b94be332c8e18fef141e4a0c53787b713be1f1498e87b10e5a3abc39887bf17be430c8dc8b290f7a0dd41498b570e5e1cac1c58ad9071a0df461f85dd189e39c472a92a3276e280c8268a6b20c2417c82b8e3b22fe413c936835d0696373409b934b202201c480b919d02ee29dc0129031262a48cc65e8cbf1de24f9c54f8ff71c7a416c77f91251f5e47a49f58e5324222c744e98b3313ce45ec9e98b19165e41c48cb8fe9262e36dc04190f89c7717dc3e2838b0bba1f1c3ae915d1f263ec479886c70d8a3d143a98f8323413fbe3e283291fde4c743d887c50f6e430c71d87c7238e439c2a29017057602dc3d687bd210e461409b813d2739471e6278c3f218639c471d8fcd22161f1c7f7931d15b21ec43e28ccb0f6e177452f8ec907160e348e393e31c2e1af43df8969282615142a1854122fe413c946941b13be24d41a9834b026e01c4a019011231a4d2c8a78bdf014a29dc109891b141e466a71dcfef263a1ec43e28ccb0f6e1774861875d1c763a243df85452176439c753902f07fa3cc41a880b720213fbe98e8ad90f621f1461f8ccb0f6e177462790c31ce2297c7f7893500e247443de8a0f0652412494090bb21ce2f7c94390170a8a150c2a091c10f5a308c4ef87b314ee461498a8ea71a2247943e38fcd1dda0fe41a5910b1bda2f3481a90111f1205dc0559095197a246c6c98dbb1902375489692a3252a36a28f2d02f0bba1d748f283fd0d7a4c1c8cf855b21bd41267f790c30f6201c43e287b7199617741949031141e474449a931d15b237fc61f8c4f1ce2297c764838b071a471c9f191ab1c2e1af43df87c71f9a25a48249413221615142a185411d4e4e7494689df069604dc8c6913b0f6629dc95e8bdf23353fbe98e87c519961edc2ee84f11fde1ecc760832923834c743e28ccb0f6e177486190bb205e0e6c3e38f310eba38ec3df87c521861ec485d839f0a8a3a9c1a8903523823e22760cccb0f6e17743d88ec907163a249f1875d0f7e1f1c194917f99961edc2ee84f11fde1ecc86187b10a8a3a9c1a98fa786964d2a7f7c5b92635462e3d88329209e38a63d881371c5232f40bb5387a70e1f1a8b0cb23163e2ce45998b4f22c241949ca8ded2316372c8a45395a2c236ec9ca8dec9f5b1d647d64ccb999615143db4ccb8f6201c46654f9b9a363ad2665c7c519961ed47cd87b30f62084c7f78ec921864c743db85ef1f4e04f409b819706520e34a0d917f24ba3b047ac91311e8a34441d08dbb1f0a43228bfd17f06523b2476187bf235e1ecc10986c70d8a320c08f934f19213b063d882131fde0e3419490c30f6e17bc76487771d5e4624896912f252a4cc47604ccb8f8a1ed47cd87b315b21ec4109931d21863fbc76487b70bde3b0c3df8fa7026e04f48b08c23189e39c4194904f283639148bf8c3f221637b466587771d8a3abc34f92ac99971f1c8d487b10f6a084c3d987b71f4e2a8453c8a5f141e457c4ef93b71cae29bc7668ef923d2395477990571fde3b242f78ec322ae449436289691fce274c4f38a05209a29ac7788eff27d62c8c71c8c8317be332c9e9900320f2299c9f089ff252602e48084ccb96ae1efc09e81370f66065c9968ccb239e48a2665c7b30436332c5ab87bf027a4cb459f91cf226640d47ad8c99073e491c63c910099071b143638ec91d861efc3d981970426412464192e921560e8402380cd26a13b1619487771d5e49227cdcf9b0f8943163e38ee5218a3b12921d1850f793e6e61187b10f6a084c62790c31ce2297c1948f9b248624d456c931d1d1a458498a811f02422f7c8fe86c70d8a1acc36086bd12d21efc95e8ea7273a1f1c72291a9187e442c6f6940316523244012934f1d6a29dc9498a0f1ac132468bf9051192250a2a01c3291d4e3c4c0189402a84f3a9c3de82bb1e260d04a1351fda4861ed498a93310f62084c746931d15b2) (ReplayFast.packedGroup 6 0x3f543b79248a3f3283c71d8545204a0ca47fa82bb16521ef47648bdf05724b3c61f8ecb0e8e1d144ef87a70bd63df48a487b5284247e468e87b314ee180473187c71e1a1eb48c28347235e3a9c1a28341189e0d6c1ae83f307f24b9c9ce93771d6a4e1c8de80bd016e00940558213126a433456c8a5d1ca21f244b4817d091a469c8784f0d8f8e0e5c3da8329279e46d401481711f3634249da8f0d103e376475583d521961efc87886c126e23f4c9668ebf1a763f3a68ec7b51efa0aec3de832907360e7c3e38d1d0f5a4614753834506823ad46dd80ab1ee1347619493cf0052357c0e68eab1a3a43c28fcc54506523fd48a487b528420aec3de91311d924b3c3d383751e464a548fc8f650d8e44bc99890b124d63d428fcc7a71c7615141948ff522620aec3de8f23252a25a41be837522921ed48128bdf057230fc3a3874513be17ac10a821315b2313c52e91f90bfe18042fe8e630f8e4e1c9f4941314ee33743d685431f66481c99880bb016e49447438f1d126a1dcca2389cb0b3214342878fcf1d26120499b8ed09f67297470680b51f9e24d42cc89cb288d481e3d391310a8a0aec3de8f23252a0dd43da942121521b1c30a912ea3f338ec2a2832922921ed41098a5d042a313c56c87a71fea44c476482bb0f7a3c8c94a896906fa50847be902516520ae496793e717be30fc76587470e8a277c61185eb0f6629e4900839b22be1f1c72291a90c0e181488592b10f5a46148fc92dd21524cc405d8e870a8624d43c89447240d4b763da8ad91542283c8928fe71be6395c823821314ba29bc78090571d9a3be48f4910513a6279c502904d14d63bc477f93eb242241948d48c231c76383405a8f351f9e24d46e9919720fe2d34713910d27c2299c83c900327a62c7c5998dbf217248cc6dc90390aae4b728fcc7a70d8e47e497652b186524f3c0148d5f039a3aac69090f0a2d3461c75050e3819e4662806cf59201a1dea64dc37506fa326c871526181e243c29bdd11f1d4d48b60498087245a39d498950b5a5d238ec15c82b324b24b4c16c9312a4b31ecc8458db71e9a496486a504ba2620aec82550dd9e9a43747a44d4d8f5a12042c48d4d216949ae037926aa5db1b1c3d38e3b0bd6489c3bc87bf1d5e39d479192ec9c4740bc2a985491c464c1a8a4d2871d953f863de802d04663f82a08d41120753e6e1ba83771a123e6a9f4c7c506524fa281bc7b525ce4634a1a514b827e452a783d3d3273d50d672a8aa11de61ed48ab912520fe394c6f98e5714de3b3477c905923d2441472789e7140a41345358ef11dfe4fac908939aa2970d148a55235a64e0302812d33309fe409484353d9873608747a454479542283c3da9157224a41fc7298df31cae29bc7668ef923d21ef472789e7140a41345358ef11dfe4fac9088b291c4e44349f08a6720f2400c9e98b1f16662d3c72a8ef320ae4414832939b273e511c4fb4d7b8156491a6d2d3d7193e1f1c35e91c4993f4f5c7a287c7205e327a84cd0991b4a35ec80f8f671da132967be87c5250e17e47a28cdf194a4f6491a50b19b7a42c2739c7b3073629e48af93b7126a48047248fe713a6279c502904d14d63bc477f93eb13fe4f84533907920064f4c58f8e5714de3b3482d91e9208e417c82b8b231c720ae4159920527ce460483f932d1c4e39ca902ce3b282648148d98069010e1eb401480c6a3031ecc59f919723023cd4063943502de3c1c8f54e99a3a23a6475851b3892a46ca954d2a9206d36f603982df25d13e162a584fd1f9d42c68588f8500d23d428fcc78d0e013fce3638e7525db1c046e58e9c9f5b1f1c4e592a30b423eb2941c7b314f2457c90092829e433d641e6877ca5072a8494193b7140641345388ecd1df247a43da9157224a41fc72989d313ce27fc9f08a6d1de23bfc9f58b2314ce41e480193d3163e2ce45998b4f208e3bcc82b8e3920ca3c849cd92ed20da25a45979127163240149198def1fe6476c8fc8dbd22921d649bd50dd8362435295cce7525d139362db8e4c9f1340bc98351e7a3ce1eca935d1850f594c7e1f1931e9f8b3f143d9507d8ec64eba7facec921cd37a60f087b2a34f3f4c7e752178f6a17ac7a293d7205e1f1c98385532675426684c87bca2b71e943359294a6cf4a5479b4e718d8e0fa43bb5387a70e39c267eccfd1ce13f367e68e709c8b391473852ef86d60dbc9774edd969a3f6a746c75d0bf23af27e8d33f1dcd31ee0bb8171199231ea738ce7119b63f4283aca0327894b0696087c49c7738ec3d387b6a52727dc4fa929320e949468988f2c9c771ec471d82170f8a0e1492890c300e23a3476e931d26ce456c19487bf0d82485a928d3310f6238ec3e28385042e430c92887ad263a469c0388e8d23a23b743de8de9230950361cb940c9bd34d9c8adc7c50652332c85d915b1d4d469e27887b6a56f246c48e92b7234d4bae2768f36a51b308c9db8e5714de3b345508ef923d2280c8268a6b1de23bfc9f58b23166e39243da915720fe394c4e989e713fe4f84533907920064f4c58f8b33169e3f6c7288e271bde4014893906d251a4bac6f48ff520f9332e171834707e14c668359318a5ff3d6c6824d6b9ad637a26eecddd25fd3c1e1118f06a47f3a74296923e9fdf088c88f4c8b991642a271dc7c50652430c3d887c51c7642ec8178fef1d5e)) (q (ReplayFast.packedGroup 6 0xd0c19f83e122764c0c9b1942f24514a1e3d98e3b0a8a17ac8128eaf1efa0ca43d392870bf21f1c73f932f0f5a45dc3df92bf1c7d45de7578347068a1df48bb91629cff506c1f08e7e9ccf3df48fc854506521e9c71d85eb06ea0df46678e670bee18043da87c724da0d741a590251fbe1eb4903811f0242403495b839907e60fe46468213206a4e6489c8c7b0f7a03648c28f431cea16242468f64991b048408f8e3b204a46fc3da832906ea0df46678e7721aa50ac2a787c901b23d0c878821501f232349af8c891d863d5487d87bf047a34346db9087014a43e295bd00d06523d12806c5451cce17dc3da86010f8e49b4194837d06961e9c71d85eb240e150c56c8bdf266247e48df9025216a29dc2fe85ff06ea44b44ef913105760ae4a1080b70176029c928929525de24d448d86c70d7a25a452e90d51eca504c2cc82151396313ca238c3f270d481e2a2832906fa399c30087c71fbe1eb471d85eb23f217dc3da926d069646fc81290b514ee17f42ff8f7d0f4e481c8ea86c7201a3d141cc83f9179a4adc080848d01ea3d0c2c452b78f4e47e42a287b50f8e0ca41be8e3b0bd640947ef87ad23aa2f7c36391bf13be25a49698c4f1d864d746d687bf0e5e4a8c7898dbd26160b6456c854314ba39dc95b8935288e475e61f9386a40f38ec2f5832923f2399c2fb91bf240d42d62ce90d5042640d40cb934b07160722733c54506520dd41be8ccf225a3df48fc87a71c7617ac3d9932f0f5a409473387b5216a475c1d0839b0f8e181ca178ec72662047c0908f531ede078406c8eb30f7a3f543628457091a4a548078f871ec64b8c79d4eb38f6a46fc7588d2f1cee084c7594fd59c7646cc8c28fd50d324e9c6e5901b1cea084c7b24fd58df23fcc74e8f650426406a763ce3b0bd646fc3d3854523aa1b1c91680c5019249240188ec6a3af1ed471d8545204a1ecc194837506fa333c8fc87a70bd60f2486e922d0116475409080a51e364a947b781cb1d56348406c90f0a3ab38ec2f591bf25d213b43628457091a1384856821323a942d671d90250bd646fc3d987a722620aec1599421252a1ef48d99185216a0e6c3e38ff325d23d9499882131d0e406c74e50b58f4e44c494a8e3b204a17ac8df8f7d1c0e42d4a1780a71e91399e2a291f906520df43d9932f0f5a0dd48968f7d250e17e47a28e078f8e0d2c1ae8e3b204a17ac8df83290f664d3c3d3913105760ae415992950f7a49648c28df105b246bc998811f016e381c82581711cce3ad2997cf7d0a8a0ca471d85eb236a00a46af8eab0696348481287c721aa17e499787b5100250bc87851f98a8a0ca43d38e3b0bd63b243a287471fea3b2c61f92cf05760ae45ef87bd1652409450791f91df6475c75792831cc6492c3d69185068e3a9c1a28341189e3ad405e80b1126a3f5453b93770f6a50848de87c722ba510c6e5854d090239d47e78db1215146f63da8d111b76277c71d941307f60ff41f99387237a084c56c909314ba25a481b53779c76409415d87bd205e1d1c3d385eb1c463f149bb903f1bfe3f646ab866d0cca34c43e584a7094636e27eacd111b7640bc19487a70736077c0e9913b0f8e32d48ae8f311faa1ed47ac942121e1492e75787a71c7617ac77d902f2262151419493cf0052492c68b81711f3634249da881f1bb20cfc3df86c126e24d246c48ea0a5073abc15d8b290f7a2f7c81791310a8a0ca44ef87a7184638ec2f587b307360e7c3e38e452352492c3d69185068e3a9c1a28341189e44ec8ae8dbb242a4d2c75a910b1e6232d452e80bd1bda27d449a8ad92505492e2a283290f4e01bc9e780291abe07840b88f9b0682031c896924aa3af1e9c71d85eb23f23bec5078545204a0ca47fa82b91d924b3c9f3912505762ca43de8bdf226230fc76587470e8a277c1be8f23252a25a47f38df31cae411c8eb8e6319ba1eb48c285431d3629dc9bb87b5154250847d190b11de6297410a8a6f15b243bc2a08c4f1d9a415c27884e91df224d48f4907f220a393c4f38a05209a29ac7788eff27d648448328f070f8e39148858ff32152383496e8fcf1f0a3c9c7d64f079542283c59487bd28260ff49c3944713962724951850f0e5640e474989ff1fca4f8458e8a67166641e45a790031e0d4dde71d87450e8e3a6c15d87bd0a8646143d39131252a34442f58efb204a40bc71193771f8a3f641a58d3124d250847d190b11c9a07ec70684810a824ba43638e750e0202246a18ea51a9e43e46c3851908a6107c86952699c761d1c71187a722624a542f58efb204a0ae43a28d9324d23c5481a8e4d1e7a1c046a1907d1d493cf679e8e3a9d370aec3de91850f4e44c494a8e3b0bd63bec8128329073607943e3937702e61ed40588ff325d133762a28e3b06520df43d385eb1df63b2c81787470e8a4f3c0148cdd1e1a3a6c0b887c71e4e04fca218dd922f1475e3d38e3b0a8a0ca47fa91311d920aec3de8f23252a25a41be85eb23f23bec8128b2905724b3c9f38bdf187e3b2c3a3874513be308c3d98a7924020e6c8af87c71c8a46a478687ad230a150c9bb87b51f4642c452e8ad921de150410a84f109d2313c49a910b288e4b746f692e918361b1c8eb92eca6ef40bc2f58e23260e47c42408fa31f9d3c362a2832906fa3fd48988ec91d961e9c03793cf0052357c0f08351018e) (ReplayFast.packedGroup 6 0x38ec2f591f91cce3beca058e71237e40fc8ea87b521264ba28eac7b31c7617ac81291bf1ce21e9c77d83290a923adc2c491b527f21eb474c91d5091a12543de8d931e6e42a48c281b51d020d040bb8fd11d4540fe71d85450bd647e4a059025237e39c43d38e671df6357c3d691d50f6a17ac75787a7207e39fc3ae92d51c7e4a2273fd33f06521f1c1cd8e7f1a360d4c9a54e7f8f8e39c43d3941b1cfe0fbc9759142a07f3abc2f590251abe1eb481f8e7106521e9c86a90ad203639dc24684951d323cdc71187bd07de4a5c8c2941b25524b549ae877d068a0d043e385cb1d6a3d6c6c180331c4a10bc8a184e927bb1bd49ee4d5f86524f3c0148159029a357c8118d1b2835502e3d38e3b0bd6399c77d91f90a8a0ca41ba912d281640949c287b51ea21f1c68991b50f5a47543638d63284e0b8c8d9925d0eb647b42a693549ac71e9c71d85eb06521efc8c28ec30f7a0fa415d90e69a273d443e393850f6a38ec2a2832923f2399ca0590250bd646fc1ba912d06fa1e9c77d90d5215a406c2a793f91d321ef468991d5092a461436382e323da358ca004d139c764fe43da83290f5a4f3c014901d1a2633240b880c7261250e4a1093b525a64ba47558d211d8643c43df8caf1fc639d27a8d38515421ed471d8545065247e4733940b204a17ac8df8375225a0df43d38efb1fbe1eb48ea86c71ea239dc856901b27063a6424a8e9d07fa1ef494b87009ea30d746678e3b04264bbc012802f21263d4472093f4a7071e9c71d85eb1df6151481287ad23aa2f7c363915713be297473b9299215a406c49a8e9912d212549c187bd1652150c8c28dbd05c6398c6278dad24ba4d749d8872f09d22b642a092a30a5a283c4fb925723ad4e1671d8545065247e4733940b204a0dd489687a70bd63bec2a48eb70b1246d49fc87ad1d32120424a87bd270a1f1c7c49366a70b151419491f91cce502c71d90251d6e46d43d685eb0f4e3bec2a4858927f23a643de9185092a120424691bf06ea44b41be926d06960d7c81a8177270a47548548f371d0238746dc875d1d3a1d543ce53859c76152436382e324ba4e143b18fd11e7636e43808d7d1d4a16d270ec32902ee0d2c71d90251d6e46d43d685eb0f4e3bec2a4858927f23a643de9185235e1254240848d237e084c0db82171b2638747e891a31d463b443b1925c9fa33ee46ea91869c3b0ca40bb834b199e0e6c89d8e1d03b23f449868df104d636dc85480d3019631eaa05c54506520dd489687a71c7617ac7338efb23f21ecc8df940b0f6a43bc84984f125d23a6491687bd018e0314014913105661eb48d991851fe639d43e381a727b1502e71d8545204a47e42f591bf0f660ca41be8375199e44b43d38e671df6502c3ae8e3f0f7e509c7ba91b319c2321c67891d526ce40bc711919f0b114d9e3d38e3b0bd61d7471f87bf19e246fc77d929720224d9a678ce3b0d8e0b8c8e250119c7606dc85d4c87a3661d7486a90ad2036388c2468e9d252e1c046d186c7190e3cdc1f590ba99c338ec2a283290f4e17ac8fc940b0eba38fc3df94271cce3bec1be8375199e1ecc8df9025225a49b41fe834b06ba100494b929519c240d4808934b07163f441e4826b01563cdc0d68f4899c31e9c94a8e3b0bd61d7471f87bf235e46fc3d98efb21aa3d349168fdd2152036c67090ba9eeb46bc1948e3b0f5a4f3c8da802902a642b49fc94391eea031c9848e751fba323c854540ba3f238ec2f591bf0a8a0ca43d9934f06fa0dd4667912d0f4e399c77d87c71fbe0d741cd87ad281643bc84984f11e6e3d4474c922d19e21ef406380c519aa46140178e071cea088c978540b8a8a0ca41be87c71fbe1eb43d9839b06ba0d2c93691f91c7617ac8df934f06ea333c89687a71cce3beca0581b7036a085c808934b21260f247738ec3005e0ae41598e070f7e088c13587c91ad642a2a05c54506520df43e38fdf0f5a1ecc1cd835d1dda3f344ef915f276e470c83a9047140638ec81291f90bd646fc9a7920114f20dd466787a71cce3bec6118a5d1cee42b480d8a6f126a3a64246849527063b34724940b0f7a2ca44b4905f13a646142a189e7235e27fc5ef8e6514d63bc482d9059141e4f84533907920ba36746f28de3220a48448328e212286088c27487c923d62b646e08b4d27a6150458f939f1fca2ccc6f68b1916922cbc7378b451cda41ac5f2904107d60b8c1e490a905720acc6b5c0db01a636da820cc4f1d8641045ab8d6a9c4338ec2a2832906fa1f1c7ef87ad23f240942f590ad091a43543d9839b069646fc1ba912d0f4e399c77d8e071c423d346f883c91eb60e248454e67a3f2151419487a71c7617ac7be8e671d5e46fc8128e71245217dc30087b50f8e3c847f58ec32836385c3df83691a360d741ad92e9235e0d14640811f1d6a0094a1487c91002084c0be90d50a9e43c27f5c32907de3fac9fd936302ed48a671d85eb23f2399c7388545204a3df43d387b3250e1ed49818d1b265e1eb49148d1107361f1ca1791d51ea605347ad9023068a4c4a738ceaf0d8e0fb49ae5229a3f21ecc71d85451cce17ac812928726064cbc3d68d1b0f6a3abc7be83290f4e48a41e490dd254a39c405291d4a453346c71d85eb204a0ca415d82b905661ef492c918505b20d148ea80b71d694c0e3da87b31efa0ca42f5941b07de)))) (q (q (q (ReplayFast.packedGroup 6 0x406ca0854478a8a0ca430087c71fbe1eb42fb87b50bfa17fc7be8e3b204a3fd42f591bf225a47e44ef87a722620aec15c82b328424a545ef87bd236646142a18e63288e047c07b80b7014e447c78d92ef18fa43542a78f4321f23e7aa23c7c71c761ef48d99413230a25a43da930b24fe2b6452e8e7721aa085449a8599189e272ca238c3f270d4cbe71d8545204a3fd42f591bf06520df41ba8ccf23f2325c70187a70f664d3c9978efb215a1eb465590dd0f8e490ca13804523664fdc0458fdd284a4ea463d8357069e40d480d90d51d3a439481790331ec14fde3d691b30f4e17ac06480c5006613c49fb8d4d0daa4e9a921c7bf0d821cc493793270191437619487b3269e0d2c1cd90dd0792088c92192a4995738ec2f5854523f23fd41948375192e0df466791bf204a1ecc3d3932f1df642b43d6934f225a44c415d92950f7a3fbc3e391b3230a150c022826504e22cfc5ab8f6f21c640cc655821b23a61ed43ae93552022406c86a8e9d0aaa15447ca93fd1e51438e8fc82bb0f7a1eb48c287e71c763fd48d987c7235239144b482b305724f9c5ef85450f4e17ac77d87b322be480453c9025237e380c4ef90e3205e30fc9aa87b52842493c93f8ad921de297473b90d5042a13a449a8fd3189e3b7c88591650a821cbc9ea51658f6a17ac92790d51fa61e9c29c8d511baa4c7c8b25355a05e4c1c71193549aa31eb48d987c70f4e17ac6d587b5249e406c86a8e9d1aa23c9c8724f6f8156022c7b78f1aa1c73d347a490d5035a3dda856c3291c764f3c8da80430052054c8568fdd27f2031a7f7c2bb0f7a0acc15c83290f664d3c71d90251fbe1eb48c28fef21c54cbe2a283290f664d3c71d902506fa0dd466791f9192e44b47fa87a70bd63df499787ad24b243743e385f90f6a50bc8f392fd0f7a509c0188eb30f7e021c8f18ec3070644fa97ece3b0a8a40942f591f91fea0ca41be8f7d0f664cbc3d68375225a325c667934f24b243743e385f90f6a50bc8c2804525fa047c7b78f52a5fb47e47fa87b3265e1eb471d90250bd63df4194934f24b243743e38e030f5a46cc3d385eb0c2a4bf434c869f274e48d40198d4ca1bb0ca43d9934f1c7640941a5839b07924374952808b248700c488f9242a4b31eb47be8ff51c7617ac8fc8e030f4e44c415d82b905661ef48d9918521c64bf43e350e3808a1ecc71d835d223e0e6c7ee811f21c649627fad31d23f238ec2a283291fea0aec3de92b11d9640bc15c8ec9259e1d1c3a28e030f4e40947b491490f8e180492587ad230a1f9c753834504d236ac8ae87b528863ec487294211b963d6436f8fa6a2933da48fc8e3b0a8a0ca47fa82bb0f7a4ac415c8ec9259e3b2c3a387450f4e17ac8a48efb24961eb48c28ea7068a0d041fc83fb1d6a0094055938d223d45262a283291fea3b2c3d38f7d229218543da904b28421efc753834506820fe475a8025016e02ac866911e9ed347e471d854506523fd49588a0f187e3b2c3a387450f4e17ac3d9928327d24cc477d80e90f8e3da468e52b1a63a38ec1948ff505761ef4765902f057244c476492cf0e8e47e470187a70bd63c8c812929525623bcc77d8cdd0f5a46143f380451f8a1ed4a108f83230e1f1c7858e9d0a9a12047e74f0b9d7a1dbc38053d5941e44947f3907f1c9e279c713910d27c2299c5508b290f7a511c83c93d527dd461e2a2837504ca01143f387a71c7617ac77d837d07f60fcc1fc90fb1afe3cd46db90ef09e2031c0418085223d3f1671d8545204a0ca41be8ff505761ef4765902f05723b2496787470e8a17ac6d593e907f60fe47e28d7f1e36461c3958f0a9aff00940558c9b271b4334067938c9de74ac471d8545204a0ca41be83751fea0aec3de8f231d9640bc15c91311d924b3c8fc8e0313be1e9c7be91490c021ed43e3942127d20fcc1fc8fdf14ee1eb48c282710fce09945ab8b3f21f63cd46db8dcb1de64cc408f80f7016e1be4922911f1e863c6c768815f1afe435a779ce3b22922a8415c93e7224a1e9c898854505761ef4791929512d23f9c6f98a0f1cae411c77987470c021f1ca0987b516522f7c61f87450bd63e0c8ba8a5d042a2b645378c4f20ae3b349c38ef923d244148838615248a1dcc768853921722c8459b8b4d1fb641ec5f2906b280e2d245998b1d27d63bfc7788a6b209a280c50289f513ce148c95189d2a56315141948ec91c764b3c7fa82b927ce44943d3913105761ef4791929512d23f9c812837d06ea2ca45ef8ecb205e30fc3a3874523f2380c4ef85eb0f6629e4900915f27d2274c3e38e4513ce46a49588efb1e1a1eb48c2854304e21f9c132925516ae283c59f893520fe389c88693e11b561ed455094211f062b64877854114ba13a4a238a6720f236749e993ef2216313c10a91d319960f4c79a53efa24a3f9c6f989d313ce28149e2904d14e23b3483f8e27221a4f845368ef120b63bfc6f293eb24222d347ed8b1f16662d24a03906b17ca411c82f9059220a441c5338c231bda4fbc7fd8ef724662f848ed90391c8e410c9f98ddd168936ae3d687c7260e3cc4240918f1e4d4ac671d85450f664fa43e387a706523fd4898902505761ef4765874723f2380c7be91490f6a508495892fd8f5a181c30a86f925fa3a742408daaa4ab1eb43d38e3b27f213c422493f724aa12d28fcd31d0f4e) (ReplayFast.packedGroup 6 0x468c7f68fd102ed3bee7ad913b0736088c65b81f2a50f3abc19487a70f7e3b0c36083e724de05c478d8cb32046345c85d4d5f9c7615142f58ff5192e40948df91f91c060ca43d387b3269e357c3d692871df64c0c3e38fef284e3a9c1a2834123663ad40198d4d21de3a7427891ab018a022ca1290e5205e3d128d5ce3b0bd615143d391f91fea325c3d98d5f0f5a4c0c3e383291fde509c8d98e03204a0d141a08ea71d6a00cc6a68e9d1d5e0d1c8d587b504d22cfc7ad8e1704f22d5c943934f0a8602ac8719247043640bca1290e49fdf3abc3df8ec30d820d0c19f926f1eb63c6a981c7b306520e6c98180471d4e0d6c7f790dca6071efc8c28ec30f7a0f9c15d83c8a50f38ec2f585451fea325c3d98d5f0f5a3abc8fc8e03204a0ca46c187a71efa4a1c30a87b52606346c99787c7285e49dc8f18347068a1df46dd913b1eb205fc9309362a3c738ec2f585451fea325c6af87ad1d5e0ca43d387bf230a3b0c36087bd07ce49bc15d91e31d654cbe1ad90dd20963fbc8d787be992f4c747fa91f91c06151419487a71c7617ac1ba837d225a325c66791bf204a4cbc85a8efb1d32509c3f3804500923c4c13682650f5a46cc77387c727f235449d280c5017e4dd40198d4d28863a7498383630e6e0d44a128ebd1fba32bc0478083195232c40468f591fb2438487d854f1fa236dc8788177214a0e2465a8ffe9aa31f1c8fc80490f5a1f9c2a28329284e1e9c71d85eb1df640947fa91bf22620ae415992951aa205c478d8cc9018e31fc8d68083195232c46db91d31ba643ec0da929b1eb21d5491d53f99c7615141948e99284e3fd48fc80490f5a46cc99793f92862419c7d04d518f4e4a543e38e3b00921eb48d987e70bd63bec8df8e03006600946a694431d3a50943808dc51da21d5475e87710a723544314909a9dcf1514194837d1dce4a341fe8f44a51b151419491f91d32011471d85eb1fea0dd41be91bf00921eb43d390b51df63b9c946802519364cbca1391b300663e84062808d196232a40418caf25de29dc70190251a9a09c45ab8a0f04ca09b43f3912d13be39dc86d8db71ba643ec79d83f3252a0f240db8cea9f431e9c2a28e3b27f213c434f8fa1249139de7e683291c761eb48d991bf1cee4a6475b80c5231a3d12977c545065247e474c80451c7617ac7fa837506fa46fc3d390b51df63b9c1ae8ccf192e3f7406284f121dd3b9e2a2832906fa0d2c71d8e9923f201143d385eb216a3bec15c82b31dce10041fe83ff1afe4a9485d4ee78a8a0ca41ba8e9905660ae485a932f1c7640941be8ff523f23b9c0558f1b25de31fc75b911f0f6a32bc0418ca9196236dc8c383d7218d3b9e8fc8e9900921eb43d38e3b0bd642d477d8ff5237e1514194837d06ea3b9c6568a7723f23a6450789df05660ae49f391250f4e15141948375225a44c494a89691fce37cc72b90471c76509c7fa80490f5a46cc9978e6306fa0d2c936827116ae099459f8f13165201143f385eb216a3bec8128e030066009464d80bd1a9a24d483f8e4f13ce28148268a711d9a417ca098f83206a1ed40bb85490b12364c7e890d91d463b443b187011b164ebaa09c2b928260acc5ef8a0f237e38ec52e90d51d6e29ac2a787b515423bc4a10917504423be4866919915b2085482c91e907ee36dc627910521e243e46618ee51baa4fb461f9386995b47e474c80490f5a01143d38e3b0bd642d477d8ff5237e1514194837d06ea333c64b8f6f195a3b9e9778e77018d32b62a2832906fa3a648fc934f223e088c6e28375192e333c0228f6f07361e9c8969131252a0acc15c834b24da509c02487ad0a8609b471d85eb216a3bec99790251fea46fc70180331afe353465682ef23a61c047688ee721aa153c2a585a30b4a07cc70d8f5b0c6a18c431b85411baa467474987ca9dcf40d49a581b71dcd3a663d38e3b0bd642d477d932f0a8a3fd48df832906fa0dd43df86c10e6249bc74c87c71f2e386405f4f978f4e3fd471d85eb0f7e3b0c71f854506520dd41be90b51df63a643e3875d0f6a0854360912d23f2380c3988f971b1a36cc9378f1b211e4cbc8df913105760ae41599371252a49243de91750f0e031c310861f245a45a274cc7bf0d821cc493783291fbe4bbc3d68e77230a3a643de50b5a65e38ec2a290251fea17ac8df832906fa0dd466791f9192e380c2fb86010f6a1f1c936834b1fbe42d43d68a77288e50440228c7d023e447c63d942b206a39da63ec54506520dd48fc8e3b0bd6380c7fa9025265e18043e3941104e22d5c1be8fdf0f5a509c8d9826504da01143f391bf24da17dc3da834b216a29dca238a0f1f9a277c63e928d0066009464d8d4d010602347a192971e7646346e9929921b636da7a1ce3b0bd615147fa832906ea0df48df932f0c021f1c7ef87ad23f249b42fb87b5204a0d2c85a8a77288e4a347019411284e31f41388b572366099413680450fce283c7e6912d13be1e9c94a918d1e854a369778e77017d4636194837d07f22f341f9839912d22cfc5ef8f1316520d2c9368eed0f6a009464d80ad019a023c041893523a643ec48e82131b6e297456c90a5071246349498c3f25193d0e1948f4498fb38ec2f580c9018a00cc9fc84f10d3e12d42cd8588a8230ca41be8fdf0f5a0dd489687a70f7e38fc3608731211e49bc30a862d25de)) (q (ReplayFast.packedGroup 6 0x277c53c893522be39248ab907f1ca6274c4f38a0f1c4e44349f08a6720f236749e98bdf0a8a0ca4a13938723521e9c2f592e923124c8430b90fa9af71ecc1a283411d6a3d6c6bd50fb9e460dd437c82650dbe3a7487d92e4a3134edc724907f1ca6274c4f38a05209a29ac7788eff27d64f1453890471d9a417c82b8ef923d24414397918904ca2cfc88493eea38b38ec7fa87c50a8a0ca43d392390bd63b0c3df90c3284e4a7c7fe9387238a4b5467886bd0d8a3abc7c18f2325ea1eb47b38e9d0c2e3a1a97ac06f25e950e671d87ad247246cc9c387a70bd650e48344ffd99be4e1c91c8e3b0f4e17ac3da875d0bf247143be86bd0e561cbc7fe923f1b45483e3d387b5238a1af42fc875d0bd640bc7118fb1241e3a3474190af0dce1ba4999901f1d62368484c4cdfa63a38ec7fa85b70f66337c10e85450f8a10441948f8128420e6c93387bd056644c47e5938724721e9c2f5934f28364aec1a58fdf07fe02c405587ad219a454c7a48d07034e3c8c94a918526f64ae266fce3b1fea277c2db87b322be4edc2dd8935240239243e2854508220ca47c082b30736337c9f3907f1ca6274c4f38a05278a499c3de8bdf1f963bb46279387247229e461f87a7184617ac3da8a9f0bf24dac8e287bf16ae1b1c36291af12d2389c8868e6514e23b3477c8fc10322460450791c327c237bc53690051de229a477f907920063ddc6f28de314ba2b649088edd1ce53dde71d80710ad606dc7bb4fc18f4e48e49c38e3b0f6a471436286c70bd64dac3df8ff50f8a151419485b70f6610447e5875d1f823e04159839b19be506c95d840107fe02c40558d7f21060114645933aa70f151471d8ff50b6e1f143e3841106521ecc7c08fcb270e0f9c1c0931d08220ca43d9837d06963b9489d8eb51eb632dc0559358a70f38ec7fa85b70f661f142a287c708220ca47c08fcb247217ac9c380b7263a4aee208832928360d2c9525387a63a283c3d392391c7617ac76187bf0a8a3fd461f8c4f270e1f143e384110b7616dc3d9839b24ce2ca43de832917be3e04159913119be3f2c8af920114f2277c49a941b06964a947ef80b101561eb48d992bb271225a482c821d261649fc7a48ad91ca1416671d8ff513be16dc3d9915f276e16ec49a92011c921f142a287c708220ca47c082b30736337c9f3907f1ca6274c4f38a05278a283c8268a71208e29e4766905f0f4e48e489892bb271225a4713910d27c229b4778905b20b2499c3de85eb28363f7c3d691b3240a2ca45ef8c3f153e3bfc56c8de5220a3f329c4c6c52712385a95dce3b0a8a3fd43e287c7082216ec2db87b30736499c3de9239065217aca0d8fdf0f5a46cc7c0834b1f964a9405580b113be457c9db8935240239241598cdf27ce41fc72989d313ce28149e28a0f209a29c48238a791d9a417c90287a71d861efc61f8c4f270e2ca45ef84ed15b225a482b8e27221a4f845368ef120b647a48828fcd043a4c2c93f8f491ca329740fc81fb13ea39427e6cc4f270e3f348858ec30f7a1f1c3da8a9f23863bfc6f793eb200a4844534907920064f4c58f92bb2426372c7688d8d1b7148e698e8ff50f8a3b241949239082a439c15d87bd22621dd43d386171f1d48e698e8ec91c763fd43e285450652430c87385bb0bd616dc49a89df0e8a1d1c2b4857914ba1ecc9f48bdf1c8a30fc627910b141e42ec81782bb0f7a2ca489a82b927ce48e4a1091310f8e1e9c9a792832662047c05b904b1e36421c3df81531f363a9c9ad912d103e333c37c91ad1d3a1b7c6e58db7211a4bcc6868f5aa50738ec2a28ff50b6e16ec49a89df0f8a0ca43a287470af229743d993e91d922f7c7228c3f189e442c50790c32176439c15d87bd165244d415c93e722be4edc72b8a6f1caa29e4766905f2402392483f8e5313a6279c502904d14d63bc482d905922621f1c8d487a718464a0c56c8f2323d24a5488289691c4e44349f08a6720f241746ce93eb27a6484458f906516662d3c9838aa11b7e2c4c58890b9246618f481c939b1bda306c90a8ef71e1a412c9d387bf16ae372c8a5912327dd3c3671d8ff50f8a1514194837d1d92439c15d87bd1e4644c485d902f0b6e1ecc9f487c70aea15cc3a387a70c2613a42798f0d1e163fc43d68e9d08a6463a983c7a70a8a3fd471d85bb0f8a0ca476490c321ce44c415d87bd187e1d142db90bb141e1d1c9418f23252a0df42f5893513be15a42bc8a5d0f664fa45ef8e45189e442c8178b29226a0ae49f3923928421f1c2b9875d0bf24c1c79892ed1e1a3ccc79387ad1b563aec2108e0321a242a40ad80b102e548e63e391a90f66457c9008c230f6a2a7c99d91c30eba17e49839227247247c425b8b57246630644b48ded15b24de2834c7ad0f4e13b483453e988224fa27facff50f8936366278ec30ef64e1c5ab8d8d1c013fd6861931d1fea38ec2f58545192e3abc8fc8e0306521e9c6c190251abe4a1ca138049068e3a9c1a2834128061eb43bb8eb523661acc01980251a9a4c4479d8db50f8e1804a21942522ba371431490b31a6e4f746684db59fea325c75785451c7617ac8fc8e030652360c8128d5f250e0d1c3d38049068a0d047538eb50066353498880250efa36d47ac8e17103e46fc738913d26f6047c77d8eb70f6a08840bf80cd215643c4109942c9df7022c77d4eb79d6e) (ReplayFast.packedGroup 6 0x5004846cdcb1b6e036c84692f31a1a3ad28e2d31d1c7615147fa85bb0b6e1ecc3e291c5082a48b480e87ad065245d481387bf2872509a813d02708b248d28bad31d1c7615147fa85bb0b6e1ecc91c93870f8a471420a922d203a1eb419490e7070a0f9c71f85eb07060fac1f491751c1a3d141d08f571eca380c91a87bf09fe4cd402291af07be4d3c7549305205148d698e87c5246a40947d44e3f8f4e17ac3da875d1c7e1efc98e8ea98f8a0ca47a2902f1f023cc43d385eb1d4e3aa4a138737203e46cc7b38c9ea2eb1f143d98f45074247448ba90ab24fa1ef43da8ca52366485a916ce3b1fea1f148e28415065216dc3d985bb0f4e44c415d87bd245a13b4362929520963e3c928928f0322064c6f594399c761eb427f9438a45b38ec7fa87c505660ae42a291c5082a48e419485b70f6617ac91682151eae323c1718347235e3d3c85891d325ea383479a80a30f5a0f4c27f8ccb215e4cd41d983811e9a3ca410d8157029a32449d54c8f9fea1f143d387bf0c2e412a916d31d245a1efc9c387b50bf21d7471d8ff50f8a0aec3de8545238a105491c83290b6e1e9c2f58ea7253e323c706807100de02c405190af0f5a3c6c84385530aaa46cc6598e9d1c4642ec7a4838108024512647ce3b1fea16ec3e28545065216dc3d991c5082a48b43df929f1d4e0d1c1ba8ccf05761ef49a982e3270e1ed42fc875d05660ae489892390f4e17ac6478f6f23661c048548e9d1c0601248058cee9edf38ec7fa85bb0f8a151419485b70f66471420a922d0f7e4a7c753834706ea333c15d87bd26a646bc17193870f6a17e43ae82b3057244c43d385eb0d7a42a402480451ede185c06386f900663a74805923ca1531ed43e28e3b21523cdc70483eb1dc6388c85d4c8fa35e0acc3d680290092031c8548c8f1edd48b69c387b50eba38ec91c87a70bd638fa8e2d31d238937ae0378deaa38b48e471d8ff50f8a151419485bb0f4e17ac761929f0f7e430ca1391c5203a50e471d85eb0f4e3fd42dd85b70f6648e476187bf238a1f1419490c31e8a0e849168ffd20b948b69168e7500d203127fece3b1fea16ec2a290c30b6e1ecc8e2923500622ca47fe87c515b2277c8af93b7126a4804724915720fe394c4e989e7140a4f14507904d14e2411c53c8ecd20be415c4b48e27221a4f845368ef120b647a488283291e8a0e7c80e87ad21ce48e42f5941b0f4e3b0c3df9427235e2d5c94f934f189e30fc66f8e4522164e1c8d48c2300e636f41c68389018a011452e8da52526022c0f08a67154237bc828942502ee41e477f90051972306c6ce93eb224e38f46f693d3242241b4721906f163e41946ee8b3522562d2c5a793f31cda39bc98c505d9c763fd42dd8545218616dc3d991c5246a00c45948ffd0f8a2b644ef915f276e24d49008e4922ae41fc72989d313ce28149e28a0f209a29c48238a791d9a417c82b89691c4e44349f08a6d1de2416c8f4910506523d141cf83a1203a1eb491c85eb28361e9c76187bf284e2d5c94f8c4f187e337c722910b270e46a46118f4f14ba299c83c905d1b3a4fac9e99211163e2ccc5a78fdb1b4a2a848e68f35232e2d24a03906b17be480c5f28ded19fa4fbc7fd8c1b1baa2f8470992932276391c65c93f31c7a4fc45a251cd86524d3c61180c5239a4ba40459197284a306c9018dec9b4b1e9c2f58f671b49471686192390f8a151419487a7226247142769388a38b38ec7fa87c50b760aec5948ffd0b6e1ecc8618ad913be457c9db8935240239248ab907f1ca6274c4f38a05278a283c8268a71208e29e4766905f20ae47145508ef923d244145ef82b3057244c42a283290f4e48e42f58ec30f7e509c6278c3f19be391488593872352308c4b48f4f1c4e29748868a6b27c23bc45338eff20f24fac6ce921127a6419458f8b33169e35ec9ae877b1d5e1cbc7918dbf0e0248cc3c59039183650d46f64d7b9ffa38ec7fa85b70f661f148618ad912d216ec90082b905661e9c91c85eb1d861efc7a78a5d13be29e449a915f1c92455c83f8e5313a6279c5078e27221a4f8453390791b3a4f4c8e28aa1276e28148268a6b1de23bfc9f582bb16524f1453890471d9a417c82b8ef923d244145ef85450652506ca138b57189e30fc66f8e4522164e1c8d48c230d8e4bd46bd839f28423cd405891971ef233f49f78dd51d69508671d8ff50b761b1c97a87ad0d7a1acc2db87b30f8a430c56c896924020ae41598f4f14ba277c53c893522be39248ab907f1ca6274c4f38a0f1c4e44349f08a6720f236749e98aa1276e28148268a6b1de23bfc9f582bb16524f1453890471d9a417c82b8ef923d244145ef9421226215141949427269e4e1c8d492390f4e308c2f5927f25d2462498f861721f60d141a0916125263ad47ad81a5286a02ac76f8ded0436509460d4d7b9ffa38ec7fa85b70f661f148618ad912d216ec90082b905661e9c91c85eb1d861efc7a78a5d13be29e449a915f1c92455c83f8e5313a6279c5078e27221a4f8453390791b3a4f4c8e28aa1276e28148268a6b1de23bfc9f582bb16524f1453890471d9a417c82b8ef923d244145ef942122621514194941b16ae313c61f8cdf1c8a442c9c391a9184642ec6bd93211e6a02c47bc8cfd25494c8671d8ff50b761b1c97a86bd0b6e1ecc3e290c315b225a49008f4f14ba))) (q (q (ReplayFast.packedGroup 6 0xe0441983d1067e15141be8eab1c263ec42e783eb1f7d41d683a87c5251e0ca4873528f882a1f1283ac7c5082a1f1476187b10b6e41d415d83291e124a543de912d251e40ea761d2c90f8a421c3d784ed1c763b0c85b8457202e1eb2761c4ad1d861efc3e29245105a421c3d784ed1c76469466d8f73263a18442a290170f5a115c7fa848f08fa1ef415d8eb1052200c469790bd026e04f478d81e11a2e1ecc81a8fff19b13b0e3e29245082a10443e3882d210e1ebc2768e3b234a336c7b9934108be3b0c91392f9209615dc2568d73243e3ba43ae93b1217a45b49948e9d1ba21ed48968669205e35e43de9345263a184480b942b21ca00c48e88d2f026e04f47098f1b1e5e329c0f0837b1a2e09d471883a90756443c8898e2ca0eb1e8c83a87c6a48b1f1419492450f8a3dcc81092510f7a16dc84387af09da4a0487392c90f4e3e948ad8ed51e5a1f1c98e87bf06ee39746408ed71fda3ad48e280b1197a42fa922c7c5065240843e2931d0f4e4b247b992510f7a16dc84387af09da4a0485d90e722b63cb49228377267e344468d8eb5206a02c48a750218f8a421c7b987b3204248c43d3925b27a6212c2bc857724a21ef43d787c525924b1c29b877726ae14dc3bb931d09da3dcc702845f0f7e0b7478f8f9110aa0ca492253d38f8a3dcc9e987bd05760cbc87353d38f8a1e9c96490870f5e13b491086d527a63dcc9b292aaa4b71ecc3e28f730f8e0e6c19490baa52b421c94a87aea4631e9c3d987c51ee648c43e38fa524b61ef2918c7c506523f2a7d2d2c9210e1ebc27692211f4a1b5480b92aaa0431f1415990209f230b5c9108f91246236da964d08725913c7e3638f1f0df61a7474e8dcb1b6e0b6c16b87af2026117c3df52098f6a48248e19124a0eb1ecc66d90751be54d5e1a39356a0eb0ca43e24df39f961f12892ca9f224a3f9c6f990751406413453889d313ce27fc9f08a6d20c23be48f490471e02415c53390631dfe4fac5918e39208a1ecc53c920122f641fca0753d3a10e17cc3d7532d86960cfc1be4eeb99b64a029a2d3451dd538ee2f685e71c761eba72bd1251fce37cc72b8a6f1406413453590611df247a44e989e713fe4f8453390631dfe4fac99693d3200641e483b8a7914ee40142dc92011bde24d47bd4f738f4e0e1484387af1d921b147b98e29065248e43df83851d92421c3d793870f8e1b148c187b50be63e4c7ac913924360e347be86011f161e347a09221259644c47f087ad23ce3b6a714c32924721efc1c28ec9210e1ebc9c387c70d8a17cc7c9875b0eee3abc89c921b071643bc98e85371e2642dc90f8e0d0aee38a480b87ad1fea123c8c887bd1f6a3a748b78d771c26439291cc3851d92421c78287aea70f10447648385210e1ebc2f986c50eee4e1c3df85451e254e1e1c290870f5e3b247825139a10e13b43d7521b9d920e1484387af0be6486c362935d03664c7429b901722721eb47fa87bca4370e1484387af1d92486c3df87a71e09486e1c290870f5e17cc76486c50f4e4d742a28f139d5e4c7478987bd210e1ebc2f98329264614dc89692950d8a13b490d92209e1f10447875045964641128e2d31d065205da7fad0870f5e336c36284ed258e487c910848f1d3a10443e352518f8a496e197925aa10f4c7484392511c763fd43e285450652105487383e907be0e041f383eb070a16dc3d98f45074216ec8e28121023e1fd49c39239269e0df46d783750f5a333c71f8f5724de3aa4a139439192250a410c8cc0a4df38ec7fa87c50b6e1ecc1949251210e10547a285bb238a1fd46d787ad0f7e1b048c287310f7a49bc9938d2ea10f4c7486190869e773a7479d86f8a10f421c5ab8e3b1fea16dc3d987c50a8a0ca42dd8e8f189e49448e287f5270e46a491c8c3f126a1e9c61185eb1f023d14873941b284e39141d0839f221636bc3d691b3241e4a7ca1c89692752283c8ab83452526500c5948e52a2af283c55091570652509c3d9934f15b22f7c090811f2662457c9008a7913be308c8dc83751652333c9e88e531baa0e241c58a5d286a494a729cad914f2277c3d9915f276e4804724915720fe394c4e989e7140a4f14713910d1cca29c47668aa11df247a49f08a6d1de23bfc9f592111bde4014534907920064f4c58f8b33169e3f6c823905f20ae2c8c71c8329269e2f7c090811f272a340c0a681a522764d2c7a98cb914ba086471e943523d6410c8378b491bba44ac894940727e6397c734906b17c62f9c7fd53a98f8a0ca47a2839f205e439c9d48da4a41f0e7c81783290f6a483c9d4cf3107160d449a54daf865236ba843ce3b24721e9c2f58ec29d1f38ec91c87a70bd63b0c3df52519c763fd48e2811f26624e1c3e285450b6e1ecc3d3913105760ae415980b720961ef4928931d0f7e0d1c747841506524d3c78d908726a63e3c1ba8ea702a61be435e8ccf27521b7c74e91ad21194946861931d24a1494e9db8e4920fe394c4e989e7140a4f14713910d1cca29c47668ef923d2283c9f08a6d1de23bfc9f5921114ce41e492993d3163e2ccc5a7904720be415c882906517be36fc9f790b9232e4b949d352518f4e38ec7fa87c5238a4cc482587bf016e0acc15c9131023e4e1c91c8545065216dc3d985eb269e506c78d908702a63e6c896881f199e49449d486f9235a1b1c35e86df0daa) (ReplayFast.packedGroup 5 0xca47589333210e1ebc9a087bf1fc250743d68235258545ae7cd8170a18b05cc0b88cb31a1643128afc4ed210e1eba65ec7b1026e32f29aece3b25924d7476487a70ef2421c3d787c51d860ca48af87ad22d6115c90c92c7243e1ec47068d73263a15149d8912d21de3ce43da9345027a04dc7da8ff508221ef43e38031057634bc3008f1d1bd242f27dad28106ee3ed492f4cbda17e32f48e2515f8f8a457c80b87b0a2bf1f141948e3b25924d74764915f0f7a494415d90bd106a1f1c84387af0f4e38ec2a38fe10f7e33449a087b31c1a12146d7515f9c764b249ae87470f4e1f141948ec31d921de484385471a961efc8af8fb721ce3c8c9424fb788221f1c7db90eea2bf00a476187c506820d142a3915f1a0a4bfc9108dbb1f72488c68b87c7082242ea8afc1391a1d3ce679c85c921dd487636a86ef24393b0e3d387c51d861ec42a2832918462b642db8a7914ba277c3d9915f276e421c4b385bb126a48047248fe713a6279c50293c514de3b34507904d14d63bc482d91e920ea313c72a905f20ae212c3d78c3f1e0a3b242ba87450e8e4fa489a87c71c8a2f7c8d4910b09da4b249a092c7212e48643df8b571c061eb48a58029202a48549108ded1b161b5474e920922fa3c946e58d4925ce25345508e0f1dfe37f49f58cd7057201e484e8b231e9642f46d780c3027238e464e819103b6073c8aa8e569e0b1f1476187b10a8a0ca483a884b210e1ebc78287bf0c2e4da470b87b10f5e14dc78984110f8e4b24963921909261eb49d39014a13b08fc03c909ca7af1f14194841127ad41d63e283290f8a421c3d78ec30f6241d44198d5d0f7a3aac2db87b307364a5c276931d0c324b247c74eab9aba1ef484387af09da1f1483a88330f8e1e8c98e8eab252e4b247c74eab9d56421c3d78ec30f62212c98e85b70f661f1483a88331aba1ef476481d702e605dc01980291bb64ccc8578f170f7e0d1c3d687a30f5e13b49914d5d9d561f1483a88331d861ec42db87b31aba0cbc01881d7263a05ca9d3c7af09da4b249d386d52441352e3d786c30cce117c80953a78f5e13b43d893a708fe42bc6a590969d571f1419487c520ea20cc7558d5d0f7a186498e90870f5e13b494b92c91f1d3aae30c90870f5e13b43e2907510663b2476187b10b6e1ecc42583b107361f1c7558033006200a46ed87bd0f5a13fc96c90af0f7e0d1c991d32308ae48648968f5d1b0a35b46a58f3a9d573b0c3d885b70f6616ec3e2907507360ec41d9902f0c22186498e838110663b24425817102e64ccc0a681cd03c23d6c0618e0d215e3aac3da931d067e15141be8e131e613aae1cd83b1263a)) (q (ReplayFast.packedGroup 4 0x4fc96050258f8a151471d915f1ace4c7481290230f5a32cc77a82bb0f7a0ca42088fdf1d4e1efc014916b225a4f3c68b91b51d863b2480d8eb90f6a421c3d78d4b09261b0c3d186ff1d7e4312811c48d210e1eba659c5450f8a1044194931d00524f3c7ef8d0f19663a9c1be87bf20463baa6b3cec31ace1f1498e8eb121ce1ec42a2832d00624ccc784915f1c76421c9a087bf05223e6c66d8415202621543788fe126e54d0671d90870f5e1f1498e8eb10a8a00c478d8cb3065a457c9a08e0d091a34bc3d6813f1dd610549339327281a1ecc66887c69dd7457c398935ca1cf1f146b3832d1e123dcc8738d67065a3dcc775931d006205cc9998f0922be38ec20890c30f8e43bc3d792c90c024db499587b29acf457c71d87bd0f8a0ca46b390171ee61eb4940841526ba14dc7fa4d67a63a1ef43e285450f62409419488550d324ccc784915f1c76421c6b387ad005249ec09f81391dc21ecc9eb87c70f46404c20a8f4521ce36bc7068f2aa027457c71d935d259214dc8094ee1a10e1ebc3d887c506521a647708cd10f8e104478790e71d5e3b2495d4cd18f4633426b3c7af0f6212346b34eaf8f5e3abc9ab83470f7e1ae46c74d678f5e1ec427f84571ace3f3a99ecf73267a40943d85333895e12cc784915f263a38ec34f87c50f7a) (q (ReplayFast.packedGroup 3 0x405c3d6908725924a5490e86fca63b1f141948d67263a4d7420a8ec324a21ef49a990229d873b0c3e2931d1c764cf2706cec30f8a4c7471d8e0d267a38349ae87c508220ca46b3931d24a21ef49a99022a6bb457c9ae90870a6e4b1a811c7a7252938362a287c508220ca498e8e0d20461ec47b990171f96494465e87ad0f7a42ec9ce9184a1771f143d883291ee642ec81787b31c1a3b0c98e8e3b1baa04f40bb9345217e1ed484a85f71b2648da811c7c508220ca481187b31be63b246ed90870f5d3b26764854508220ca498e8e3b1a1e3c6c95d8d0b265a3d6a811c7c50822408c3d680291966343c67f8d01204a) (ReplayFast.packedGroup 1 0x7b7263a38343e38d6722be1ec48438f3f0f5d457e70687c70f461f146b3915f1c76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000200000000000221000000000000020001000000010100120002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000200000000000221000000000000020001000000010100120002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000200000000000221000000000000020001000000010100120002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 44, 56, 64, 96, 113, 168, 173, 177, 225, 248, 253] 0x2100000200000000000221000000000000020001000000010100120002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
