import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1546a128e)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21dc33857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x63e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1fa1f43685d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1706d95b0)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe21a433849) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1a625449883) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1f43d85b) (leaf 0xccd92242))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x1ce2a453887) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a32462845)) (.fork (leaf 0xe21bc34851) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc74871)) (.fork (leaf 0x17626c4981b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x11621441803) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b45282d) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(finish h)⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 54 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1626bd296)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xda19431825) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a27446885) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f22043c877) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d46c879)) (.fork (leaf 0x16a2b452825) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1161ed)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1857032aa)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d21c434829) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a4648a9)) (.fork (leaf 0x16a2744c895) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x10c17b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1622a452889) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1e43a835) (leaf 0x11c808))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6b85f)) (.fork (leaf 0x12e23c43883) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x60040)) (.fork (leaf 0x1822c456831) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15b6af55c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1c619431823) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1d639471863)) (.fork (leaf 0x19a23445885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1141f7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b42682d) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d197) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1f23846c899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1d62b45582b) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x153876)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf21a432849) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1b235469895)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd0599244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x110a1f)) (.fork (leaf 0x15229c52889) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xb7567236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b458871)) (.fork (leaf 0x13a26c4a81d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 48 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1696cb29a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xee1bc33863) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c234464851)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xc958b240))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfe1c43782f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1762744d893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1021f43c871) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1622b45288d) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x18ff182b0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1ac3184b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2744a885) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021f43a85d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023f47687d)) (.fork (leaf 0x1d22a444829) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ea1f43a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c629c528a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x19226444885) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x7c078)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1576a7290)) (leaf 0x1762cc51893)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1dc33857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a29451885) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21b43284d) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f23646a899)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12581a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1762b45588b) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1776e72a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219c24829) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1ec3583b) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212423845) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19231442845)) (.fork (leaf 0x1e21c436831) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1e23b4748b1)) (.fork (leaf 0x10f19b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11a22442883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023e4788e1)) (.fork (leaf 0x17e2c45788f) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x165ec4298)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466891)) (.fork (leaf 0xf21d434859) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3384f) (leaf 0x119882))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13e2744d893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc3c871) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1578fe)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xf61b435863) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1aa2644a885) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15229444829) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1ea1e43a835) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d45a875)) (.fork (leaf 0x17e27c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3846f85f)) (.fork (leaf 0x15226444887) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x6604c)) (.fork (leaf 0x1822c454831) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 51 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x15eeb6294)) (leaf 0x1ea2d459835)) (.fork (leaf 0xda1a432863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d638c51863)) (.fork (leaf 0x15a24446885) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b875) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x16a2a452825) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1942682d) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644a889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23244c859)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1548f8)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xf21c434829) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13a25449885) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea354698c5)) (.fork (leaf 0x102a03) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22c4548a7) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x10f1c5)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1e234458871)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6d85f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x105159) (leaf 0x54028)) (.fork (leaf 0x1622b454891) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x16ced229c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xee19c31827) (leaf 0x16e29c1b827))) (.fork (.fork (leaf 0x105133) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a22c44888f) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x10616f) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x10d1ef)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043c841) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023fc708c1)) (.fork (leaf 0x1622b44682d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd618c2582b) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d638c658ab)) (.fork (leaf 0x13225c49887) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d43685d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1e43b867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x15226448889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762d459893) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [19, 27, 83, 91] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x148860)) (leaf 0x16e2cc51893)) (.fork (leaf 0x1be1fc2f857) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x400708de1b834050060)) (.fork (leaf 0x13623c4688b) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21dc2b837) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15229451885) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ae2644b887) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15a2ac5188b) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x173ee02a0)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf21a433849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a626c4b893) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1aa34c49853)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e29c51827) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa32462885)) (.fork (leaf 0x1e21c437831) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1e23bc68871)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12621441803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023f4788c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x14c8e8)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xea19431825) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da394718c5)) (.fork (leaf 0x13a2344280d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1ca2d452885) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1101bf)) (.fork (leaf 0x1de1c43786b) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021fc3e871) (leaf 0x12689c))) (.fork (.fork (leaf 0x104151) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15a2ac5288d) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1d21e434829) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23a454869)) (.fork (leaf 0x13a2644a815) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c69897)) (.fork (leaf 0x1fa2043e87b) (leaf 0x123896))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1622a452829) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232462889)) (.fork (leaf 0xf21d432835) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6785f)) (.fork (leaf 0x18e29c47887) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc3)) (.fork (leaf 0x1822c454891) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14a8e4)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1c619c31823) (leaf 0xd212414809))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x106a0b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16a2a452885) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1da1c43682d) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23644c859)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e6f52a6)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd219424829) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d2394648a9)) (.fork (leaf 0x13225449885) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1161fb)) (.fork (leaf 0x15229c52829) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a468871)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3846f8db)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x4c018)) (.fork (leaf 0x1e2304588af) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 58 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14e8ec)) (leaf 0x16e2cc53897)) (.fork (leaf 0xde19c31827) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1622444788d) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1e238468891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xca58d240))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15229c51827) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x400608be1782e058040)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1762744d88b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f438841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc788e1)) (.fork (leaf 0x1622b45282d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2b5)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf61ac3184b) (leaf 0x13a25446885))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1fa2043e86d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x1922a444885) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16e2d459833) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x157ea854e)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1c619c32863) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a23445885) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1da3346288d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10d1f7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfa1c43684d) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1ae2644b817) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1c236464899)) (.fork (leaf 0xfe1dc3785f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1762b45582b) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1528f4)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe21a432849) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ea1b)) (.fork (leaf 0x1131a7) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca33462885)) (.fork (leaf 0x1e21c428831) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4688b1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18a23444885) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023e4708c1)) (.fork (leaf 0x1622bc568a9) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 47 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14d8ea)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xee1a433863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e2384688c9)) (.fork (leaf 0x1f21e43a859) (leaf 0x120810))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1161a5) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1de1c437867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021fc38841) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x158880)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10314b) (leaf 0x2023f47a87d)) (.fork (leaf 0x1622a444829) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1d432835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a444887) (leaf 0x12a824))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x73)) (.fork (leaf 0x1e230458831) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14b8e6)) (leaf 0x16a2944a835)) (.fork (leaf 0xd219431825) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc3a859) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x16a2b452885) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1da1f43682d) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214424811) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1131ab) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x15587a)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21a424829) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16a25449885) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15229c44829) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a865) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12e23c44887) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x10a133) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a625c4a893) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1121d1)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x121812))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021c43786d) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x10e21441803) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1da2b45288d) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x2bd)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21b43584d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225c49817) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1e43b837) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1922a44c889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16a2cc51893) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1546a1540)) (leaf 0x1762dc59833)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x820c416829) (leaf 0x400708de1b034050060)) (.fork (leaf 0x11e23445883) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a23346588d)) (.fork (leaf 0xf21dc33837) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2644b887) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646a899)) (.fork (leaf 0x1fa1f43683d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1508f0)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xe21a433829) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1b635469853)) (.fork (leaf 0xfe1f43d83b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2a453827) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21bc34831) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c23746689d)) (.fork (leaf 0x14624c42883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023f4788e1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 46 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14c868)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xea19431845) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a27446885) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e2384688cf)) (.fork (leaf 0xf21dc34859) (leaf 0xc6585308))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023e474879)) (.fork (leaf 0x15a29442825) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21bc3582f) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021fc3e879) (leaf 0x12681c))) (.fork (.fork (leaf 0x102151) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622b45582d) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15687c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xf21a424829) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0x123816))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce32463847)) (.fork (leaf 0x1ea1f43c875) (leaf 0x11c888))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3e47a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x14e25c47887) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x43)) (.fork (leaf 0x1e22c456831) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x14a864)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ca38c51863)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x105177) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15a2a452825) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1da1c43684d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f23846c859)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1762ac5182b) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1538f6)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21a432829) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ba354698c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1141fb)) (.fork (leaf 0x1d22a4538a5) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3105209411821441004) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x42004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x14e86c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xde19c31847) (leaf 0x620b414825))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1e234464851)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15229c51887) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4981b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43c841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1da2c4568a5) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xde1ac3182b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1fa2043e875) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f46e87d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1942a835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1c62ac528a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1101df)) (.fork (leaf 0x13222442809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7f07e)) (.fork (leaf 0x16e2d459893) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x157ea8290)) (leaf 0x16628c49833)) (.fork (leaf 0x10aa13) (leaf 0x11221404805))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15626c4788b) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16a29451885) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21b43282d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e2644b817) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x152874)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21c434865) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1a626c49883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b634c49853)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb214424845) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a428831) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1e23b474871)) (.fork (leaf 0x11519b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x14a23444885) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023e4788c1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [81, 73, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14d86a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xde1a433863) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea394718a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c234466851)) (.fork (leaf 0x1f21e43a869) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10e1a5) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x20230458841)) (.fork (leaf 0xe21bc3382f) (leaf 0xb0559232))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021fc3c841) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1da2b45588d) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18c7112ae)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1ac3184b) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13225442815) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22c454889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1d432855) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c4f85f)) (.fork (leaf 0x19226444887) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x70060)) (.fork (leaf 0x1e22c454831) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x14b866)) (leaf 0x1ea2d452895)) (.fork (leaf 0xea1a432863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744888d) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc3a869) (leaf 0xc458123c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47a879)) (.fork (leaf 0x1ca2a452885) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xfa1b42682d) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x181efc2a8)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d21e438869) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23c474869)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1aa34c62895)) (.fork (leaf 0x10317b) (leaf 0xd259d244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47d87d)) (.fork (leaf 0x1d22a453889) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1111c5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x108159) (leaf 0x5a034)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14f86e)) (leaf 0x17e2dc53897)) (.fork (leaf 0xce18c23827) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x108133) (leaf 0x1ee39c718c7)) (.fork (leaf 0x340580a012223044010) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1101d1)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16e2a453887) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0x108a0f) (leaf 0x11a884))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1762744d81b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14621c42883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1da2c45682d) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1c43686b) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1e43b857) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19226448889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762d459833) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x156ea6290)) (leaf 0x16e2cc51833)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x5209404805))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x400708de1b836050060)) (.fork (leaf 0x15623c4688b) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1ee1e43b837) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfa1c436865) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13225c43817) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1b235464899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a2ac5182b) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x151872)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21a433829) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625c49883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3585b) (leaf 0xce595242))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ca32462885)) (.fork (leaf 0x1021c436869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x14621441803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f4708c1)) (.fork (leaf 0x1622bc5588f) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1656c3298)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xca18c22825) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2b446885) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f22043c875) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c437867) (leaf 0x119802))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021fc3e841) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x107151) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15787e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde1b435863) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2644a885) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1d22a452889) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d234464889)) (.fork (leaf 0xf21d42a835) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3846f89f)) (.fork (leaf 0x13222443885) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x64048)) (.fork (leaf 0x1e2304588a9) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 51 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x15e6b5294)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1c61ac31823) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a24446885) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108177) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1b43282d) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f236464899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1762ac4582b) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x154878)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21c434849) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23c4748c9)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35469895)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1622a453889) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x10e1c5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a458871)) (.fork (leaf 0x1ba2744681d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x104159) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x16c6d129c)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xee19c31847) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x103133) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a22444788d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e238468851)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10416f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b62744d88b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e438841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023fc788c1)) (.fork (leaf 0x1da2c45688d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2b7)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac3182b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13e2644b893) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646b899)) (.fork (leaf 0x1fa2043e83d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x108175) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x19222442809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762d4598a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x15aeae55a)) (leaf 0x10f1b3)) (.fork (leaf 0x1c61ac32863) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce39471863)) (.fork (leaf 0x15a23445885) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x112a23)) (.fork (leaf 0x15a2a452885) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1c43682d) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1c236464859)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1d62b45588b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x17aeee2a4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21a432829) (leaf 0x19231c24847))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a62cc49883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x122894))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10f1fb)) (.fork (leaf 0x1622a4538a5) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x19a31442845)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11b886))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b468871)) (.fork (leaf 0x1ba2744d895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746689d)) (.fork (leaf 0x18a29444885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 48 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 57 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x168eca29a)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd219c31827) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x11518d) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c234464891)) (.fork (leaf 0x1f22043c869) (leaf 0x120890))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15e2a4538a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x400608be1702c050040)) (.fork (leaf 0xfe1c43784f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13a26c4988b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043f871) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1da2b45582d) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x158900)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61bc35863) (leaf 0x13225444885))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744a885) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1ee35c69897)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d22c454829) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1d42a835) (leaf 0xbc571238))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226444885) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 52 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x161ebc296)) (leaf 0x1ea2d452835)) (.fork (leaf 0xea1b432863) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44888d) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f21e43b875) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23d474879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1131ed)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622b45588d) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1558fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d21c434849) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23a454869)) (.fork (leaf 0x13a2644a885) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10617b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1d22a453829) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1e43a855) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14e23c44887) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5d03a)) (.fork (leaf 0x1e2304588ad) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1706d929e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf21c434867) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a626c4a893) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1151d1)) (.fork (leaf 0xfe1f43d86b) (leaf 0x121892))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2a453827) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19a32462885)) (.fork (leaf 0xe21bc36851) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23746a89d)) (.fork (leaf 0x14622c42883) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023f47c8c1)) (.fork (leaf 0x15a2944682d) (leaf 0x13e6754e8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x2bf)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a32c4584b)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15226444809) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762dc598a3) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91e01482479b72091e6dd82479b46091e6d28247848e093e6ab824f9ae6093e125824f9b3609366c4824d985a362a125cd791b09091e6d282479b46091e6a682479852353a014c245005300a46ae4245848a091e1248d46848b0914123c21f1a6d091610d8245848a349a010c1270041086e093821b84363452093c127048f08746804127824e091e01182478486091e675824799da091e670824799c6091e6698247997e091e65c8247981632ea010c021048f086c123c245048f00a4123c249048f087c123cda1048f35e4123cd85048f367c123cd8b048f3624123cd15048f349c123cd37048f351c123cd5d048f35cc123cd57048f3564123cd4d048f353c123cd45048f34d4123cd25048f344c123cd0b048f3434123c0d1048f1b345eb40298052091e1248d48805300a4123c21f1a7100a61228029805234a2122c21b048b093468c421b8436091610e8d028437049c10dc24b19e1049e0118127848e3352011cccd0047086c66740218042008e6bc8d868043008c010c24d004300a4010c2490043087c010c21d0043091c010cd75004335dc010cd6300433594010c1270043340c010cd19004334a4010cd3900433524010cd5b00433574010cd4f0043351c010cd370043349c010cd1500433404010c021048b3354122cceb048b338c122c69317a9008666680218042333a093c24b024f091c093ccef024f33c4093cce3024f3354093c127199d008e12280238492008e10f80238052008e1268023843a008e1258023848e008e12180239abe008e6b080239a9a008e6a480239a72008e69480239a2e008e68c80239a16008e681802399de008e678802399c2008e66b80238046093e65c8cbe849b0874126c24f1a09087667c821d843a33ea122c249048b09146a542499a7a09260018d3e848b087c122c2451a75087e696821f843e34ba122c029048b0914695402984a600a612780299a3600a668e80299a1600a6682802999f200a60148cfa848b0914124c2531a3d09161248245848a3422124c24d0493092467b424d84a209361268cde84a30954128c2511995095683f8255a0fa32da129c24504a7093c6834245849209161228cf484930934124c24919b90936128824d849a3322128d07d04a341ec65a424f848a093e1258cf2848b0924122c24519b5092612682498492331a126d07b049b41e4659424b848a092e1238cd8848b0924122c2451989092683c8249a0ee32c2123c245048f090c6614245a0ee091683a8cae848741d4121d07319590906824824197da411a005c00b1e7108fe0058f36847b002c79a423b80163cca11ccf3100172f8c79640098012002e631800a846f002411bcc610015001e004800798be002a002c005000f31740034235800a08d662d8006844f0014113cc59000d089600482259862002a001c0050007309400340018002000e611800284470004111cc21000508860008221983e000a10fc001043f3074001421d8002087660b80028437000410dcc13000508665f7821997ca2ffa109cbed04272f8c5fe420f97ca083e5f78bfa84032f8c100cbed17f107ee534800a83f3299c00541f7947e002a0faca3d001507ce51c800a83e328cc00541ef9462002a0efca2f0015076e510800a83ab002c0eaca170011074e00581d3942a00220e7c00b039f284c00441cb9356001a0e4c9a9000d071e4d280068383268c00341bb9342001a0dcc99f000d06de4ce8006836b266c00341b392de001a0d8c96d000d06be4b58006834f25a400341a392ce001a0cfc957000d063e003818f929600120c6c007031b2524002418b800e062e4a380048307001c0c1c945000905fe003817f928600120bec00702fb2504002417b9232000a0bcc7c7000505de37c800a82eb1bdc005416b8dea002a0b1c6f100150556376800282a71bac001414d8dd2000a0a5c64f000d052632680068287192c00341418c92001a09fc645000d04de3218006826b18f400341318c6e000a096c605000504a62f28002824f1774001412588f20022091c477001104862398008823f11c4004411d88da002208dc46b001104662348008822f119c004411588760022087c4390011043621b8008820b10d4004410388660022080c431001103fe217800881fb10b400440fb8856002207cc4250011039e210800881c3107c00440df883a002206ec4190011036600480d9882e002a06bc00901af105400540d580120356209800a81a70024069c4110015032e00480cb881e002a064c0090193103400540c787d60012054c3e90009029e1f3800481430f8c002409f87c2001204ec3dd000902661e68004812f0f240024095878e0012049c3c5000902461e18004811f0efc002408d876a0012045c38b000102261c38000810f07e4000408583ee0002041c12900110206093800880ff0494004407d82460022037c121001101b608f800880d70474004406782360022032c1190011018e08b800880bf040c000405d81fe000202dc0fd0001016607d800080af02640024055812e0012029c095000901460498004809f02440024043811e001201ec08b000900ee04380008073000401cc081000500de000803780fe000a01ac05b000100ce02a80008063014c000402980a20002010c03b0001007e01c8000803700dc0004011806a0002006c0310001) (ReplayFast.packedGroup 6 0xe9e082821283f30e9c0fccbf303f32e9c0fccae103f32f740fccaf703f307e41d8cb33076329441d5c21117b107e65f981f9974e07e657081f997ba07e657b81f983f20eae5258b3283f3001c0fccbf303f32e9c0fccae103f32f740fccaf703f32ccc0fcca5303f3293c0fcca5103f307e41d5cbe707572f641d5c04d07572f641d5cbeb075706441d5c1930757018c1d5c1050757084c1d5c1170757133c1d5c39507570e7c1d5cbe90757270450041f997d607e652981f9949e07e626b81f989a207e65f381f998ae07e61cf81f997d207e64e08a0083bf0b6c0efc2d503bf0b640efc3a703bf2fcc0efcba703bf2b840efcbdd03bf2bdc0efc3b103bf082c0efc1df03f32f640fcc3b503f3319c0fcca5903f30eac0fccb3503f32e840fcc1f9076f2ab41dbc4d7076f13441dbcbeb076f315c1dbcbe9076f27045c443b597e60ed65ee83b595ee0ed65d383b595c22cca19dca990677124c5f441df88b2077e1db81df97e6077e1dd81df966e077e19d81df8432077e5d381df95c2077e5ee81df95ee077e0ef83b587820ed609e83b596660ed652283b5948e0ed65f383b5809a06420efcbf303bf2e9c0efcae103bf2f740efcaf703bf2ccc0efc1df076b07c41dac3b517350f0657083c190460f063368bd4875b04741d6c12109ad0cee5f9833b974e0cee570833b97ba0cee57b833b86760eb63f883ad875a0f0642883c182c60f061e083c583320f160c983c5980e0f165e983c5905e0f163338bd48783119459943bb876e0eee5f983bb974e0eee57083bb97ba0eee57b83bb97420eee1dd83c197d20f061e083c584320f1619d83c58fe20f161d683c590a20f160b183c5878a0f1e2328b32878b06641e2c193078b301c1e2cbd3078b20bc1e2c66717a90f0e62b83c389120f0e12584d087832a941e0cab1078311641dfc4d7077f315c26843bb974e0eee5ee83bb95ee0eee1dd83bf90a20efe3f883bf84320efe55283bf95620efe22c83bf89ae0efe54c83bf891e0db21ddcbdd07772b841ddc1f3077708641ddc7f10777058c41543b9826a083a1dbcbf3076f2e9c1dbcbdd076f2bdc1dbcb35076f2e841dbcaa3076f07e41dbcaad076f11641dbc4d7076f123c1b643b597ba0ed642883b590960ed63f983b3835e083a1d8cbf307632e9c1d8cae107632f741d8caf716590ebe4ea820e875b2f741d6c7f1075b1d1442843ab86760eae5238218875302941d4c13d10450e9e5f983a7974e0e9e57083a797ba0e9e57b83a78b6e2cb21d2c33b07471cf410c43a1966e2e7a1cbca47072f294410c438d891e0e2e10284ce87132fac1c4c9d5071326cc503438792622faa1c2caff070b2be41c2cbdd070b14345f94375924a2fa21b9c45906e7116c1b9cbd906e317f43b9436f8e3e0dbe383821886db2b845c2436b94062faa1b4c71106d31c0410c415182a207821b1c54506c72d245f9436183d20d760d0835d8352084a1adcbdf06b72d0c1adc6c510e10d465eb8351938e0d464e0835181e20d3e03c8be8869b2f541a6c67b069b195c35043498b3e2fca1a3c799068f06941a3c219068f08dc109404d97aa0136023804d809a0d1e5e983458cce1a6a1a1c59d17e50cee5ee833b8e620cee3f88850866b24b419ac259066b0f3c5f3433397b60cce38a83338cce208a194c8ad17c10c864568be086332fc418ccb2d06333274595430386b62f9a17ccbe105f3084418942f5a0e24202000c0011f610bc60008fae85df00047d64223844639c2176c2231cdd0b5e1118e6c85a3088c73542cf844639a2010c0211bf9093e1278de8859b093c6f342c5849e3792161c24f1bc50b061278de0848f091c6e442bf848e371a15cc2471b890ade1238dc2856b091c6e04029805236da156c0291b6909161228d98854309146cb421b843635ba14ec21b1ad9094e1298d528537094c6a842498492350a14cc2491a81087e10f8d32852f087c6984127824e348a03dc07b1a210a4e03d8d0e843b087467f428f843a33f2011c02319a50a360118cd08487090c660428b848632fa144d07319550a1e5f288d0850b2fbc406419f833e0a164d7820e84f72fac13dca0104f7280c13dc19f04f7325c107427597a609d601282759802009a139c8b517c109c62f782718bfe00be0178bd284db1fbc136c26904d713f45ee423397be08ce2a18233834208ce11982a684d31fbc134c7fb04cf09fc5ee426597b6098e386882284c32f6c130c2dd04c30b64130cbdd04c32f7c130c7ef1051066e0cd8bd884bf2fc412ecae1164d096e39a825b8e86086212ccbe704b3249c12cc93704b32fa412cc31d06a5095e4e28b7c84ab2ce45c0425184060782125c4a5049712b410940019f4e00060008fa88447398c111c2231cc900a612280299b3a00a6014824a848b086c122c24504a100a61228029805235ca10dc2530437086c6aa4245843609161228d5884a73534129cd4f014b0294129cbd704a719945ea40a5814a094e5e982538cd62f52128cd7104a335e46c1421b843609461248d448437086c128c21f1a69086e093821b84363492093c07b024f049c689407b9a1601ee686807780f601de5eb80778c4a01de03b8bd28043093c010c0211bd5093e6ee824f844a377a010c021049f37346ed4021848e00860108dca848f36f4123c2211b7d00860108247848a)) (q (ReplayFast.packedGroup 6 0x167622785228b2b1c343b940978a46119204acbdd012b025c04ac09504ed139627283728b27213c5ee430f861e2f822b8cbdf0ae321e42b84591800a083a116c7f5045b08b45ee4589a0a2162627f90528aff2f4c2bcc1330af3053c20a4577905a2f6a2bad06920d515ce27e85388ae31fbc209446188c22f6a2b5d0510ad70e1482942a7854e2f7a2b4c15b0ad3055c5fa433d867a2fd22b0c8290ac320ac2b0c0a50ac331e41e2416d82ba05b60b682128abf125c109455d9ac615763458d6481f7134c07dc0fb099d156e6ff855b8e7e38022a6c73b17ed117e2a681e888b7116c22fc45f0ab72fc42adca6317cd0d565f4835592260d566458910860729645ec421d86aa0876604830280f7087403d455997422fca1a0cf3b0683233c79e43399e9e0ce67a8833986720d061a08bf48aaf19ec2abc689041d15560f18555988207aa106cba317e5081e1068207840e2f822a9cb9d17e5146634e8bd485d30ba428c455197d615465e7854f925a28021c1cbe907070df41c1cc0f0705153660681e48a972f6c2a5cae10a0d15263f185498fbe0c4a2a3c85117b9114638a84508a8b01c42a2c13303c114ce4f18a048a5b2f64296c5fd0a5b29843b9437388ae0dce1b98be68a5302cc294c0bd0401149e5f88527870a2cb2292cbdd0a4b21e4428452382ca148e0ac82128a3f08b4416451b91e6146e47d8bf685d30ba428dc88117bd0bae34d82eb809a0bae3008be685cb0b94175c2eb0a372f8428cc88917b903b603c80ec8a2f2ce428bcba706d903165e280c595162df2061c0c3018b0314100451397d62802288c87f1165143e5ef850f85760a92279c4f30a1f2c1c5ee450d97ae143603980ee84ff2f7413fc22d04fd142e493850b926e0de61bc8be88a132f4c284c02b0a130d64284c07d0a130454109450784c62f6a1a8c9c506a105ce0b982128a0b1b845eb450197aa14062fe869a89ef137427bc32507c910b603b842d80e210b603a842d885a2fa227acb3b09eb15445f9437b86f62fa201ec03d09eb302401744f3870a13ce2838bf0807b2f4c01ec03d09e7014c01340f781ee2f5a278c6a517a913be5ee84ef84fa13be3fd84ef845a2f7a276cb2717e109f613e8bdc89d7221c275c87f09d72f74275cbdf09d708b413e44e994be13a652c84e78a662fc2272c70d17b1138e3f784e38fea13861528bde84a304e412844cd8fbe13363f384cd8fda13365ec84cb82720782264cbe909930cac1bc4401880213261fe84c997d6132650084c9924e2fa2263c5ef0ee5131609c84c380e210c2260c31d06f112fe5f984bf85ba12fe27e8342897b2f5c25ec6dd097b31d436d44bb83c212ee0f584bb80da12ee08e821289732fc425cca57164d12de0768bd6896b12440f044ad832212b609d83b089572f74255c7ef0957225442844a985ba12a616a84a985be12a65f984a997be12a659c8ba086a70d4c5f344a597ae129636e84a598fe1b82251c2af09470b6418b44a1954a12865518218893b2fac24eca01093b280c24ec9bf093b27741074495911e125639b885489270abc249c2d906250e8e39883a288f324b423cc931099d11de5f08477979e11d63ef88ac88e72fac239ca0108e7326c504419397b2064e22c819288e32f4c238c62308e322fc2e8446f872a133a236c13d08db1c645ec446b97ba11ae5ef846b8fde11ae1d2846b8f1621ca234c20b08d3123c234c5b5099d119e172846785b2119e20984678fde2f7a232c19317b1118609c8461827a11865e984518cde208a21ec41509ad10ee097843b828a105221ccbeb0873247c21cc9db14110e965ee83a5874a214206fcbd901bf064c06fc0df0873110c109443795d2208a21acbf1086b2b8421acbbd164d10ce33784338e2a20b2218c2c90863082c217c48f03c110b65eb842d93861b62213c4271fa910ae2138fd6884b1094810442997ae10a64d984298d721b6a213cfcf084f08d47e84425a036109611b901c87971e2c1e5427997ba09e616e827888470b74211cbdd08470b74211c2d908470b94211cbdf08471fbc42743e987d23fa2210c3e91fd5107e81d841f896640f213cc4fd04f11076103841d8fce066a20dcbe1083716e420dc20b062510661058312882f001c2144415894e105624f8212882721c45ef428185022f72208c2270823137c1de4195832a2f62062c6bb018b03145ef440f97ae103e4e286da881b22b45f0440b8fae102e3f0819a880f1364203cc3b09a5100e5f3840388ba100e1ca835986b22f9a1fdc92514010d5e1ab8be686330c641fdcb2707f707bc1fdca4b04310fd65f983f5811e0fd6048859c84bb2fc412ecbbf04b90fbe39f83ef82e22f721f6c00707db126421443eb93620fae4de820e87d33f8c1f4c0051fc90f9e5788bda868f1e4c1a343e588a210a21f1c2dd062d046608c83e3824607a21f0cb2d17e10f7e4f0820e87bb26dc1eec9cb041d0f6e5ec83db825e0f6e0ac819a840f081c1edc7e917b10f5e5ed83d795c220a21e9c1b307a71a241e9c1af07a72f741e9c2dd079b2e7c5f943cb8f0608621e4cbdb07931fbc41543c7814a0f1e33383c78cc20f1607683c180e22f4a1ddcb2b0777328c59343b78fde20aa1dac069076b01845fa41f997622cb20efc2d903bf0b540efc1f903bd0ec65ec83b183220ec60c983b180c6) (ReplayFast.packedGroup 6 0xb6e80885c485af0b5c31942d185a20ffa16bc2d708410b4616883e885af0b5c7f042d185a23f7a16bc2d708550b46168842685af3f0c31a42d19f82171a167c63b0c5d0b0631e8636856b18fc31c429b8c9a192a14cc64f05b5088e1118630852f0bb4323429385ae1922147c2d10cc90a3616785c884a7373c16042499b4e0ad2093c12704a5087e10f829a824f049c124421f851a0a62093c127043d0a3614b828d9a420a36149828d99ca0a3a144c28d05130a2465e44f589ea16fa2b0c56117b51bfe45c8312895b12b45ec42eb85d62f5224ec3890939037e06f819a88372f1c20d431986322fc2312c62517b1183e386860e8dfb19845ed434f95160d3a27bc00709ed1bee2888be088a311445ed44eb85d213aa219c43317b5124e2498be087cb001c1f246f9915a2f82315c0770c550ede1db8bda83f307e45f84259925a0962154c2a917bd0a8e1518bde853f0a7c5ef427784ee2f722ccc59917e51bde43a8bde8deb22cc5f046f390da2f7a378c86f17bd0dfe1bf8be88a6314c45f846ef97362fca36ec6dd17ad00ae0158bd2804f009c5e9419983322f620cbc19717b106460c88bd88ddb212c5ee46eb96522fc2374c87317bd1b9e4138bda8dcb214c5ee46e190a22f7236fc84d17b91b6e4158bda8db320a45ed46d794122faa36aca0517d51b465058bea8d9f281c5f546cd801229ea328c0030ca108864768be6820f0884083459b8b362fca2cbc59717e51b2e48b8be88d9323c45f346c7800e28b2186c30d17c10c5618a8be086270c4c5f046c38ef62f6229dc53b17e114d629a8bf08a7314e45f843bb87762fc2185c30b17c10c461888be08d6f1dd45ec46b58efa2f62357c77317b11ab63bb8bd88d571b6c5eb46a98db22f5a078c0f117ad1a6e34d8bd48d471a8c5ea46a7904a2f6a1dec82317b503ce0798bd681eb03d45eb437d86fa2fa2113c22707790e061c08be881df03bc5eb46a594022faa350c6a117a900b60168bd2804b00945e9469f91d62f9a34ec8e917cd1a665eb8699938a1b721a3c1ad068d1a5e1058697891607820bacbdf02eb05d434bc17710e51a564598be08d1717cc5ea4687921e2fa21b1c4f506c70d8c5ef4685977a1a165708b7c8d032954340ca49043119e6113895e81430b54050c2dd01432f7c050cb3917e5027604e80a181420e0a33bcaa70cef2aa45fb467197e219c62d5867189fa14da279cbd909e70e8c3bd4385870a13ca0aec73f02bb05745ec466b97b219ae22c819084cb2f6c132c66104c919a63f784ee8047008c67345c98b9239e2332c5c91cf519667688ed48cab3b4476b464f9df23bf2326cef91dfd0b6e16d8f0c8c970b6c78746498b9239f2323c5c91cfd19167688ed88c873b4476d46419da23b7231fcef91e0118f677c8f028c773be4782463985b63c4231bc2db1e25171e2e38fca8c6b171c7e643ff87fe3fca319c3ff1fe917162e290188b87170c81445c18b8240c2318c5c91d0118be16d8f148b7b16f48304029805237ea2c4c589209d15ae2b590548043008470a46278fbe189e3f084ce86e30dc45ec4625888e18960b2819889ff2f6c27fc13709ff208c27fc675041d0e1627f8385870a2fc230fcbf11659186e03b861b80f2186e038861b97d2186e5e9861b917e186e4e0890e869f2a341a7ca89069f0d3c0f0461980e212ea30bc0790c2f126c0f042a58a520a92309c7150c271c34309cbd30c2701c40a845378a6e2fc2308c7250c231c2c10c460f8e32183e38a860f878210c2306cbd90c1b2964306c7e70ee504de5ed8137905604de09b88228c1726e42ab46098bf218262f48bf68c0f11445ed41f383e60862302c2dd17e5180e52c860394ca133a2fdcbdb0bf71fcc2fdc6571059078e38a81e38e1a078e38c81e397a6078e03881e28bef0e8c3be45e795da208a2f2cbdb0bcb20b42f2c4330bcb1c342f2c15117a5178e3f8882c8bc32fcc2f0c54317bd098e1318bda8bbf04fc2efc1410825177649385dd97d21776039850a8bb71fbc416450b924e142e28585d9863a2fa22ebc6b10baf1ae410745d58fd617563f3831285bf0b7c2eac8a117b9174e5f885d388c614c22e8c9c10ba32eac5c045cf97b2173e5ed85cf8792173e3bd85cf95da0e8a2e5c69d17a90ab65ea82ad8d360ab628c82ad8cc6155a145c92b0517249c234424f827e083a123c0c10401090e6bc8d8080430084014c24f005300a4121cdcd1bb1008e01182438486091e14482479952091e65382478516091e65c8247980a32ea014c247005300a4156c2a1055b362c156cd89055b0ab42e5cda30b9730b46d245c99ce617261038e7485b7172416dcbdf05b7172c16dcbe105b73c2416dc2db1e0d17262e485cf97e6173e78485cf91363c1a2e5cf090b970ba478345c99e1217261728f068b8f3f142e3c2271f8d0ffe1ff85c797d2171e5f585c793823fba1ffc5c707ff2f5c1ffcfef07ff0ffc7f645c79fde171e4e88fec8b8b404c2e2c0072029170e81285c388b6408a2e0d02b0b83002481645bda0ba16f682f85bd8b7a16fe5a28bde8b7b417c2dec4f520b91626825858987ce41322b5d0510ad7414c2b5c56b09e713cc5f9456b8ad616262c48bf08b77084c2ddc4150b77110c26845b9882a0d22296cbd90a5b1f5c29645a182d216860b08bf48b3f3cec2cfc8c11e79))) (q (q (ReplayFast.packedGroup 6 0x1a1e5f48687924a1a1a3d9c9c717d51ebe11a820e8f57117423747a996722e123d2cff70f4b27a47fc411b82360e023cec1730799030e06184e0862b2f8418ac3150f3b310c188474995061d26549821885bf0b7c5f947458e921d123cdc8c90d391e4e3c9820e8767071c1d947458e8a0862343c8bf0d0d1e5e4e78be88f2705cc3c9caf507991e465f58791924a1a923c7c66f17a51e1e03c81e08f0b02845c1477d97e61dee16c8bde8ef32fac2a747658dd61d960d386ce8d7b2e2c36746b38d7a1ace359820e8cbb1d945f043c58cba0f123bbca7d0eef2a141d1477589222fa23b7c76f17c11dce79d8773863e3cf20d5ce33035706ac718476f84161dbe2d683128ecb082c3b2c5ad061d1d7e18e875f80ea00923accb3f0eb32a045c245d197b617463f885d18e061b6a2a6c7370a9909fe2e88be884d309a413fc27f17bd0f1e1e387558cc22f5a224c13b089304ac224c5230893112423247538f321d4e3c982188e9f082c3a7c5b5062d11b62368bda8e9b17bc3a6c5fd0e9b2f4c3a6c72517cd087610e8be68e4b2fa4392c3950e491d2e573874b93761d2e46586788e8f2fac3a3c17306791d065f5874192461a9239ccbeb0e7305cc36747358bfe1a6a399cbeb0e670cf4399c9250e5f06bc13d44eb89de13ae275872f85ca2fca2cecbeb0b3b15842e0456797ce159e1ca8352812f301c04bc145012d102e3f0840b8fae102e20585678b3a06422b1c5670ac7158c26b472d80921cb62f784648e5711745f34729860e0c821e0c6610783199c1e0c3c117ad1c8667087218092338a1f7ce8307df08b4742424ba07a092e125903a867b1c845f541679c02059e0b38dfe827b04f419ec139067b0ef419ec66717a50cde19b833c875f199c1d7c5f10d3505ce4ee83ae815b1a84055c0ad015702ac100409587de05ca042c08b010b2f74042c0b7010b14a4042c095010b0214394c16f17e91c9e08082128e4b2fa4392c075098102fe6c580bf817e362219fcf51067f0cfc7a747218d9e1c86648836a898313045f443b3827e0eca38dc16b0b411c2603b87088b4329142d0ca4f043115a621f85698896084a22ac4ed08ab07bc1f0409981320a02224c455089311241094553865a105a250c325082d05a6250855282c315a40b0c5a1042501a603481618ad20586109816182d205860b083b48e0b2f7c382c3630e0b1784382471980621c660078bf48e27080c18b471197be1c461a386e88e1f3dfc387c8f91ef919667b086599eba196632a86588e171a2c5ee46599eea19667b886599f1619667c386598c86196632086599f7619667dc86598cb21c2e323870ba0120b5a308c61117a5178643c85e1910e1782345c68b17b11c263df81e08e0f222c383c87b0bc11c163f786e88e03040c109468b8a460662051c04717a5012602480a38d162f4a04dc09b0147028c100469188ba06422e2cbe10b8b16d418545c186d617060d3827a8ac311e4215c39f17cd109e1d6842788fe07a2212cf411ea50a667a08f5884730a6411c44219d4617121ffcea30b8101ee03d8e88858710ac744429d9c3a38da129ce1d1c7909266f98e04824f0924129407b80f6049e2138127824e1092121c56117ad049e210812787fe049e161812784860a72011c023024d087e011821e8437008c10d45bd804616f203dc02300f5109e0118426884b008c2124421804610821ffc02307fd0b0e01182c2853b008c14e42438046090a28acb51101d0f6628a83d88ccb2d3455c4245969a1a4210dc21b048916f610d8d92843f087c2de4127824e363a2dec1271b29090e093824285b716f48324241a07e090216bc2db20710b4616b82d08cb30b5c80040019f220002322cf910c8919567c786448c9f3d947bc46359eca3dea005c00b1e950b3e31a82ce8c7b18d431e46338c6618f2326ce991d65192e74c8eb48447391c11145bf9c92088a15fce490b7d00860108e2e8573008471642a185420afa122c2450571049e0938d7e8c93419c835428999760a22176ccbb05d90b4616890028c8f0b447fe4127824e35a210dc127043516f682d85bc8483411412042dba0160b6a16bcfbd05ad00067d280008c8b3e8c00042f19f420bc2321cf9f05e10bbe7ce82ee8c833e6c177400b9e52002a11fcf27047d08f6792823c8c7f3c8c11e423b9e4208ea11ccf1d04710b3e77b82ce8c7b3bd416742c19de60b0231dcef105810ad677782b48c733bb415a429b9dd60a6a31bcee905350a6677282988c6b3b3c32046339d9a1902318cecb0c8518be76486428b933b1c32245c79d8a19122e2cec30ca9170e76086548b833af432c42239cbe088a2dfce6104450a5e72e82968b13396c14b42939cb20a4a2b5ce5705250a3e72a828e851b394c147407b80f60a32215ce4f051901ee728807b80f638d2213ce3900f701ec70d44259c3e01ee03d8e028843381c03dc07b1be10ffe03d8df4859b375c16642c59baa0b12161c3ff0585094e6e882c280f701ec12943ff80f6374a15fcdb3057d0ae66d882be856f36b415c429d853a0ada124cda9056d01ee03d8248853b36ac03dc07b1b19090e03d8d908437086c121421f853a090a03dcd7d00f7087c6b34023804601ea17ad06d05e90fa683782f48513329c14442ed99520a22120c56b048309042c442db8b820b6e2e182db884a) (ReplayFast.packedGroup 6 0xc5a45fcbd5117f2f6c45fc5fd117f0b1c45fcbd7117f198434d4671891a2fa22c8c67117e502ae34680ab8b2202aa45dcbf11177298427648b789f222de28188b797e622de4438bdc916b2f7c459c879116721fc459cbdd116313f45f9455f8906157a457c489115f112c26748ad8cbe2f5a408c4d11023133c408c489082904d65ed8134827f04fc354473380ea2f4a09fc13f0a09140625a850183ca1406032880e826b140409acbf1026b0c1409ac309026b0c1c09acbd5026b17f409ac519026b1a6c09ac345026b04d4399c6610e672fac399c73310231dcc408cbd310232f5c408cbe910231244408c6131023204423c4501860a14061848501860e14065ea85018bfa140653085018a0222b628c88ad826a22b65f588ad8e6622b63b988ad97d222b65ed88ad868a22b633088ad97a622b65eb88ad892222b630988ad88f222b612e8811902222b63eb837290d30cec26746ab87ba1aaa397c1350e5d1dce09a877397d61dce496872f8e5e0daa390c92d0b8119660ce83a780da0e9a295c45b0a5714ac27644c7898e2f622dfc7d70b7f11645ec411d83d6047608e81e0875f0ebc5ea422390d2088e7ed865883773f6c0ddc869037500860108222859b00842df42bf80420afa011c7210045087e390821e8437086c16645bd8e4216f2168cfdb05a109263b9824885af21a416b46479fb6191a03dc72100f71dcc03d48a18ee637da44fc7731bf100a60148e128623077c188411d823a227e03f8212913b012c357489b808a2fd244cc06b0059225e57083bc82eb0b7c0bac3a302eb05d45ee413f827e225e0dc820e901f203c267489597d22256311868687f72fac1fdc9c107f51c8e5458723951a07820a3c723028f051c5e948938cc21b62448cbd71123175c36e488f97d6223e49286d68d232f64348c0470d21223603a82508f130b7c3c4c2dd0f1302843c4c3d30f132ea45f947818f121e063c08bf6911701cc445c3fd096d222622d888995aa20b2440c3eb0e711e6e5f3879b8bea1e6a1d3c121074d21f620a883a90ef1c340a846f397aa1bce32f88768de32f7c378c6f10de7321437948778bde1a6a43ac07710eb18a40f0472b924a1cae395828a90e7129c439c44309ad21c62ab8871841e21c657e842290df2f54437c13910df2f6c437c3af17a521b67bf886d91fa3df2250cbf309431664250c59b094303f4250c53f0425113622684a0868b2f541a2c5ef068921ae095886b8276084a428c8bb0cf11dd62d98775891a1dd6108875588b2133a1bac3fd06eb0dd45f545d397e2174e2e9875587a22142392c2cb0e4b1d545ed42b997ae0ae65f582b9938a0ae636e82a187661b3a126c7750e49008601480218572008670c80219c2e0086010824d9bfe093661b8e0084371c8410dc21b049b3694126cda3049b093415047ff9f261ffe3ff8f9490d340d4434c33b206500a601487739bda1dce2368dee8e432f54390cce30e433384390c7210ee717fc5ec40219c220082150c5bd05410d9e3b9836786ce2f9a433c5fd0d351b065ec86c1869e1b063bb86c188da1ab2060c0c10d831b04433c20110cf08d41f5486590fe22e2430caf50dd5217e629853890b72fa442dc3fd10a70e54424c84917d121461e78200909f3cec427c3271e7921365f3884d8bfe21362f7884d8ace213618e8bd2854b0a945ef484b81422f72424c0730981211e1cf86a4908b21e445c45b98b722fca021c04304f9210e2ff88438bde21065e98841863a009241fc25b0d8520f607d883d8f9a134a41dc4d31077314426b483788ae201a416c561099d052e56f8b328287050c0a5c14b082520ae7da882b92563eca413c82717bd20a603c81ec904f0f2c37448258e8a1b82411c10104cd0da61ca836997ce0da63e7836994920da2410c3fd17d10b7e17282de903b116c40e40ed87fa03b240fc50304cd2076301856197d615862b086a490331fe436c4817834e108a3f5c4530fd519de2428677835207922acc6770ab1204e23f82128f9f2f643e7c7cf0d85204622f8811924a20461c3881188f220465f4881181f6204626988118896204603a88118242204625a88118266084a407c0fb101f134c407c44b0f9920365eb880d8c42203633786a88e4f133c393c4d10e4f122c393c47f0e4d202e3f783a488332f8420cc5b70831202658b86e0900f0e54403c491099d11be22b846e82eb02840bac2d502e920167da8805870e3eca3bdc4ab0ef5200e7a88803989e3d3a400cf3b10030cbc79e46bb8e0615da303cbdb0c0f2b8430344a99b1612a635d8d8883e73a34753417583e605d60ba84a9895220060fa82188fff3dfc3ffcc551ef91ff60b986d48fdb2f4c3f6c07503c10d9e79d836791923cf21afcf7f06bf3df41afc36706bf0d7c5fa47eb888e084a2fbc5f717b11fa652187e9949a08623f2ce010fcb096c6ff47e3865e1b223f0c2dd17b91f7629480f08fb308d429447d597c21f562db87d584160c2a3e9cbd90fa713cc3e9c3a30f9f31f435a47cd8242084a079c0f701e7306c07947cb888a084a3e4cbd90f931ad43e4c6af0f9329341d147c78f661f1e4e087c7938a1f1e0768be88f8b0fcc3e2c3f904011ef659f87bd966a1df20f9c17503e51ee603b86a8837706ec3dcc9d90f733dfc3dccff70cb10d967bf836586ca3df23dacb391705)) (q (ReplayFast.packedGroup 6 0x2a5c0a3cbe9028f0e6c0a3c147075f16b41d7cbf3075f0ebc30fcb7508e50ebe1d7861f97ba187e0a3861f8b6e187e5f5861f97e2187e5de861f8b5a187e5f9861f95ee187a0a3c3af028f2f740a3ca8b028f2fac0a3c8d5028f2f640a3c211028f2a6c0a3c4d7028f051c3cecb690f3b2f1c3cecbbd0f3b2eac3cecb590f3b2fc43cecbf30f3b2f6c3cec79d0f4f2f5c3d3c7a70fe32f4c3f8c43b0fe319ac3f8c04911991e9e5ed87a78e3a1e9e33783bc8f3b2f6c3cecbd90f3b08443cec1b10f3b0b7c3cec2d90f3b2f7c3cec7ef0f4d0d9e400836786ce2f4a16bd00905ad051e1d7814797ba051e54b814797d2051e1ca814797ce051e1cd81479506051e0a3879d8f3a1fc65ba86a48f3b2fc43cec4ed0f3b29143cecbdb0f3b0dbc3f846058cd6181607c83b087b32fcc1eccb390f39051e5458147952e051e5f481478736051e5ec8147872a051e5f3814791aa051e352814796ea051e54d81478422051e26b8146875f2a5c1d7cbe9075f2fac1d7c39b075f0ebc1eccbd707b327141ecc6a507b32a2c1eccbeb07b30ebc1eccbd707b327141ecca9b07b323541eccbd907b308441ecc8dd07b316dc1ecc4d707b32eac1eccbf307b32f6c1ecc80d07b32f4c1ecc43b07b306441ecc0491199044e1ec8112875f23741d7c5b7075f2f641d7cbeb075f08441d7c3af0c0b2f1c302cbab0c0b18140d843af952e0ebe5f483af87360ebe1d788e196ea1a92463c2b1118d1e9e37487a78f4e1b6a1d7ca9b075f2a2c1d7c8d5075f2f641d7c211075f23741d7c5b7075f135c1d7ca97075f2fa41d7c395075f2f9c1d7c39b028f2f6c0a3cbeb028f2f640a3c211028f1a940a3c36b028f26f40a3c3af028f2f4c0a3c72f028f01240a3c66b028f051c470c43b11c304dc46fc17317e51cbe34d872f8e5e146246eca9711bb2fa446ec39b11bb2fc446ec8dd11bf2a5c46fcbe911bf2fac46fc39511bf2f9c46fcbf111bf2ef446fc39b11bf2a0c46fcbdb11bf097c46fca4511bf0f8446fc36f11bf0ef446fc1370b8123765f588dd977a23765ba86a491b72fac46dc9c50d492366195820087df3a0c1f7ce8507df0fbc46cc7fb17bd1fc65ed87f197e21fc627687f18b421fc63f886da91ab2f6446ac45911ab116c46aca9711ab2fa446acbeb11ab2fc446acbbd11ab0e6c46ac6a511ab2dd4276475584221d562db875491a70fac5c048d18a0614e2338c9250ce1233e16e88cb97562fca39dc4590a611cde59b8bf28a371cdc28dc73b0a37146c1d147d98fb2083a41ac2c70c25107e821841f883e0902363ca550d8f2bb436347a397ba1e8e3f786e48e9302546ff40fb97b603ee5f580fb852203ee2db80fb841603ea148cbf10523298421a40fb97d603ee49280fb97d203ee24880fa844302840d8c313036330bc18640fb858e03ee1c380fb97b603ee5f580fb925a03ee49280fb97d203ee5ea80fb88f203ee22d80fb886a03ee22c80fb81f606c609a81b18bfa06c630981b186e606c60d8822180f20886280822184420a4628c82918f460a463dd829191960a465ed82918cae0a46336829185be0a46148874993fe1d265d58749906a1d265f987498db61d2616c874996ae1ba2148c2df052305d4148c9b105230fac148c5570523212c1e94175970205d65be81758f7a05d6576817484432f54110c5fd0d3503ee5ea80fb8bfa03ee5ed80fb97d603ee46680fb924a03ee5f480fb8c1e03ee1ba80fb859603ee09a80fb919e03ee05280fb8cda03ee33380fb8cae03ee5e980fb911603ee28680fb8b9603ee07d82218b6a0886165822184160c4a0d8c6b503631ab40d8c2170363116c23c40fb924a03ee5f480fb86ea03ee49680fb891a03ee1c380fb80e603ee1bc80fb865e03ee19680fb870603ee26080fb8b6a03ee16580fb97b603ee17b80fb85be03ee23c80fb89a603ee07d81b188b606c608f81b1842606c621a81b1844206c611281b18a8a06c63ba81b183620a46356829187d60a46107829183ee0a463a48291906a0a4636d829186b60a4657882918522161241ac815106b20d4468cbdd11a30b74468c0a111a32fcc468cbab1711233e5ea88cf8bfa1a6a466cbd5119b198434d48cb8d5e232e10b8312919319f405548c785aa0c5a460cbdf11831fbc1ad4135826a23065e38bea917f13ec27344a396d2128e3a484a382ee1b6a09acbd5026b17f409ac13509472f6c251c8bf0947128c460c8bb118322e4460c5b711830b7c460c20b062d22fe45f8bd489472f6c251cbd5094717f4251c4a3117f0b1c45fcbd7117f198434d44a38fce128e45384a3840e128e45f84a397b6128e09a84a397aa128e1c384a38bfa128e45d84a38b6e128e18b84a39192128e46384a38d36128e05284a38cc2128e33684a3878e128e1e084a39182128e07b84a38f66128e5be84a39702128e57684a3902a128e3de84a38142128e0ba84a397ba128e37284a38aae128e59b84a386b6128e2518bf291932f54464c5fd11932f5c464c6610d35231e2db88c78676231e26788c788b2231e22d88c78c26231e35688c7918e23265f488c980f21402463ca81118f2a440ba48c587461ab2461c5451187203c0f248c18cc223061e388c186ea2f5a45fcbdb117f22fc45dcbf111772b8445d48bf826a22fe3eb88bf917222fe45f88c18b6e230616f88c18416) (q (ReplayFast.packedGroup 6 0x23be32d88ef8aee23be3fc88ef829223be5ef88ef857612922cfc3670b3f167c5f448ed840a23b609588ed827623b60eb843c91d7198435448e994c223a65f388e9872a23a61cf88e997d623a65f488e593861a92471cb431711189e49686279832189e1a7861a842f133c10bc627042d23861f388e18ada238627a8b84842f085c5f0480587ce201627a8805900a23863e088e18a3a0f8246ecbe111bb21e437a48d597e2235653084ec9093116c424ca5710d120161c2880589ea20165c687c090032f64400c203100304f40c847cf97aa1f3e2fe88cc855b17f415647c197e61f0617283428f4f2f843d3c8870de91e764e18be88f370fac5be478d840e1e3610883208b2f2fcc2cbc3430b2f31ac2cb46e58f1a133a1dcc25b07730ee4372478d98d613523bfc36d0eff06dc5be473b89fa0d22323cc0700590ebe1d78bd68bff0fd4294442588b610962df84ec880f127c203c47d080d0bc67b382f190061092177cf8905df0bc4177c2ef0bfd187e5ee861f8e8a11d213ac4f50b7101565ee80558aae1b7a022cbd3008b09d4022c025008b009c022c04500ab00c45fa404380aa010a2ffc41f0bff20142ffcfb9013d04de09b8bda848f02d41234137877a04de09b85ff8cda083a2c6c5230339128e17884a3813e128e7dc82ef8c820bbe17784a38ffe3e0a23acbdd08eb21e4207c5570dc90ebe07a83af985612da1cdcaf507c10e2e5e5847486d3197c34d42d789220e2a168c73b17e1096e370825b83661b920f8c9c5170104160878105820a0d22028c05117ad02462988091812214e2055cbd50157051c055cbdb01571c34055cbdd01572fcc055c4fd01570b74055ca8b015716dc055ca9701572fa4055ca9b01572a4c055ca83015707c4055c37301570854055c27901571b6c055c2630157096c055c4ef015719b4055c0ab05a3082c168c46f05a32f9c168c5fd05a329843bf40ab97b602ae38680ab826e02ae1b980ab89fa02ae2db80ab97d202ae27380ab8a7202ae04680ab81560b4610582d18b6e0b4623782d197ce0b462fe8518842b0f9c10acae10a7107c65ed81f1828e07c610b81f18fae07c63db81f1836207c65eb81f184ca07c633081f196ea1aa2083cbeb020f271436740f9938a2f5a028c9c50d51013e16288a080272a2c009ca9700272a0c009ca9b0027051c009cb6900270ebc009c5b700272fa4009c05100272c8c009cbdb0027098c009c70d00270294009c1f100272fac009cbc700272eac009cbf3002703e4009c013009f0844027c771009d03e65ed80f98b6e03e610b80f98ed6013e237804f97ce013e340804f8ba2013e5ee804f85ba013e0d8804f919a2f5a009cbe9002716dc009c2d1002712c4009c4af00272f6c009c70d00271b6c009c45b00270b5c009c6b500272f9c009c395002711bc009c21500270da4009c3cf00272f54009c26500270ccc009c5ff00272f5c009cbd300272124009c31d002701cc009c7c500270d64009c02d0027210c009c0190027013c009c01b0027004c07cc05301f3105407ccbf501f303e4083c109020f0b8c083c1070737163429c4369909a2f520f8c1f109450b5e34082d782ee1f3a168c45b05a3135c168c4d905a3085c168c21106d101460288bd484f32f6c13cc70d04f309a436d41f78d3a07de3cd81f7865e2f4a054ce3301531e34718409f9f76027e168809f8c8e0b5a04ec61f1ea101463e080518f3a01463d38051952e014654180519526014654d8051828e01461d780518b6e01465f48051881e014612d805183ee01463ab80518bde01462fe805186e601465e9805197ce01464268051872a01461e88051879e01465f58051975601465f9805189fa014616e805184f20146133805180a20276100809d813a027e25f809f8152027e04f838283ef07dc1cdc7bb0d5d07de0a381f7881e07de54581f7952e07de54d81f7875e07de2db81f797d207de10881f78eaa07de3ae81f788de07de1cd81f78d3e07de0fb84a2881f1e9c207ca8b081f2a5c207ca9b081f051c207c3af081f16dc207cb6f081f2fa4207c801081f0844207c755081f11bc207cbeb081f0e6c207cbe7081f2f1c207cbab081f17f4207cbf3081f1dfc207c2dd081f1edc207c1b1081f2f5c207c40f11ab1a6c46ac51911ab1b5c46ac663076520062db88018d8620063568801842e20062fe880188de2f9a3f8c663041d1e9e5ee879d828e1e76545879d95361e7654b879d97d21e761d7879d96d21e765b7879d95061e76549879d87461e762db879d97b61e76132879d8e1a1e76105879d97ae1e761e4879d97be1e76158879d88de1e765f3879d8bfa1e7607d879d8efe1e76356879d91561e7617c879d85b21e762398bf2875f2fc41d7cbbd17d5051e54581479536051e5ec8147828e0ebe3aa83af97e20ebe1d7879d977a2faa30fc8e31e9d0ebe5ec83af95160ebe54d83af828e0ebe3aa83af875e187e30f879d97d61e762d6879d97e61e762da879d97e21e763ce87a795ea1e9e57987a78d7a1e9e54187a787d61e9e5ed87a786de04da35ec6bd17051e76545879d95361e765ec879d828e1e763aa879d875e0f8230fca8b0c3f2f6430fc2110c3f051c30fca9b0c3f133c30fc45b0c3f0ebc30fc75509d90ebe54583af95360ebe5ec83af828e0ebe3aa83af97e20ebe5708bda828f) (ReplayFast.packedGroup 6 0x1b8e2f886e38be61b8e5f386c988c60642220c49b17d10e7e5eb839f93a22242042c927010b16b4042c20b010b0e7c042c415010b1344042c83b010b1104409405f80be0212224c8890d4900a60148e2a887f00a4714421b8436227a034c44917b1018603080688443169c21f40c184422f8205ac0b50181025e04b8bd88d8f176c5ed412982522fca34fc8ed17ad1a564758bd687370e6c5f846318b560f8a1c5c38b17c10da61b48bd48c3b222c5eb461591262f6a2f6c5fd109903b616980ec8b930b243a743d385be0f4a0ddc717037514ae571852a836306c45f040f381e62f5a2bfc46d0e1111c6339847195ce19e221fc20b087f123c43e4421845a0a9a178cae705e32ebc178ca5905e32bdc59942e5977a13b2162c925058b2f9c162c4570515008601082c597b60b1633982c588da0b1657783bc804311b4010cbe9004323bc010423d9eda08f67b7823d85e23da20ecc87f0f8100860108bea837f2f740dfc879037d075e4058bdc839b2f540e6c66110cd04a6173873a804304a4010c021039b2fa40e6c9c3039b2f1c0e6cbc3039b2eac0e6cbe1039b2fcc0e6c23d039b2f9c0e6c9c3111d06fe3f7825a82530084094cbe90253270c367402197d200864e1802197b600860e6802183ae00860b9802197e60086010812997ce04a609481bf841e06fe0d381bf837e07665ec81d98272076609581d9827607665e981d991da076616381d997c207665e381d983b20b16493851283b311740ecc41503b313540ecc39f0a2506fe5f981bf938606fe0df81d9847a07665f081d9978e07665ed81d99386076611e81d9839a07660eb81d98d2a07660ec82c597a60b162bc82c590760b162d482c597e20b1657083e083b32f6c0ecc8ed03b30764162c433058b0aec162c85717bd08f65ed823d839a08f60eb823d8b5a08f6163823d907608f6476857e837f249c0dfcbc30a2505e64798be0825305e4094c9c302532f6c094c1c702530704094c1d902532f4c094c129037f2a240dfcbc303e104a65ed8129839a04a60eb8129837e04a20ecc66f03b3188c37141bf8b5206fe2d681bf97e206fe5f081bf977e06fe5708b8282f3270c0bccbdb02f307340bcc1d702f30b4c0bcc8f502f323b40bccbd302f31694094c579107500861ef802182e600865f9802197d200864e1802197b600860e6802183ae008601081298b4a04a6164812985a604a647a812997c204a6476812997a604a60a78129826604a62bc812989ae04a6250812985ca04a65e386f480432fa4010c9250043270c010cbdb00430084094cbd3025323b4094c2c702532f84094cbc70a250086831802182e600865f9802188e200865f48021924a00862cf802187be00867fb8021905600866e680218436008644f8021805200865ed802187de008674e802183b200867258021837e00867188021804204a63268129839a04a60eb812988da04a67c98129829e04a609c8129826604a62bc812997b204a670b81299c5204a672181298b1204a674a81299d5e04a647b81298f2204a65e38129977a04a65f081299e3204a65f88129a0b204a680281298b5a04a61638129855e04a617a8129907604a626b81299b4604a65ef81299dbe04a62ba81299ece04a621f8129895204a631e812985b604a610981298b7a04a60058129883e04a60048129856e04a61628129914204a670781299c4a04a671f81298ad604a674881299d5604a631881298c7604a611f81299e9204a63278129847a04a610781298bae04a64e9812993ae04a621481298c2a04a630e8129837604a60bc812997ee04a62f681298d3e04a609486ac83772a440ddc8bd0d8d05e60e081799dbe05e670b817997b205e62cf817987de05e63f281799c1205e671081799c7605e614681799d1a05e675381798b9205e631c81798c7e05e67a38179837605e67a28179847605e631b81798b8605e675c81798fa605e60bc86f0847b3d9c11ec59f047b086c11ec89f047b00a411ece29047b390c11ec589047b3a5411eceaf047b008411ec64d047b18f411ec00b047b16f411ec2b7047b0b1411ec8a1047b383c11ece25047b38fc11ec56b047b3a4411eceab047b18c411ec63b047b08fc11ecf49047b193c11ecf93047b2fa411ec1af047b068c11ecd65047b3d4411ec6c9047b1a7c11ecf5f047b22f411ec5fd047b3dd411ec7e5047b35ec11ec645047b382411ec023047b388411ec127047b38ec11ec249047b0a3411ec29d047b3a3411ec2c3047b3a9c11ec421047b172411ec637047b0ad411ec23d11f308ec47ccf4711f33d14177cf5b05df3d5c177cf7105df3db4177cf8d05dd1e464e1879087bf27641ef48f782e623de5f988f7938623de54488f7978623de34288f783e223de5f888f789ea23de0e088f78b5223de10788f793c223de0d388f7835e23de2cd88f785ca23de211869491eb270c47acbdb11eb0b2447ac2d311eb2f8447acbcf11eb23b447acbd311eb04e447acbd911e71f9c19048ed8cde225631186a888e32fa4238c9c308e32254238c47111db16a4476c5ad11db2fc4476cbe111db2efc3c8447188b611c65ed8471839a11c60eb847188da11c626b847191da11c62bc847197b211c65e9847198fa11c63378470912b2fa444ac9c3112b2b2c44aca5d112b2254479cbd911e304e45e948ef97b6))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c20847cd97d61f3649387cd9382144a118c4dd0463137c118c52904630804118c4e104630a8c118c2310f99258e459896386ba2f7a4b0c38500a9006600c82708b2b16545ec47fd8ffa2faa033c06500cf019c15347fd976a1ff24afc3fd0a19257623686da92b713d44adcb8512b30cec4acca8b04a1255e5e98957864a255e0a28024921f2fac487cbd3121f05cc487c747121f0dac487cbe9121f0964487c335121f0c743c8c3d10c29088e49982239ec2088e7ae82239eee088e7c582238c86088e0008223813e088e11187919f721e463c8890e92ab11644aac21112ab16dc26b42f997c20be62db82f884cf0e9c26a40998132099a3a4c7491c01167e2d488a0859b24cc16644a380f2079221fcbcf11710fbe5f583ef97aa0fbe4e283ef87120fbe42683ef8ca61ce2166cf8909450afe01482bf857e0b361f782cd97be0b36166843f8152392a1f7c02907df06ac15f4029843600a601483ef9c1a0fbe1f7843f97ba10fe21f859f82ce385a1f7c21b07df00a41f7ce0d07df10fc1f7c55b1c310d9e1f78bda8683167c1a0cbe706830d9c1a0c34117d10afe72182be92a706444a9c3db0fd514462888be08edb1db44a9c049032113a627e84e8907b078441ec1e5107b019441e49518676254624d836c8437373410d484f97b6213e38683b683e724cc0f9cbdb03e70fbc0f9ce9d03e738ec0f9c29303e73a440f9ceab03e7171c0f9c63903e718fc0f9cf4703e7088c0f9cf4503e708ec0f9c63703e70a740f9c5c303e70a3c0f9475f97aa1d7e2ab851886830d043afc84f17a51856016861580a608021c7cbdb071f1fbc30a43578ebe2f4a19bc7e909e508765f3821d863a0876222821d866e087610e835786ae0e3e1c7895180822fd24a7c33b1059253622d894d94b2201a4a5c7b312972704126494980ea227a4a3c0ff128f2e0c4a3c7b304990b965f882e4928b2ef45f5494397b6250e33083bc9283107c16d493f950607523d0cbdd0f432e043d0c1d50f432d0c3d0c20f0f430e8c3d0c1a70dbd1cc60d3820e83ab2cfc5c041cf97ba073e0e781d583aa1cc639887a18f420ee2207cbdd081f0b7c207c175081f1df420745e397b6178e38185e291973fdc465c3df1ff1231624888348d03232c5f5446b8d8a2f7a1e5c68117b107be5ee81ef97be07be3f781ef8dd207be5ec81ef8f1607be1e581ef88d607be1d181ef83de1ab2340c6811189200e7b088039eea200e7bb88039ece200e4018f5a906b082c41a485190a2083a360cbd90d831ddc360c6c1127f081c35b477d96861df659b877c927b12641ae493b97b224ee52e893b8fb624ee38683708be317c41b4493988f624e6243821288572f5c215c9cf085524de06c8937819624de324893785b624de125824092673ed4499c3871f6524c65ea89318f9e24c62fe893197ae24c607d872e85232fac148cbe7052124ae19d8b7c92530c2c494c31712531f5c494c2df11711ed616487b5855e1ed63da8bde87570eac23c491f8fae211248ec3870ea9246e3308bda875729841d549198fce22e2220c6230881245e5f58917977a1b4248ac92d17cd244e1c2891388b6244e58c8538878b2f5c1e2c0a50789046e08d837883f72df40fdc1fb170503fe5c180ff99262e1206ec0ff01bb078406ec0dd097524463f5891189ba105a300c60117a9243e7ab890f8c82243e7b98f86907f20fc5ec490b97c2242e5d686fa92130814484c49f09ad1dee16e877a8f3b2f1c5be4619833618660c8861981fe18665ec861997d618661aa861988a618665f386198c321e7625d879d925a1e765eb879d80ea1e763ce8512920f1f7c45c45f397aa17ce2f9872e8fab2f843eac2c70fa924160a3825692072f5c481c9c3085521c616e887190e22f723d0cbdf0f430f2c3d0c7a1104d104e1b184138a86104a480c66117a9028e051884091ff249c35248fd97d623f65d8874691f72fc447dcbbd09d923e624f852290a30f7442846c397e61b0e06c86c38a7e16e204acbdd012b099c04ac523012b025436148f7805e23de604802691eb232428c48f387262fd23d0c1cb0ded1e7e247883a8ce319c423c4729840e1ca2181cbf1060713b4181c04d06051b2645c86c98dea1b26103831686ab2f641aac0470d91072620981c98dd2072636281c983920d560dc83558f3e0d563d083558a1a0d52004c00902d923be3308bd491db0bf437a478f80ee1e3e03c878f80ea1e3e5eb878f8f1e0142411c3a71045225e5ed88978e2a225a456c077115b01e4456c8ad0d5123ae5e388eb93822e0245ec66d10a117ce2f988bd8c0222f65e988bd808e2f9a3f2c1d30fc910ae31486a8870f0e1c21548b180f212d2450c81111431054450cc5709ad227e10584b491270f9c1de488b97b2222e108866a9113003c444c01517e921f64dc889090572fac415cbc3105521365ea884d8aae1a82415cbeb105727142a7400980121d122a7c54f17d51b8629186e182da1b82412c207104b16fc0c848138642204e103866a81d701dc075480b978e0c823f2c82517b91f4e10387d384060c82075c9d101d703ac35447c186ba07aa312c2b90d410476312811d8a46047608e82668f233da43c8c8031ecd1d3e4d8874f966e2e020e9cbdf03a7074c3a7cb3f104d1cee59f873b96721cee45883a48e1313ec5f946e397b2) (ReplayFast.packedGroup 6 0x19b4170c65705c30d9c170c38705c31344170c58f042907666d281d997a607664be81d997d607665de81d997e207665e381d997c207665d581d997e6076600781d9930607665ee81d98aba076638581d997ce07666bc81d9843e076615b81d9809e076610d81d9857e076675b81d996ae076657681d98416076640381d99f2607667b481d99302076683181d9a0b2076617a81d98aea076616d81d9883e076678c81d99382076646581d9a00a076672581d9930e07661b381d985f207665ec81d99c2e07664bc81d98ab6076671281d99c1207664b881d99c4207662c481d99c8207664b681d98ad6076675781d992de076631781d99d56076616781d98b8e076600581d98582076611f81d992d2076632781d9802a076638781d983b20b8612482e1824e0b86011828788d636220ecc25303b30a340ecc97503b33a9c0ecc5c303b30ad40ecc63f03b325ac0ecc22303b325cc0ecc23b03b318dc0ecc29b03b33b7c0ecc3ff03b306ac0ecc29d058500565ee801597ce00565f9801597d600565e98015841e00562ab80158ebe005621c80158bf2005636b8015834e00564ef801580aa005624a80158a9a005628d80158e7a00561d180158d9600563ca8015864e005614380158d9a005646b8015896600563328ab6801f1c2c007cbe7001f2fac007cbc7001f2f4c007c97d001f2604007cbab001f2fcc007cbbd001f2fc4007c9c1001f2dfc007c989001f106c007cbe1001f082c007cbd3001f01c4007c2e1001f0b8c007c817001f0e1c007c4cf001f1344007c48b001f0774007c4af001f1054007c8f7001f003c00ac01503b30764185498997d626265e3898997a626264be8989977a26265f8898997c226264c08989938226265bf89898e1626265f38989975626265f98989930e262620d88178efa205a4c3c20b130f2f4c4c3c071130f0e1c4c3c8c3130f13444c3c48b130f15e44c3c085130f23dc4c3c08103d51c2e5f5870b97561c2e5f9870b978e1c2e5f0870b977a1c2e5f8870b93821c2e492870a93032fac4c0cbab13032fcc4c0cbc713032f844c0cbbd13032fc44c0c9c113030cec4c0c0131303082c4c0c07113030b1c4c0c8c313030e1c385c3670835020e32b80838cda020e5f580839382020e041870b97e21c2e570870b81fe1c2e1f0870b8e621b3a041c0830e172f84385c2c70e17020c385cbe10e17195c385c66d0e17199c385cbd30e171f34385c97d0e172fac385c9c10e170294385c3fb0e172f9c385c4570e171d1c385cbf30e172604385cb7d0e17144c385c8150e170e1c385c4570e172f84385cb7d0e17260c385cb810e172f4c385c0710e17082c385c4d10e17133c385c1170e1712bc385c4b10e17129c385c5790e17122c385c9850e1723dc385c2130e17103c385c00f0e170054385c30f0e1704240ecc10b17e9020e04181d9858e076604181d98f9a07665f581d98cae076633681d992fa07664e081d98642076637a81d9840e076638581d99702076627a81d983b2261e15d8bde83b32fac0ecc8b303b307644c3c3df0d9d1c2e5f5870b87f61c2e5f3870b88ae1c2e4e0870b867620b2041c7cd01072fac041c3fb01072f9c041c4570107195c041c66d0107199c041cbd3010725f4041c9c101070294041c70b01071d1c041cbf301072604041cb7d0107144c041c81501070e1c041498597b226160a286908107115c041cb7d0107260c041cbdd01072e04041c4f501072f4c041c0710107082c041c4d10107133c041c1170107129c041c5790107122c041c8f701071a44041c21301070204041c083130b103c4c2c555130b247c153498389fa08524c0c20b13011c2e3e6870b97d61c2e1fd870b97ce1c2e22b870b8cae1c2e336870b8cce1c2e5e9870b92fa1c2e4e0870b814a1c2e190870b8dea1c2e103870b85d21c2e3a3870b97e61c2e4c0870b97021c2e27a870b8a261c2e1c3870b89a21c2e267870b894e1c2e08b870b840e1c2e22b870b97a61c2e038870b8af21c2e245870b84261c2e47b870b81021c2e041870b8aaa1c2e153870b8fae1c2e46e870a91ef23dc5e949818676260654b898189ae26062bc898180e207824becbeb12fb25f44c0cbbd13032f1c4bfcbf112ff16dc5f0497d92fa25fe5f5897f938225fe5f8897f95c225fe07f897f87c225fe39886ce92fb16a44becbf30e8d25ee0a781e092f32f7c4bccbe112f32eac4bccbf312f30b643b7497797ba25de2ab89779612164a499c20712671f9c499c1eb126704e45ec4367902e0d9e36b836785ba0d9e5ee8367838e0d9a40bc6d70c9b0b74326cbdd0c9b083c326c557102d0d9e0e0846686832fc41a0ca5911f507ce1a081f2847b0d0411e404f9b9a013a04fc933013d049e6e6812685330d0414c400b8682002a03dcdcd00f70d9c03d42c386ce0b0a15fc2bf0c9b0d9c326464b86ce192e15f864a92eb0d9c746497386823d12014c0291c85086e10d8e0e92e300a4722496f86ce3a424b6c3671d2925ae1a08f4692d30d047a4496792663ee24b2c3e70db51f365f587cd97861f320a2c12f028b0514109485f87ce213a191c3d10645006627c801989f6006610980198266006600c82008a6f217c29b446b9b1611ae05f846a8fb309543eccb370fb31f645ef473183821cc2208cbeb08230f7c1b5403d97a600f6029803c8647)) (q (ReplayFast.packedGroup 6 0x132c2dcc5b50b732f1c2dcc3fb0b732f9c2dcc4571059166e099859b83421552118cbdf04632fcc118c54304630d0c118c59b046313e4118458387be223a2aec07f04ed14965f58525808e1496024852597ce1496492872e846313ec118441797be105e294841686632f64198c4d7066310ec198c3310a4b13dc21c4495840e12563eb84b2853301c424a423d9eee08f20cbcbd9032f16ec0cbc067032f13940cb423d853208f67b9823d847a14967c6852580020b3220bc2a5082f01fc151433189ae0cc65ec833188760cc62678331870e0cc627e833188720cc60c8833189ba0cc620b83318a720cc6024833186621496591869c89972f84265c66d0997195c265c4cb0a4b2fcc292cbad0a4b2fac292c9c10e71146e22b8bf089972f84265c4cb0a37116c28dcbeb0a372f1c28dc3fb0a372f9c28dc45704b9132e00784cb8f9a132e2d284cb97c2132e33384cb97a6132e5f584cb9382132e5e384cb8642132e10384cb8996146e28d8525891e12ca28dcbe10a372fac28dcbc70a371bd428dc9c10a37169428dc66d0a37195c28dca970a37149428dc51b0abb2fc42aecae10ab72e242adc33d0ab71cc41f0452586c614962f08525971214961938bdc8a37199c28dcbd30a372f8428dcbeb0a372f1c28dc3fb0a372f9c28dc3210a371f5c28dcbd90a37011c28dc2070a371bd428dc9c10a37169428dc82d0a372f6428dcbe10a370ba428dc5a50a37121c28dc47b0a3711ac28dcbdd0a3721e428dc7a70a3706ec28dc12f0a37066c272c06d09cb01bc15344cb97d6132e5e384cb8b0620b2259c071096725ec0c94495840a132a235c0970d1510e65ec8439810610e647c84d680c32f64030cbd300c3155c030c28700c3021403041f58b2607d60fa87a283a72f7c0e9caed03a708440e9c21503a706c40e9c38503a70b7c0e9c1d303ad107e570841f97e2107e576841f97b2107e108841f842a107e041841f870a107e20f8439836210e616f87e4883f2f7420fcbdf083f149420fc879083f074c3a243cb928215d21b7c63f12d50cfe5f0833f978e237219cce3306731d4c718432795c20c9e5f8832789fa0852176cbdd05db2b84176cbf105db2f64176c45905db2bb4176c08305db0854176c74512c10b8610881b0859f1f5c15a42c197c20b065e386f8856b2f8415acbbf0641058e5ee816382c60ad638f83c882c72f740b1c163056b21e415ac7ef03a50a6e4e0879c80232f64008c01117a50a261468974850f2f64143c68b050f084c143cbdd050f155c143c085050f00bc143c07d0335058e5ee8163837e058e1e481638fde058e0b18287850e086200ec3a300390a1e5ee828790f225da0eccd6303b31a346b241cf89fa139a030c061033506ee2dc81bb89f2084a0c9c545087900fe11d8972802300fc008409f88b2027e2df84e48023066c008c011005d0216024851880f70d7403dc07b010b04cc2aa408397b2020e0cc8083980e064a03dc35d00f7084c03dc47f03c9003e5f5800f8106003e5e3800f97c2003e163800e803b17dc00ec6930dbd005e5ef801797ba005e3f780178cda005e22c801788ae005e5ec801797ce005e0dd8017839e005e38680178bfa005e0e983ca801f2fac007c083001f2eac007cbf3001f2f1c007cbe1001f2ef4007cbf1001f195c007c66d001f25f4007c9c1001f003c00bc457002f2f9c00bc925002f0d9c00bc20b0361005633680158cae005616f8015814200563de80158efa0056107801592ee00561b786da801f195c007c66d001f199c007cbd3001f1f34007c97d001f020c007c981001f2fac007cbab001f2fcc007d063001f2ef4007d059001f0bd4007c575001f0b6c007c41f001f2f1c007cf19001f2f84007cbf1001f2704007c8cb001f4014007c661001f3694007c0a5001f01c4007c20b001f1c2c007cbe7001f3da4007c807001f3e4c007c00f002b205400acaed002b2d5c00ac983002b3a7400acbdd002b3adc00acd79002b157400ac1d9002b0b8400ac30f002b0be400ac109002b042c00acbd9002b385c00ac55b002b021400ac327002b07cc00ac0a9002b005400bc287002f087c00bc2b7002f013c00bc21b002f389400bc971002f382400bce21002f390400bc297002f25b400bceaf002f0afc00bc62f002f0b3c00bc00b002f38ec00bc293002f25bc00bceab002f171c00bc2c1002f08fc00bc969002f193c00bc655002f2f4c00bc023002f049c00bc249002f0a7400bc28f002f25d400bcea7002f170c00bc2b5002f18fc00bc96b002f3d8400bc223002f3dd400bc973002f3e2c00bc23b002f190c00bc29b002f027c00bc3ff002f259c00bc07b002f190400bc2ed002f0a2400bcf87002f005c00ec01d06733dc419ccf5b06730cfc19cc339087312c421cc83b087311fc21cc48b042507ce74e81f3843e07ce15b81f3809e07ce10d81f39c4a07ce4b881f39c1207ce71081f39c8207ce14b81f392da07ce75781f3857e07ce31781f3859e07ce00581f397be07ce77081f3817e07ce0d581f38c7607ce01181f3847e07ce09381f392d207ce12481f38c9e07ca193cbdd064f21b4193c70f064f0e8c193c20f064f155c193c6df064f069c36b4085841602165e98085870e0216267808589a20216245808583ba02162578085896202160428327911223da170c20b05c3) (ReplayFast.packedGroup 6 0x2f9c037c60f00df0dc4037c5fd00df07243af40638b0e018e2c5806397d6018e2da806389a2018e2b18063870e018e29c806386ce018e4d78870802f132c00bc05f002f0b6400bc2dd002f0b7c00bc01700c7132c031c05f00c70b64031cbdf00c70b74031cbdd00c71fbc031c3c700c70bf4031c2df00c71044031cbeb00c7003c031c7cd00c716d4031c2cb00c7199c031cbd300c719b4031c65700c7018c037c4dd00df217c037c96500df2f64037c08300df11b4037c71f00df1a44037c00900df2f9c037c25b00df067c2dc406385b2018e5ef806397d6018e2da80638b0a018e19d80639382018e1b38063870e018e26880638b1e018e29c8063842a018e4388063977a238a02fc05f00c7003c031c4cb00c716d4031c2cb00c719b4031c65700c70c4c2e2405f801e017e3e6805f8996017e2da805f8596017e333805f97a6017e189805f80be018e5f9806397d6018e2da80638986018e2bc80638f3e018e5e3806387f62f9a02fc00f00bf132c02fc2cb00bf16d402fc31300bf2fac02fc0cd00bf018c02fcbdd00bf017c037c7d700df2f1c422405f801e017e265805f8596017e3e6805f8b6a017e189805f819a017e031805f97ba017e43c805f8fde017e02f806f813e01be5f9806f882201be333806f97a601be330806f8cda01be052806f97b201be041806f80de01f629f807d8e0a01f6209807d8f1601f603e808b8d8a022e1e080ee80fb11d403ec61f00fb001c0b6406f8cce01be5e9806f810601be5ec806f8b6a01be189806f97ba01be43c806f8fde01be5f5806f8cda01be32b806f8bf201be082806f81a601be06c806f82ba01be370806f930a01be0df806f870a01be5f3806f833e01be2c1859680c70334031c7cd00c7003c031c4cb00c70b2c031c5b500c70c4c031c09f00c72fcc031c41100c72fac031c66700c72f4c031c4fd00c701bc031c7d700c7018c03ec84500fb217c03ecbcd0a71018e00780638996018e16580638f9a018e2da80638626018e333806397a6018e2088063813e018e03780638fae018e307806397e6018e27e8063819a018e1e380638212018e33680638cae018e05280638252018e03e80638a82018e045806387ce018e26e80638ac6018e13c8063882a018e25780638962018a045c66101170294045c539011714f4045c52d01172f9c045c3d101170f3c045c2010117010c045c3c101dd01f6165807d8b6a01f6189807d813e01f6037807d8fae01f6307807d97e601f627e807d8bf201f625f807d869201f6320807d811601f6258807d87ce01f613c806382de018e0b8806380c601f603e8159876a09c2094cbf3025313f4094c5b502530c4c094cbeb025304a40acc53f02b305640b2c53902cb2f340b2c33d02cb24c40b2c52502cb0f7c0b2cbe702cb16640b2c43b02cb06740b2c4f702cb121c291415987ce056626e81598a4609e2094c5b502530c4c094cbf3025317e4094c64102530564094c26d12c901be5f9806f97b201be041806f82ca01be0ac806f927201be2fc806f89ae01be198806f8a7e01be21d806f8a4a254a02fc0cd00bf1f3402fc00f00bf132c02fc2cb00bf16d402fc31300bf027c02fcbf300bf0f1c02fc10b00bf042402fc41100bf2fac02fc66700bf2f4c02fc54300bf17e402fc05f00df2f74037c7ef00df21e4037c06f02531f5c094cbc7108901be06c806f81a601be5f9806f97b201be041806f80da01be03781298dc204a61558129870a04a605b8129869204a6257816080bf1f3402fc00f00bf132c02fc2cb00bf16d402fc41100bf0c4c02fc09f00bf2fcc02fc54300bf17e402fc0d900bf034c02fc0cd00bf0f1c02fc10b00bf199c02fcbd300bf198402fc66d00bf195c02fc0a500bf12fc02fc12900bf08a402fc46b00bf0f0402fc64100bf03bc02fc4df00bf217c02f40cd8f9a033600780cd8996033616580cd8b6a033618980cd813e03365f980cd878e033620880cd97be03362a180cd8bf2033625080cd80ce033606686438342190e24781ec8bf32fcc2fcc5f90c87190c2c243c788220f1e00783c789960f1e16583c68cab08ac100464389ba10f2208c4cb0823082c20845f997e617e624385f988f606ea259cbf309672eac1ec44118cda104632b8411882212ce5f985f888231044259c7b30967003c259c7cd0967132c259c5b5096719b4259c657096716e4259cbe70967115c259c4b30c87133c321c3870c8716d4321c1b106cd16e65f585b9924a16e61b381b08967123c00744a18546128603f84e088231ecc208cbeb082319b4208c65708231044250cbf309432ee439c4411899610462dc841185fa10465f58411801e10463e684118b6a104616584118cce10465e984118cda104632b84118c8610462618411891e1046162841188da10460998411829e10462bc8411896610462e28411894210461b9841191561042321c4cb0c87003c321c7b30c871f34321c5b50c87027c321c6430ca909c613886b48cab2fac32acbc7105913de02384f789ee1632321c581001d19065f5864189fa190625f86418a7219061ef8641979a0cf22e2cbeb0b8b2ee43a345b9801e16e626585b9859616e62dc85c483df2f740f7cbdf03df1fbc0f7c82703df07bc320c69303e917e65f585f997561d1a2dcc00f0b7316042dcc7b30b732fac2dcc7cd0b73))) (q (q (ReplayFast.packedGroup 6 0x5c63eb82c082df2f4c0b7c16f02e3081405f416f97c205be3eb82c082072f74081cbd902070814081cbd902072f84081cbeb020702fc081c5b1020711dc081c45902071234081c4cf0207040c0b2cbf302cb2ee40b2c17302b9040e5ec810388b2040e27e81038872040e26e8538817f0b4c05fc1390c2d01be03780bf840e02fe5f5807f90162f82037c0bf00df2f84037c66700df2f4c037c00f00df2fa4037c07300df19b4037c65700df0294037c06f00ff01fc081cbc502072fac081c17902072f64081c1390207028c081cbe7020724b4081c36b020709ec081c5f30207068c081c19102070094081c45b0fc50206242808189321a2a03fcbe100ff2f4c03fcbe900ff01cc03fc49100ff033403fcbeb00ff0cfc03fcbc700ff242c03fc6f500ff2fcc03fc8b300ff16a403fc46f00ff2f9c03fc5fd00ff040c03fc44b00ff009c03fc4d300ff166403fc3df02b9009e5ee80278922009e5e980278af2009e20a802783ce009e040802780da009e03f8027804e059613b8165865623d2081cbeb02071244081c5a9020711bc081cbe7020717f4081cbc7020711e439740cd892203365f080cd97a603365ec80cd8272033622c80cd97d603365e380cd921603360c880cd97e603362f980cd870e1b92037cbe100df01bc066cbc5019b1f7c190406f817e01be03780cd97c203363eb80cd85822faa037c90b00df2f64037cbe100df027c037c00f00df2fa4037c66700df2f4c037cbf300df16a4037cbeb00df0cfc037cbc700df2f74037c32100df0564037c08b00df056c037c43900df27e4037c0cb00df17cc03740bf97c202fe83180bfa0b202fe33380bf97a602fe00780bf97d202fe03980bf9f2a02fe33080bf9b4a02fe33680bf8cae02fe05280bf97be02fe77080bf817e03362de80cd856e033602780cd97d603365e380cd8642033610380cd819a040e15d8103820605960bc8165899a0596499816597b205960e18165814605965f38165925a05962f981658d4a059613d8165804a05963d98165846a059619581658a521432081ce4b020706ac081c02902071624081c96d0207192c081c67702072f84081cbeb02072f1c081c3e90207232c081d0050207086c081cf170207410c081c59b020712d4081c56902071244081c1390207053c081cbd90207385c081ce9d020701ec081c59f0207092c081ce2502073abc081cbf302071924081ce3f020718f4081c17302071e9c081c2db020715ac081c00b02070574081cbdd02073ae4081c241020725bc081c4d502071d24081c62f02073aac081c10302cb38240b2c63b02cb171c0b2cf4f02cb38840b2c23f02cb18e40b2ce3b02cb25a40b2c63f02cb0a340b2cf5f02cb25ac0b2c97502cb18d40b2cf5b02cb3a9c0b2cf7702cb170c0b2c64502cb18dc0b2c23b02cb25cc0b2cf5702cb3dcc0b2cf8d02cb0b340b2cf6d02cb3d9c0b2c94b0d9d03365f080cd97d603365e380cd8642033610380cd97a603365f480cd80e603363ef80cd8fae03362df80cd819a05960b981658f4e05965ee816582ba059608f81658f661ce20aec38706d5047e5f4811f82b2047e1be811f89aa047e1bc811f823e0576196846a82b716fc0adc7df02b72fac0adcbc702b7085c0adc38706d5056623e8159891211aa066cbe1019b2f7c066cbeb019b2f1c066c321019b081c066c7df019b16fc066c7d7019b2f64066c0cd02b32f4c0accbf302b3038c0acc15902b714340adc0af02b702dc09440118962004621d801180222fd2094c7df025316a4094c7d702532f64094c5bf0253081c094c083025304a40abcbd902af11f40abcc5702af12240abc81102af13440abc3b102af055c0adc15b02bb12bc44d415985762f7a094c2170253135c094c387025310ec094c5f30cd5038e2d480e397d6038e5e380e38f66038e0718129819e04a64168129867604a623e812998ae04a62448129970204a62dd80df89ea1282066cbeb019b2f1c066cbd3019b01cc066c3af019b1ecc066c097019b2fcc39c40978f66025e5f58097978e025e5e9809780e6025e2d480978116025e5ee8097905a025e19d809788fa025e62b80978912025e1bb80979702025e2dd8097825e025e01280978092025e367809783821d7a045c5a901172fac045cbc701170c9c045c94f0f3901f646484ee80c72f7c031c6550549005e14e80178476005e161801792e6005e1ff80179eba005e11c823c801f195c007c66d001f005c007cbf1001f23f4007cbf3001f003c031c7cd00c7132c031c66700c72f4c031c06300fb131403ec4c300fb2f6403ec13300fb053c03ec2210521018e54b806280df2f64037c3db00df102c037c0df00df061404b406397e2018e5f580639382018e5708063977a156a00bc4cb002f082c00b405f9772219200bcbeb002f19b400bc657002f005c02fcbab0e8d005e2658017878e005e02f801785fa005e5f58017801e005e3e680178b6a005e333801797a6005e33680178cae005e5f98017802e018e2618063891e018e2bc80639076018e4e080638b722f9a00bc4cb002f017c00bc2dd002f2f7400bc2d9002f2f7c00bc7ef002f0b7c00bc411002f003c00bc2cb002f1f3400bc667002f2f4c00bc661002f19b400bc657002f029400bc01700c70d8c031c06300df116c037c45900df115c037cbd900df) (ReplayFast.packedGroup 6 0x76330801d814a007607a801d840e00761b9801d82b2007618a801d856200765ef801d8fde007649f801d909e00762e7801d87ce0076576801d93060076489801c82b3081c0accbf302b30fe40acc7b302b30c040acc0f302b31b240acc84502b32f7c0acc52902b313ec0acc09102b308540acc4e702b32e0c0acc08f100903d60d880f5862e03d63eb80f5856203d64228bde812f02ec04bc06f012f00bc04bc667012f2f4c04bc00f012f2fa404bc073012f198404bc66d012f195c04bc0a5012f084404bc459012f06c404bc317012f0ac404bcbdf012f21e404bc09701eb2fcc07acb3901eb056407ac0f502c723040b1c20f02c72c140b1c3d917d505663d98159905a056619d8b80812f2f7c04bc879012f1fbc04bc459012f084404bc667012f2f4c04bc00f012f2fa404bc073012f198404bc66d012f195c04bc0a5012f211404bc7d7012f020c04bc09702b303d40acc8c102b3083c0acc55702b305640b1c41f02c505665f48159823e05660ac816f987205be2ce8854812f116404b40bb817605be5d58bea81c312c407040bb805e02ee05d816f985e05be5f5816f978e1062070cbf501c31c64070c041005902ee5f980bb805e02ee5f580bb978e02ee163865c80df00bc037c5b700dd02561e8822680872fa4021c31d00872fac021cbc300872f74021c07300872fcc021c4fd008714dc021c3e700872384021cb7d008712fc021c7b300870fac021c3df008708d4021c0bb008730bc021c36b00871434021c3870087142c021c043012b046c04ac0e1012b038c04ac45b012b111404ac6db012b02540b7c22f042502ee16384b680df01bc05dcbd901772fac05dc02f0177003c05dc66701772f4c05dc66d0177195c05dc16f017702ec0c9c33b032702ac0c9c17303271ce40c9c7b3032705c40c9c36b032703ec5f34103813e040e39488688177199c05dc00f017700bc05dcbdd01772fac05dc06f017705bc05dcbd901772f4c05dcbe9017719b405dc657017702ec081c17302071d3c081c20f020708d4081c10303270dac0c9c0fb032709345f340bb805e02ee05280bb8cae02ee33680bb8cc202ee00780bb97d202ee33380bb97a602ee03980bb97ba02ee5f580bb80de02ee5ec80bb82de02ee0c980bb985e02ee05d81bf841606c20d1c3f5008502ee5ee80bb97e602ee27e80bb8fae02ee04f80bb917202ee4c180bb8a7202ee27380bb81c602ee5be80bb970a02ee3cd80bb8f6602ee40280bb846a02ea0c9c19303472fcc0d1c74f0347083c0d1c2350347040c0d1c2c7096d064e3ea8193813e064e4c18193858e064e3e38b7c82df2f1c0b7c20b036101be017806f8b6e01ba053cbeb014f05cc053cbd3014f2fa4053c073014f30bc053c36b014f1434053c387014f24b4053c459014d040e3d9810387e6040e1fc81039702040e12a810389ea040e5ef81038562018a037c06f02070b8401740bb80861432053cbe7014f0c74053c047014f0e04053c0c7121d01be017806f8cce01be007806f97d201be330806f8cda01be32b806f814a01be05d806f8b6e01be5f5806f978e01be5ee806f97a601be039806f820601be3ef806f951601be483806f88b201be03780a780be029e45980a7842a029e29c80a789ce029e5c280a790b2029e40280a792ba029e1ef80a78146029e48a836a8087029c021c043040101be545806f97be01be158806e82072fac081cbdd02071d54081c45902070574081c17302070f7c081cbf3020702ac081c4bf020713f4081c8e10a7101be5f5806f978e01be22c806f80e601be5ef806f820601be286806f82de01be0b9806f8e9e01be107806f846a01be294806f86d601be1c3806f925a01be5f3806f808e01ba0b7cbf302df13f40b7c32702df073c0b7c0e302df256c2ff41038f66040e1f9810387f2040e06281039702040e1f3810389ea040e048806281c714e4071c08d09cd02ee00780bb89222fa2037cbe700df0cac037c3d106a5016622c805997d601665e380598f660166071805997e61ce2017c103005f003c017cbe9005f01bc017c3fd005f2f84017c667005f2f4c017c66d005f195c017c02f00b30b4c02cc49b00b3016405dcbd901772fac05dc19f0177064c05dcbf30177169405dc07f0177081c05dc4950177112c0b24059893601661698298805f040c017c06f005f2f84017cbeb005f01fc017c7d7005f2f64017c0a5005f199c017c00f005f2fa4017cbeb005f05bc017c19f005f2fcc017cbd3005f0ff4017c477005f1234017c171005f2f9c017cbe1005f027c017c5b1005f01cc017c661005f081c017c217005f0b4c017c671005f135c017c391005f0e64017c61d005f257c017c43b005f0164017c011005f00c4017c0bb005f02dc017c02f034715c40d1cb5b0be5067e5f0819f97721e9a008c01117a5040e5f58103801e040e03781038cce040e33681038cae040e081819f840e0b020b8c85317d1040e5f4810397d6040e5f0810397a6040e0818171832605c624681718b6205c61fe817182e2067e169819f8c2e067e0a7816483272f840c9cbcf02f105965f48165894605962a2816597d6059603981658a02059623781658e9a05961c38165833e05960c98164833f2fa40cfc45b033f15a40cfc1f7030b04941bd417197d205c65f5817197a605c6081817197c2)) (q (ReplayFast.packedGroup 6 0x15c037cbc317d5015e5f5805797d2015e1fe805797a6015e246805782e2015e5f3805780ae016607a805997b201663ba80598422016622c8059923a01664aa805982ba01662f9805982e601660c8805988762fca02bcbeb00af0b2c20d401d805e00762db801d80de0076017801d8cce00765e9801d801e00765f4801d80e60076330801d8cda007632b801d814a007605d801d803a015e545805780b2015e617805797d6015e04b805797b2015e49d80578e1a015e3ed805797ce015e18e805780ae0256286809581ee0256427809587ce025604a80fb81f6055e5af815787d6055e05a8157846a055e29481578de2055e3c581578f06055e3f485ce81f72f6407dc7db01f72fac07dc51301f724fc07dc50b01f71f2407dc1dd108503de5f480f797ce03de18e80f797b203de38680f780e603de5ef80f781ee03ee1f380fb95da03ee04a80fb8a5203ee11a80fb81be234a07bcbe901ef2f9c07bc70d01ef2df407bcb8501ef26c407bc4f501ef1d7c07bc84301ef1b6c07bc7f501ef071415340578cce015e5e98057801e015e5f48057803a015e04b80579276015e5f3805797b2015e3ed80578e1a015e017805780b2015e61780579516015e05d805780de015e03980578cda015e32b8057814a015e3d98057819e015e5c0805796fa015e27a805787ce015e40a805795da015e06f80578f8a015e02b80f784aa03de49f80f7968603de5f980f789e603de2ab80f788b603de36780f793061e8202bc4e100af0a8c02bc05701ed037e11a80df81be03ee39b820e81ef071447b4097805e025e02c8097985e025e00e80979516025e05d809780de025e333809797a6025e007809797d2025e3308097814a025e2a48097812e03de28680f781ee03ee42282f881ef2f7c07bc0bd01ef02cc07bcbeb01ef116407bc66701ef2f4c07bc00f01ef2fa407bc07301ef19b407bc65701ef029407bc0f701f70f9c07dc09101f7174c07dc20101f72f9c07dc32b01f71dcc07dc08501f704e401240f797a603de5be80f7936203de1f580f78aae03de04280f7846a03de10080f7865603de09c8024812f2fac04bc667012f2f4c04bc00f012f2fa404bc073012f029404bc7b3012f144c04bc92d012f2f9c04bc1390145016600e8059817601660378059805e0166333805997a60166007805997d2016603980598cc2016633680598cae0166052805980b2025e49d809797ce025e04b80f7858e12da04bcbd3012f0c7404bcbd9012f1f6c04bc70d012f2a2c04bc073012f1ecc04bc3f9012f2e0404bcb7d012f025c07bc3e701ef2bb407bcbf301ef0b1c07bc0f301ef037c07bc7c501ef14a407bc05301ef2f7c07bc02d01ef24fc070c04b0f91037e11a80df89f6037e1e780df841e037e29d80df967a037e22d84f280b300bc02cc20300b30b1c18b401d81760076037801d805e0076333801d97a60076007801d97d20076039801d8cc20076336801d8cae0076052801d803a0166617805997d6016602c80df97b2037e06f80e18a1a038607a80e197ce038618e80e1872a03860b880e18702038619d80e1818e038622b80e181c203de3a780f7841e03de3af80f7846a03de2f680f780961e42070c02f01c302ec070c01d01c30164070cbd901c303d4070cbe701c3115c070c66101c3199c070cbd301c330bc070c00f01c32fa4070c0a501c3037c070c50d01c30e54070c07301c30c74070c38101c300d4070c10b01c30424070cbf301c3082c070c4d101c32044070c08901c103d607d80f58bfa1cba06fc0bb01bf19b406fc65701bf1ecc06fc73901bf007406fc0cf01bf01bc06fc05901bf00bc06fcc2f01bf02ec06fcbf301bf1ecc06fcbd901bf003c06fcbe901bf082c06fc1b101bf027c06fc7d701bf20b406fc84501bf0cec06fcc5701bf2e0406fc0df102101660178059803a01665f58059821601660848059985e016605d805980de0166007805997d20166333805997a6016633080598cda016632b8059814a0166108805988b2016617c805980b203d628680f581ea03de5f980f782e603de39c80f7910e03de0ae80f7936203de37f80f78eaa03de45780f789a203de2ab80f7810a03de3eb80f788fa0ec207ac2f901eb2f4c07ac07301eb03d407bcbdf01ef211407bc87901ef04a407bc8c101ef02e407bc03101ef02c407bc20f01ef155c07bc08501ef00b407bc23511b103d622c80f5842203d65e980f580e603d605b80f5816603d605e80f5811603d607b80f587ce03d607a81578676055e3d5815797ce24c207bc5d301ef24c45f340f597d603d65be80f58f3603d64d880f5846a03d63af80f5926203d629480f58bda03d61e88be681171164045c21101172f4c045c0830117055c045c75501172554045c3910021016622c8059801e01665f480598cce01665e980598cda016632b80598f66016641680598e72016619d805997e601665be80599702016602c808b811603d640a80f595da03d65a180f5967e03d623a80f587460bb200ec02f003b029400ec661003b199c00ecbd3003b003c00ecbe9003b01cc00ec01d01eb0b1c25b401d81760076336801d8cae00763d9801d8e72007204bc255012f2e0404bcbdf012f1f6404bc2b101ed007604b801d97e60076007801d97d200763d9801d97b20076386801d81760076037801d805e) (q (ReplayFast.packedGroup 6 0xfac04acb75012b08d404ac72f012b0dac04ac04b012b210c04ac173012b00b404ac46d012b2fcc04ac053012b1b6c04ac201012b0f4404ac095012f174419b409597b202565ee809589fa02562748095907e09a2031c66700c72f4c031c01900c70cec031c02f00c70074031c00f00c72fa4031cbeb00c7015c031c06f00c72f64031c08f00c72f9c031c02500c70154031c0cf00c71774031cbc30a25015600e8055805e015603780558cce01565e98055801e01565f48055803201565ec80558676015601e8055814a0156163805580e60156330805581de01563d98055906a0156333805597a60156007805597d201560178055803a01565f5805580ae015653e8055950a0156037805597b20156047805597ce01565e180558cda015632b80558d4a015639c8055958e01565f9805589e6015641f805597ba015627e80558a6e0156134805587ce1b6a00cc01d003300bc00cc06f0033009400cc00f00332fa400ccbeb0033199c00ccbd30033015c00ccbd90033023c00ccbe70033006402ac0cf0499010e2fb8043967a1d7a00cc02f0033003c00ccbe90033007400ccbeb0033199c00ccbd30033015c00ccbc3003301cc00cc2c70033029400cc661003303bc00cc7b300332df400ccaed0033205400cc81b00330f9c00ccb81003313d400cc3f900330fcc00cc03d003301bc00ccbd90033023c00ccbe7003319b400cc657003314dc00cc38500330064021c25500870754021cb4300872fcc021c04300ab13f402ac3a300a900661f380198a6e00665ec801980e60066052801997be006615180198352006603180199086006639c8019829e006600c8bf280c70f9c031c6af00c7116c031c09100c7018c04ac6cf012b146404acbdd012b07042ab403d805e00f6333803d97a600f6007803d97d200f600e803d97d600f602b803d80de00f65ec803d858e1752012c0a5004b00bc012c01d004b003c012cbe9004b199c012cbd3004b2fac012c057004b01bc012cbd9004b023c012cbe7004b2f0c012c2c7004b01cc012c661004b19b4012c657004b12dc012c0f3004b1f1c012c095004b025c012c33b004b2a14012ca7d004b02bc012c3e7004b2e0c012c4f5004b02cc012c025007b11b401ec703007b078c01ec03d01331fa404cc21901331f1404cc6b701331b0404cc743013308d404cc20f01332d0c04cc099017b0a545ef4025804a1b6a059cbd301670c74059cbeb016701cc059c0a50167012c059c73901671b3c059c02d01672fcc059c3df0167014c059c343016713ec3e240af94fa02be54280af801e02be5f480af87f202be1f980af8cce02be5e980af97ce02be18e80af97d602be5e180af80e602be33680af8cae02be05280af815e02ce5ef80b3816602f623680bd903602f601e80bd970602f63e280bd96861eba059ca7d01672a14059cbeb01672f0c059c0b3017b2b1c35240b38cce02ce5e980b3814a02ce05980bd8d5e02f61e780bb80961852057c33b015f199c057cbd3015f003c057cbe9015f2f9c057c31d015f2f64057c2c7015f19b4057c657015f02dc057c529015f02bc05dc3cf017702ec05ec0b3017b11b405ec613017b078c05ec3e5017b082405ec1fd017b08741ae40bb88b602ee56380bb8a7602ee3fe8708816719b4059c657016713cc059cbdd01671ce42c84097805e025e00e8097858e025e333809797a6025e007809797d2025e5f5809780ae025e037809797b2025e04a8097814a025e330809780e6025e25b809787f2025e1f980978f8e025e0798097811e025e5f38097863a025e5e180978cda025e32b80979702025e5be80978fb2025e1f380979036025e57680978086025e06f80978a52025e100809797be025e029809783aa025e070802c812b081c04ac7e7061d023e5f5808f978603d2037c00f00df2fa4037cbeb00df199c037cbd300df015c037cbc300df01cc037c0a500df04e4037c0a300df2f9c037cbeb00df24b4037c13900df080c037c2c700df03d4037c5f30c31015e16380578b6e015e24880578416015e446805788de015e5ec805797ce015e20d80f4804b2f64012c6af004b1ad4012c1770fd10076017801d803a009633380258cae00963368025801e00965e9802597d200961fe802580ae0096012806f927601be5f3806f893605c2012c0a5004b199c012c657004b19b4012c661004b003c012c02f004b0074012cbd3004b2fa4012c2cb004b0ff4012c50d004b015c012c5b3004b1524012c06f004b1164012c08f004b009404ac097012b15b404ac0950167211417c40978cce025e007809797d2025e0178097803a025e05280978cc2025e5e980978596025e1fe80978a1a025e32b80978cda025e02b809780de025e2d980978a92025e22c8097811e025e012809797e6025e29c809789fa025e5ee8097908a0be2047c0a5011f2f4c047cbe9011f01cc047c2cb011f0ff4047c4b7014d00965ef8025817a00962d98025859600965f98025804a023e26f808f8462023e294808f811e22fa012c543004b02f4012c0b3004b16cc012c2cb004b0ff4012cbd3004b01cc012c0a5004b1614012c539004b0244012c5d3004b1204012c4f9004b14a4012cbe7004b0514012c32b004b1dcc012c025012f012428c409597e602565ee809589fa02560e78095897e025607181a280df) (ReplayFast.packedGroup 6 0x465e980118706004626d80118112004201bcbd3006f11f401bc489006f0514143402f977600be5e9802f812e00be0bc802f871600be5ec802f817e00be1c5802f97a600be039802f977600be04b802f95c200be09c802f814600be391802f83c200be5f3802f8efe00be242802f893200be52b802f841e00be599802f870a00be57e802f97ba00be0bc811c804b009c012c019004b199c012cbd3004b003c012cbe9004b19b4012c657004b00bc012cbeb004b2ef4012c025006f0ff401bc48d006f05c401bc05917cd0096013802588320096333802597a60096007802597d2009601380258cae0096336802580320096017802597d6009602b8025804a00de5ec8037918a00de296803797ce00de1268037801e00de5f480378cce00de5e98037814a00de3308037804e00de32b80378cda00de00c8037805e00de5f5803780ae00de012803797b200de46280378a5a00de5f38037872a00de3eb8037977a00de2db803795c200de3d98037970600de5be80378e7200de27a8037952600de0558037820600de0218037816603ca012c019004b2efc012c0a5004b199c012c657004b19b4012c661004b003c012c027004b00bc012c5b7004b2b84012cbd3004b2fa4012c073004b01bc012c459004b0844012c317004b0424012c10b004b2fac012c025006f1ecc01bc3eb006f143401bc235006f00c401bc037008b1bfc022c04500ab24c402acbe700ab0c7402ac04700ab028c02ac7ab00ab0e5402ac95700ab100c02ac12f00ab11f402ac70109a101165f580458422011622c80458b6e01165f4804597a60116045804597e60116443804582e601160478bdc806f16dc01bc211006f0c5c01bc109006f2fac01bcae1006f2efc01bc459006f009401bc3eb006f08d401bc031006f2f4c01bc7d7006f04a401bc147006f2fcc01bcb85006f1ea401bc4f500a900c65e9803180e600c601b8031807200c605c80318062011605880458402011619580458c8e011202acbd300ab116402ac21100ab1f5c02ac08300ab229c02ac5b700ab0c5c02acbeb00ab042c02ac10900ab2efc02ac07300ab2f7c02ac4e500ab02dc02ac08b00ab2fcc02ac17300ab2bd402ac15b00ab0f0c377402f97a600be5f4802f97c200be5df802f812e00be02a802f8b6200be194802f805e018e5ec80638fae0252017cbd3005f2f84017c48d005f16c4017cbbf005f1164017c0bf005f00bc267405597d201565e9805580e601565f08055977e015604b805595c20156031805597b2015602a8099892202664588099894602660a88099812a02665f58099829e026636d80998a5e026629080998b5202665f980998f4e02660b9809984d202660ae8266812f081c04bc07f17d502565f48095892202560398095916202562808095829e02561c3809582ca02563d986a480c72fa4031cbd300c7018c04ac4910531018e22c806397c2018e5df806397a6018e5f4806380e6018e02a8063856a018e103806380c602562d4809597d602565f980958f4e025639c809582e602565ee80958f66023e0ae811e80c72f84031cbbf00c71bd4031c2b500c7081c031c05500c71164031cae100c72f4c031cbe900c701cc031cbeb00c70094031c7b300c726c4031c02f00c7133c031c86900c722bc031c11f00c711f4031cb8500c72f74031c4f500c721e4031c7a700c7155c031cbf300c702140cb403d80fe2faa013c2c7004f0064013c027007b2eec01ec03d00c705e45ec403d803200f6013803d977600f6570803d8cce00f65e9803d801e00f65f4803d80e600f632b803d814a00f609c803d814600f65f3803d94ae00f6599803d8e422faa013c019004f009c01ec5b7007b16a401ecbeb007b2fcc01ecbbd007b144401ec2bb17bd009e16380278032009e01e802797b2009e02a8027807a009e5ec80278032009e5f08027977e009e57080278cce009e5e98027801e009e5f4802780e6009e33680278cae009e05280278576009e248802797be009e5f580278642009e19f8027840e009e37a80278a22009e23780279166009e5f9802797ce009e53080278bfa009e59980278b82009e1c38027915e009e01384d280ab0b3c5f0403d85a600f622c803d803200f65f0803d977e00f6570803d8cce00f65e9803d801e00f65f4803d8cae00f65f5803d864200f6103803d804a00f615d803d892200f64a5803d85ae00f65ef803d8b3a00f65f3803d819a00f65308b32805f2f84017cbeb005f0c84017c7d7005f081c017c459005f2f4c017c387005f0574017cc57005f05cc017c4d7005f17cc017cbf3005f10ec4094025925620b200ec203036100660178019803a006600c8025801e00965f48025858e0096333802597a6009624d8025911a00965ec8025814a0096330802592be00961fe802597d6009603980258cae009602b802597860096047802597ce009618e8025864600962ee802586f6009606380258d4a00965f5802597a600961f58025846a009605d872e803300bc00cc5b7003300bc00cc01d003301bc00ccbd90033003c00ccbe900332fac00cc66700332f4c00cc05700332f0c00cc073003319b400cc6570033029400cc08f00332f9c00cc31d0033009400cc03d0033006402ac33b00ab2a1402aca7d00ab0154031c0cf00c70dec031c5dd00c7031c031c063012b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe336802f8cae00be3d98738804b2fac012c173004b16dc012cbd9004b1164012c15d05ad00761638018802b006400ac011002b0b6400acbdf002b0b7400acbdd002b1fbc00ac2e3002b16dc00ac013002b0b7c00ac667002b2f4c00ac00f002b2fa400ac073002b198400ac66d002b195c00ac0a5002b005400ec01d004b12dc012c50d004b042c012c2f7004b0d6c012c20f004b1934012c3b9004b1d7c012c235004b0574012c025005f2314017c0f5005f1d5c017cbe7005f0dcc017c31d005f012c017c843005f226440840258b6e00965e9802580e600965ec80258062022a00ec015003b006400ec011003b0b6400ecbdf003b0b7400ecbdd003b1fbc00ec5b7003b004c00ec00f003b2fa400ec66d003b1ecc00ec3fd003b0fe400ec01d004b2314012c025005f0bdc017c0f5005f2f9c017c46f005f0cec013c40f1701009600c80258022009616c802597be009616e802597ba00963f780258026009616f8025801e00965f480258cc2009633680258cae0096052802581e600961ad8025841e00961dc8025846a00960ba8025848e0096233802596ba1b6a00ec00f003b2fa400ec7b3003b006400ec5b7003b004c00ecbd9003b116400ec513003b0e1c16b4015858e0062009c013002b2f0c5f540138022004e00c80138cce004e5e98013801e004e5f4801380e6004e33680138cae004e2db8013802600561638015841600562488015918600561c3801597d600565d58015993200561b38bf280270064009c0110027199c009cbd30027003c009cbe900271984009c66d0027195c009c0a50027004c00ac3fd002b1c9400ac48d002b143400ac171002b2fac00acbe7002b005400ecbab17e5005616c801597be005616e801597ba00563f7801597d6005616f801596b600565b980159182005623380158dd200561b380158ebe005635f8015925e005649080158bd61e02009c01900270044009c2df0027003c009cbe90027004c00ac01d002b2fac00acbab002b326400acbf3002b0b6400ac2dd002b2f7c00acbdd002b009400ac027002b042c00ac2f7002b00bc00ac8c5002b005401cc3b700732bb401ccb5703dd005600c80158022005616c801597be005616e801597ba00563f780158b6e005622c801583a600565bf8014805f0064017c011005f0b64017cbdf005f0b74017cbdd005f1fbc017c2e3005f16dc017c667005f2f4c017c00f005f2fa4017c073005f19b4017c657005f0294017cbd9005f022c017c459005f00e4017c367005f107c017c387005f2dfc017c95d005f22bc017c407005f1344017c77d005f129c0304027803a009e2db802784160c2a012c2c7003100765e38bea8033006400ec011003b2f8400ec2e90de900665f08019978e2faa008c0190023003c008cbe90023199c008cbd3002301cc008c65700230094008cbeb00232eec008cae100230074008c3fd00230114008cbe700230044013cbd9004f2964013cb33004f1704013c48d0a15004605280118cce00465e98011803a0046007801197d200461fe80118cae004600c801195c20046012801197760046330801180e6004601380118cda0046017801197d6004630e8011808a00465f38011864600464af80118b6600460088055814e01562318055808e01560518055836201565f9805592ba01560c0805584da015200ec011003b006400ec0a5003b003c00ecbe9003b199c00ecbd3003b01cc00ec027003b195c00ec66d003b009400ec02f003b2fac00ecbbb003b2b8400ec01d00af2f6402bca5900af2ccc02bc04300af1ecc02bc3eb00af2bd402bc1b300af069c02bc0f500af2fcc02bc5cb00af0dac02bcbe700af16ac02bc84300af142c02bc1d103610076008801d80320076052801d8cc20076007801d97d20076333801d97a60076039801d804e007632b801d8cda0076012801d805e00765dd801d95c20076037801d951600765be801d8f66007625b801d814e00765f9801d8b560072008c0190023003c008cbe90023199c008cbd3002301cc008c65700230094008cbeb00232eec008cae10023004402bc3fd00af011402bcbe700af015c02ccbd900b3296402ccb3300b3170402cc49b0a15015e5e9805780e6015e05280578272028a02acbdf00ab14a402ac23500ab0cd413d404597d6011652b8045925a01162e08b328023199c008cbd300230064008c657002319b4008c02500232fac008cbbb00232b84008c011008b2f64022ca59008b2ccc022c5c1008b24b4022cbe7008b252c021cb8300871cc436740118032004605280118cc20046007801197d20046333801197a600460398011804e004632b80118cda00460128011805e00465f5801197760046570801180de00464ad80119516004606280118efe00463cd80118f66004611a8011896e004628680118212004601880118022010e52c804381ea010e599804397ce010e1c2804395fa010e0518043830e09e2008c0a50023199c008c657002319b4008c6610023003c008cbe900230064008c02700230094008c02f00232f4c008c073002312dc008c30700230c24008c10b00230424008cbbb0023029c008c45900232b84008403788422f7a008cbf300232f4c008cbe9002301cc008c0a50023020c008c105002300dc008c17100232f9c008c0110087295c021c59d1665) (ReplayFast.packedGroup 6 0x2fa4021c0790087010c039c52300e70614414406f938201be49386a480d72fa4035cf9500d70d7c11140638c36078202bc05717b5013e15b804e80c32a2414d405985362fa202bc00f17a901565e78bea80a70a24753404597b20116232804598660652021c49900871214291404197b2010623280418322010609d85228073111c01cc453006b21ac3e040318f6600c63e2800380061ce2017c5b717e100b654b88ea804f1ecc368402597c20096165830a803b116c12e401b877e006e26b801b97d2006e19d829a8033032c361401580e2166a009c4a9004500460938248801f003c008cbe90023199c008cbd30023004c008c01500232fac008c01100332fc400cc3fd0033195c00cc5b50033123400ccae1003305c400ccbe700332ef400cc3e1003313b400cc5c10033116c1d54015802200565f8801595c2005633680158cae005600a80198032006e5f9801b8736006e107801b966e006e5c1801b93622faa00cc0190037004400dcbf100372b8400dc0150037029400dc00f00372fa400dc66700372f4c00dc0730037004c00dc657003719b400dcbeb00370f8400dc25f0037149c00dc5ad0037170400dc043003726c400dc3eb003721c400dc39b003706cc00dc5cb0037239c00dcbe700370c7400dc1710037012c00dc33b0037122400dc841003700b400dcb85003701ac13a4019802200665f8801995c2006600a80198cae0066336801987c200663d98042802b004400acbf1002b2ef45f54013801e004e5f48013814a004e33380138cae004e33680138cc2004e0088013802600565f9801597e200565f080159766005600a801987fa00665e9801980e6006624680198032006e286801b8df6006e5ef801b97d6006e39c801b82e6006e0ae801b8992006e294801b846a0faa00cc0110033004c00ccbf30033195c00cc66d00330b4c00acbf1002b2f8400acbb3002b2b8400ac39b002b083c00acb37002b2e0c00ac9b117d5004e0528013801e004e5f480138cce004e5e9801380e6004e0098015802200565f8801595c2005600a801982f2006625c801997b200665f380198272028a00ac011002b2fc400acae1002b004c00ac00f002b2fa400ac321002b081c00ac657002b097c00ac3e1002b116c00ac5c1002b0e1c00ac4910dc9004e5f080138022004e5df8bf08023199c008c657002319b4008c6610023003c008c0190023004c008c01500230074008c01b00232fcc008c02500232f64008c0a500232fa4008cbd3002301cc008cbeb002305cc008c011004f03d4013cbe7004f0c74013c027005f1ecc017c9b1005f0fac017c50d005f0dac017c387005f142c017c11b005f0e04017c0c7005f00bc018c5cb00631d7c018c78917b900be5e9802f863a00be025802f908600be016802f921e00be073802f80d61f2a013cbf30e710096052802597d2009601280278e72009e3d980a6804b2fac012cbd3004b01cc012c0a5004b12dc012c0f3004b1ecc012c7fd004b24b4012c459004b2f9c012c31d004b011c012c02d004b0cd4012c0530f89006e00c801b8022006e16e801b97ba006e16c801b97be006e052801b8cc2006e007801b97d2006e333801b97a6006e00e801b97d6006e00a801b8026006e16f801b8cda006e32b801b803600961fe802592be009646080258c9a0096367802586d600965b38025925a0096233802597ce009619180b48037006400dc01100370b6400dcbdf00370b7400dcbdd00371fbc00dc5ab0037003c00dcbe90037199c00dcbd3003701cc00dc01d00372fac00dc0150037004c00dc2df003719b400dc6570037006c012c025004f00bc013c2f7004f03d4013cbe7004f009c018c9b1006321c4018c3b90063155c018c75f0063108c018c75100630e14018c3c900630f9c29b402785b2009e5ef802785ba009e5ee80278fde009e01380318a2600c619d8031950a00c653e8031959a00c6563803184a200c630984f2805f0294017c66d005f1984017c00f005f2fa4017c011005f0064017c013005f0054017c01d005f006c017c2d9005f2f7c017c2dd005f2f74017c7ef005f2fac017c2df005f03cc017c7c7005f2304017c027005f1ddc1dc402585b200965ef802585ba00965ee80258fde00962d5802597d6009654580258e1a009601380259362009643880258aae009607a8025884600965f38025870a009629b802587ce1b6a00dc019003716ac00dc0a50037198400dc00f00372fa400dc66700372f4c00dc0730037007400dc0150037004c00dc011003719b400dcbd90037009400dc959003500965ec802585b200965ef802585ba00965ee80258fde00962d5802597d600963d980259362009625b80258aae009617b8025884600960428025870a0096335802588b2009610a895c803b0b1c00c401b85ba006e5ee801b8cda006e5be801b9702006e3be801b8aae006e211801b88b2006e1c28214802b195c00ac01500372fcc00dc66d0037029400dc6610037003c00dcbe90037199c00dcbd3003701cc00dc0190037007400dcbeb003705cc00dc5b70037004c00dc0110037009400dc02f003712dc00dc50d0037042400dc10b00370bdc00dc0f50037057400dcbe700370c7400dc45700370e0400dc4d1003700d400dc0890037021c00dcbf50037010400dc02d0037006c1ac402f8026)) (q (ReplayFast.packedGroup 6 0x80c0f7c2c70f0d078e102818997e206265df818984ba062622d882c82d31ecc0b4cbf102d32efc0b4cbdb02d32b8410d40df8f66037e54080df904207ea013cbdb004f2fc4013cae1004f2efc013c3e1004f022c013c8d5004f0b94013c4b9004f2f64013c455004f116c013c205004f009c06fc0cf01bf0b4c06fc2bb01bf0a6c06fc36d01bf006c06fcbdf01bf2fa406fc51701bf2cfc06fc49101bf2fcc06fc5a101bf21cc06fc90901bf089406fc7f701bf21ac06fc41501bf1b6c06fc5530c21033e3e380de804f0814013c7b3004f2df4013cb89004f0b4c013c581004f0dd4013c027019f033c0b4c29902d3069c0b4c1c102d311b40b4c4ff17a5041625b8105939e037e5be80df9712037e24780df86c61612067c8b1019f2fa4067c29b019f078c217408b8116033e5f080cf858e033e105830a814f2fc4053cae1014f23ec053c341014f1f4c053c04d014f116c0c8408b97e2022e5ed808b8412022e0fe808b97ce022e570808b97d6022e053808b97b2022e04580cf83de033e5ea80cf801e033e47d80cf8666033e1de80cf97a6033e3b180cf849a033e19080cf8c1e0a6a045c0a701172f64045cbf101172f6c045c209011707f4045cbe701172b84045c08b019f0b4c067c2c7019f0aec067cbdf019f2f54067c333019f033c06fc94717a5022e053808b97b2022e5f5808b97e2022e5ed808b8412022e0fe808b97ce022e570808b8f8e022e5ea808b801e022e1de808b8db2022e0b5808b8676022e5f8808b97b6022e570808b84ba022e22a808b872e022e04580df83f6037e5f480df90b6037e06f81058c0e2f4a053cbf1014f2f6c053c209014f2b84053c217014f029c082c2d3020b0b1c082c2bb020b0db4082cbdf020b2f54067cbdb019f003c067c6f5019f216436c40a797b6029e5f880a795c2029e10480a7842e029e5f580a78f8e029e5be80a78af6029e05380cf840a0622053cbf1014f0824053c1fd014f2f9c053cbdb014f2b84053c217014f07bc053cbeb014f1f1c053cb7d014f2e24053c0a7019f2f7c067c0cf020b2f6c082c203020b077c18b40cf97b6033e5f880cf95c2033e5f580cf8f8e086a053c57b014f2fac053cbf1014f2f6c053c209014f2b84053cb3f014f0414053c52b014f0f84053c0a7019f0e34067c299019f0e54067c169019f2f4c067cbe9019f033c3984105820a2062053cbeb014f2fc4053cbdb014f2b84053c319014f1fdc053c6d9014f1b6c053c243014f31e4053c0a711b5086e5f5821b8642086e47d821b95a61a9210bcbeb042f2fc410bcbdb042f082410bc1fd042f2f9c10bc33b042f085c10dc2c70437086c10ec205043b1eac10ecbe9043b324c0c4421b97e2086e570821b8642086e56488fa842f2fac10bc7c7042f0cec10bcbf1042f2f6c10bc209042f2b8410bc217043708140c4421797b6085e5ea8217827a085e3e9834e84132ef45f541fd97b607f65f881fd95c207f60fe820997b223520fecbdb03fb2fc40fecae103fb23540fec20503fb2fc40fecbdb03fb14ac0fecae103fb2f540fec00f03fb04f40fec2eb032107de3f786d883df1ecc0f7c57d16f9078e03881e397a6078e03b81e38f8e1a1a0eecbf103bb2f6c0eecae103bb003c0eec3d703bb0ef40eec71b04b90626295882c81bb062406e41d988da0d820eac20f03ab198c42841c38092070e02381c2837f0e140dfc8b30dd506560ca81be83a724dc0df41d18aea06fa0e7c4d9039f310426841c990f21bd20e1c36917a506fe17a81bf810a0fa20ddc10f03771cb434d41a3870e11ca0cbc0490d3506561e58bf2832717bc0c9c5fd02e32f4c0b8c17117cd06160768be6822f045c1d8417782ee2f820c0c38501d905de3eb86f882eb0e1c352416f97aa04d62fe8135826a1cba0b4c387122d05965f8816596fa05962768165867620720b1ca6102c725345f3415986ba15520abc97102b100a6014815682b7086c7124159852e25b20abc58912d904be149896e825315ac4b74127870a1cea08fc5a9037504762d5898281a7034c488411b91ca2faa085c5db17b502c65dc80b0815f02bc5ea406f978a01ba084c0c91045041632d83c482071f5c41240fb8bde1b8a07bc047113903ce2368436810f122c0434089810a0222077c2070ed903b629b8bf081c30ba447640df81da2f5a067c6750e9503363f380cd97b203363ef80cd840e033602480cd8dc603360c880cd883a03365e980cd80e20372063cbd9018f1a6c063c0490cd502fe7ba80bf90063da205ec28f12e902ee0b9816881732f7c05ccb3f0e2102de5f980b78cf602de2ab80b782e60e8205ac23f12d102ce5ee80b38a4602ce40f821280a7358c029cd6500a70764029c67d041d005e71d801780a6005a058c887117102be33f86a081571f7c02f40a78bba2f4a051cbe101471f5c051cbd90147081c051c0850147015c051c42501471a6c051c76d014711b41de40018c8a000600080a38ffe3e2a04ccbeb01331a2404cc67b0133155c04cc3eb01332e0404cc1c10d9d02162d78085810a2fca04bc927012f2e4436a409595c20ef2047cbf110c1005e5ef80179dbe005e19c80178c6e005a037c06f17d5014e02985c281172a04045ca910431022627a80898aca2e12043c14f089902165d68085974e25fa041cc9317d101ce4e088fe8087) (ReplayFast.packedGroup 6 0x374074c46d01d31c34074c19105d503765ed80dd97aa037600780dd80860ef206dcbd501b72f6c06dc0db01bb2f6406ec70d01bb010c06ecbdb01bb003c1de40db81ba036e5e280db97d6036e23b80db920e036e17480db84220c5a055c14d01572f7c055c22d015720cc055c1410157228c055c28501571454452404397aa010e5ed80438fbe010e5708043808602ae06d80ab97b202ae38680ab86e6033a021c0e90087010c055cbdb01570624055cbd501572f64055cbeb01572f14055c93b015702ac0d3c91f034f2f9c0d3cbf3034f2f740d3cc5302390626021818997b60626570818987ce06263ef8189978a062622c81898a72062645988b8820b2bbc082c7ef020b1fe4082cbdd020b047425940e98fbe03a65e2832080872f54021cbdb00872b84021c04301d3036c074c0cf01d32f6c074cbd901d31c34074c7df06e5036e1f382d080872f7c021cbdb00872b84021c3e700870374021c7df00872f14021c0e900870ca4021c72900870384021c90700872f54021c00f008701bc021c6a100871a6c021cbe900870414021cbe70087314c021c3cf00870f44021c0ed008714a4021c04301b72f6406dc70d01b70d1406dcbd301b715dc06dc31d01b708b406dc83301b70aa406dcbdd01b7071406dc50301b70fb41ae404397b6010e00780438d42010e02680438086036e23680db8e1a0642021cbdb0087003c021cbdf0087010c06dcbd301b703ec06dc1c501b715dc06dc22d0551010e5f4804397b6010e00780438272010e18e804381f6010e1ab8043833a010e1f6804381b6010e02181898aee05c64198bdc820b2f6c082cbd5020b003c082c69b020b03d4082c93b020b21bc082c601020b11640c840e997aa03a65ef80e981d2041606e8105978a04165ed8105801e0416483810585d20416082817197ce05c61e7817187a205c635081718a5205c6389817197b205c638681718aee05c61168171906605c6154817197ba05c60de88c6820b1c4c49d40e98fbe03a65e2832081bb0b1c06ec47717d5033e1f380cf95c214c2052c0dd0335020e38a889280c701e4031c48503c1009e013806397c2018e163806384160c2a013c02700c70294031cbdb00c72fc4031cae100c72efc031c063010703a4041c2bb01070ef4041c6d901072f7c041c46d010705ac041c25d01071154041c45b0107076c041c21901070624041cb3f01072fa4041c9510107020c067c8bb019f225c0b84083814a020e5ec8083840a020e175819080c7009c031c08300c7033c031c06317d5037e4e488bc80c72fc4031cbbf00c72f6c031cae100c723ec031c45b00c7018c06fcbe701bf037c082c807020b2fa4082c9c1020b0a6c082c847020b123c26740df840e037e105832080c72fc4031cbbf00c72f6c031c0a500c72b84031c8d500c70ef4031cbd900c711b4031c20500c722c4031cbe900c70a6c031c92500c7123c03140cf97b6033e01380cf819e037e5f580df97e2037e57080df97b2037e1d480df977e037e25c80df814e2f9a067cbf1019f2f6c067cae1019d022e1168bde81072fc4041cbdb0107009c041c0a501072b84041c33b0107020c045c08b01bf2f6406fc0df020b184c1de40df97e2037e5df80df840e037e105832081170cec045cbf101172f6c045cae101170ea4045c205011722c4045cbe90117324c0f1408397e2020e5df808397b6020e013808395c2020e12e808394b2020e564808397b2020e1d48083869e020e1018320804f009c041cbe101070b1c041c20b0615009e045802797b6009e5f8802795c2009e5df802797aa009e007802781be009e0418027804e041645d810597ce041612e8105877a041619981058e0604165e98105872e04160388105849a04160c48104819f0d045f540278106009e06f802797aa009e045802797b2009e01380cf819e2faa0b4c141041d033e5f880cf97b6033e00780cf95c2033e1de80cf8db2033e0b580cf82d2033e09e80cf977e033e47d80cf814e033e22d80cf83b6033e22a80cf900e033e10c80cf819e069e0c48be8804f020c013cbe7004f009c5f5418985a6062615d81898eb22f7a0b4cbf102d32efc3e9408397b6020e5ea8083801e020e5f8808395c2020e041816997b205a60b4818984ba06263b183bc82d32fc40b4cbd502d32f6c0b4c08302d3003c0b4cae102d30ef40b4cbeb02d32f640b4cbdb02d30cec0b4c8350581020e19d808397b6020e5ea808397e2020e5df808395c2020e09e808382d2020e5f380838312020e5f58083814e020e3d58083803a020e041882c83132fc40c4cbbf0fa505a619d816981be05a65ed816997aa05a6007816997e205a65df816995c205a61f08169897205a60ee816984ba05a65408169840a05a6424816997d205a61c3816980f205a646d8169875e05a636c816997d605a60c4816997be05a63fc816982ba05a60d383ea81bf2fc406fcbbf01bf2f6c06fcae101bf1ecc06fc0df02d32df40b4cbeb02d30ff40b4c58102d323ec0b4cbe902d31a940b4c40102d3116c0b4c18902d30a2c0b4c2070641037e5ed80df97aa037e00780df97e2037e5df80df95c2037e06f816982d207be5ec81ef877a07be38181ef872e07be47d8bea82d32f6c0b4cbf102d32b840b4c33b02d31ecc0b4c13d02d3078c0b4ca8902d305a40f7cbe903df))) (q (q (ReplayFast.packedGroup 6 0xe402fc00900bf003c02fc2eb00bf061402fc10f00890136394804d97e201365ed804d8fce01360bc804d917201365ea804d826a01361a2804d97ce01365e9804d81da013645b804d8576013603c804d8cee013602f80dc80972fa4025cbc500972fac0394005800a2f52004c2bb001301e4004c67700d100160218005978a0016025800597b600165f580058fa6001602b8005807a00165ef800585760016570800597e20016577800595da00161f38005815600165f3800588c60016026800597e6001600280098162002644380098fce00260a6800997a60026037800997d2002603c80098176002607880098a6a00261c28009816e002627880098dda002606680098e5a002609d800881e30f3c078c3d101e300c4078c3ef0fb902ee15d80bb80f202ee33b80bb8fce02ee5ed80bb80820baa002cbdb000b2b84002cbf1000b012c002c0ab000b2f9c002c463000b010c002cbc5000b1f4c002c057000b00f4002cbdf000b0aec002cbdd000b001405dc0bb01e301e4078c67701e3010417540bb97d201ba002cbdb000b2b84002cbf1000b2f14002c005017716dc0bc406990d60372026cbdb009b2b84026cbf1009b012c026c0ab009b2f9c026c043009b2f14026c7d3009b0014026c057009b00f4026cbdf009b0aec026c1bd009b16ac026c7e7009b1bd4026c14d009b01bc026cbd3009b0134034c6a100d31a6c034cbe900d303ec034c07900d319dc034c1c500d301a40b84005809600160218005807a00165ef8005857600165ed800595c200165f8800587ce00165e2800597aa00163e9800581760016231800581da0016067800580de00160268005800a03c65f480f1808a03c60c880f180f203c633b80f1821e21aa05dc04b01772f5405dcbe701572f14055cbdb01571f4c055c00f01572b84055cbf1015721bc055c2eb01571a6c055c5fd015711640c8409b83c2026e245815880972f6c025cbc500972f64025c7e700971be4025cae100972fc4025c5b70095017e099805f829e084a025cbc500972f64025c7e7009722e4025c2e900971be4025c03d00972f7c025c2bb0097082c18b400597b600165e280058fce00165f58005917200161748005807a00165ef800585760016570800597e200165778005879e0016629800587a200161a2800580e60016294800597a600165f4800586a20016038800582ea00163678005800a012e5ee804b89fa012e5f9804b8062012e5c8804b8982012e078804b8676012e24d81f0800b2f6c002cbc5000b2fac002caef000b2b84002cbf1000b00f4002c7e7000b22e4002c0b1000b220c002c0050097003c025c34500971a6c025c84d00972f4c025c9b10097012c02fc2590d4900165ed8005801e00162f18005879e00160398005868a001635080058d360016426800597d200165e9800581560016002805f80f2017e04d805f8aee017e2368842807b2f5401ecbdb007b2b8401ecbf1007b02ec01ecbd9007b062401ecbc5007b017c01ec729007b2fac01ec00f007b041401ec309007b00f40eec51103bb1bd40eec8dd03bb2fcc0eec8b303bb168c0ee410595c204165f8810597b20416231810587ce04160768105870a041645981058dea04160268105820a078e0e2819083132f6c0c4cbc503132b840c4cbf10313017c0c4cbe7031306240f1c30903c714440f1c5a917e506265ea818997d60626496818997b606265e2818995c206265f88189817606265ec8189830a062645981898dea062645c81898e5e06264378189858e03320c2cae1030b2fc40c2c459042902ee02f80bb97b602ee57080bb97e202ee1f380bb978a02ee3f380bb82f202ee45c80bb861202ee5ea80bb826a02ee459818480bf2f5402fcbc500bf2fac02fc18900bf2fcc02fc51100bf0b1c02fcbdb00bf2b8402fcbf100bf017c05dc00f01772bb405dcaef017721fc05dcb39017702ec0f1c1c503c7033434d41c588da15da0c4cbdb03132f140c4c189038b2b840e2cbf1038b07140f1cc6d03c716ac0f1c8dd03c71bd40f1c1bd03c7168c0eecbdb03bb2fac0eec00f03bb1a840eec2eb03bb078c0eecbdb03bb2b840eecbf103bb1f9c0eec00f03bb2f140ee41e3978a078e3fc81e390b2078e27581e38d1a078e1f581e39702078e56686a483bb1f4c0eec57703bb11b433541c597b6071657081c597e207160c481c5837a07165e281c58fa6071600781c5838a077616381dd87c607765ee81dd83ba078e066869a83bb11b42ed41c5831207165e281c591ba07165ed81c595c207165f881c597ba071622c8326837b2fac0decbc5037b01fc0dec8b9037b0b1c0dec5ab034f0ba438940bb97e602ee3fb80bb8ff202ea0c4cbd903131f9c0c4cbdb03132b840c4cbf103132fac0c4cbc5031301fc0c4c05f03130b1c0c4c8b903132fcc0c4c87903132f740c4c20b0c6105365ec814d82720d5206ec2bb01b903a617480e985b209ca06ec07901bb07ac06ec93d03c1036e3fc83ea80872f14021cbdb0087010c06dcbf101b72b8406dc4b901b72f9c06dc0db01bb2f5406ec25d01bb0c0c06ec45b01bb296440040db8fbe036e5e283208087010c06dc5b701b72f1406dc7df0641010e5ed80438086036e5ea80db801e036e06d80dd97b2141a06dcbdb01b72f1406dc0db01bb2f5406ec00f01bb1ca406ec45901bb) (ReplayFast.packedGroup 6 0xe601c808197b2020622c808180de02065f3807b97aa01ee350807b908e01ee434809880df2fac037cbc707f500e62368039916200e65f4803997b600e6570803997e200e6577803995da00e65ea8039801e00e65f58039978e00e630980398e2a00e619d8039891600e623f803997a600e64758039807201be27a806f809601be00a806f966a01be5f9806f8d3601be08f806f8ec203a2021c06300872f6c021cae100872fc4021caef00872fac021cbd50087003c021cbc700870014021c6a10087010c037c06900df2f64037c45900df0bac037c05f00df0104037cbf300df15dc037c3ad00df11fc037c14100df128c037c17300df0cf45f4406997b601a65ea8069801e01a65f58069800a01a657080698d3601a6350806997e201a65778069978e01a61a280698bfa01a65e9806997ce01a622b8069929601a64238069900e01a6434806997d201a647580698d9e01a60d78069838201a61078069828215da021cbdb00872f54021c00f00872b84021c69b0087018c021cbf1008711b4021c8b100872fa4021c04300d32f64034c45900d30bac0c8404397d6010e5ed8043801e010e5e380438ec2010e2fe804380fe010e45c804397ce010e463804388ae010e0218bde80c72f6c031cae100c72fc4031cbeb00c72f54031c00f00c72f1c031c00500c70b1c031c2bb00c70c84031c6f500c72f7c031c87900c721fc031cbdd00c72fcc031c69b00c7017c031cbd900c71d84031c34500c717f4031c57700c72f4c031cbe700c72164031c45700c7252c031c17500c721a45c0405f95c2017e5f8805f88b20c9a026c1db043100e65ed803997be00e65ee80398fde00e643c8039807201362ed804d88da013638a804d97a60136038804d8aaa01361a3804d8e22013605c804d8dee01365a1804d809a017e10c805f9612017e12781f4809b2f74026c879009b2cfc0eb404b8576012e5ed804b8e06012e38a804b8e2e012e309804b97a6012e10c804b8916012e038804b846e01ea021c8b300870854021c6d90087216407f40398fee1aea002cbd5000b2f6c002cbc5000b2fac002c005007300e4021c34100872f64021c4b900872f9c021c13d014d00e60258039978a00e65ed80398072010e3948043800a010e5f58043808601365ea804d801e013609e804d8db201361de804d80be0136031804d80d20136026806f97ce01be231806f90020baa026c92d009b1cbc026c627009b01240264069809601a65ed8069800a01a65ea8069801e01a636c806980be01a65e28069827a01a61908069819a1a6a031cbdb00c72f54031c00f00c71da434d404b97b6012e002804b97aa012e007804b80960ef201ccbc50073001401ccbeb007300e4031c4b900c72f9c031c05700c72f6c031c3bd00c711b4031cbc500c70d04031c0a717b101860c882ea809b02940c84039808600e65e2803997b600e602680398fa600e6002803997d600e65ea8039801e00e609e80398db200e602f8039869e00e60348039811200e601c80618b5601862d9806185fe01865f9806180c2018e5c280639672018e5f4806397be018e01b806380c601be116806f81ba01be0d0806f819201be059806f816201be066869a80731f4c01ccbdb00732f5401cc13d00730d3c01cc6f5007305e401cc03900df2df4037cb8900df168c037c61700df2fcc037c09717d100e601c87c680d32f14034cbdb00d30134034c00500d32f54034c13d00d3003c034c6d900d3017c034c06900df1c4c037c2e900df22e4037c0cd0d3501a65ed8069978a01a60218069809a01a6002806997aa01a600780698db201a602f806980d201be3e9806f827a01be1a7806f97d601be37a806f85d201be0378081807202065be80819712020627a808190b2020601b808197be02060d48081845a02060d080818a1e02063f5808181a202060f08081892e0206345808197ba020641986a080732f6c01ccbd50073003c01cc6d9007304f401cc7d3007326c401cc9bd0073270401cc35100732fa401cc0d10073185c01cc0630073078401ccb850073216401ccbdf007300e4040c08101572f74426406f978a01be5ed806f808601be026806f80be01be3e9806f800a01be5ea806f827a01be1a7806f97d601be3e3806f96fa01be30b806f97d201ba034c7e700d305e4034c1a71171017e5ed805f97aa017e007805f800a017e5f5805f978a017e169805f858e017e15d805f8dea017e5ef805f85d2017e46e805f9166017e42c805f8ff2017e277805f9706017e1f5805f8d1a1a82026cbc5009b2f64026c179009b16dc026cbc5009b2f64026c179009b1f9c026c8b9009b0ba4026c2c7009b082c18b404b97b2012e5ed804b978a012e0bc804b8c1e012e5ed804b978a012e5ec804b82f2012e002804b97d6012e030804b918a2fa201ec31b07d9001601e800597be001602180058096001603c800597b60016570800597e200165e28005800a0136394804d8576013633b804d809a017e184805f82f2017e5ec805f8072017e190805f8dea017e02b805f97aa017e5ec805f97b6017e350805f8d36017e175805f819a017e020805f82e20712026cbd5009b00f4026cbdf009b010c026c04b009b01e4026cbdb009b2b84026cbf1009b2f14026c005009b1ca4026c2bb009b19dc026c3e7009b013402fcbd900bf)) (q (ReplayFast.packedGroup 6 0xbaa040cbdb01032fac040cbc701032f54040c00501030204052c5b7014b0024052c321014b1eec052c5a9014b2fcc052c19f014b2f74052c511014b006c052ceb9014b1d3c052cf17014b3194052d063014b410c052caef014b2b84052c053014b4164044cbd90113059c044cbf301131e94044d00501133864044cbdb01132f54044c00f011335e4044c69b01130bac044c06f011303bc044c04101132704044c9c5011321bc044c1d301132fa4044cf9501133694044cf6901130d940f94081803602065ec808197aa02065ed8081801e0206040808997e202265708089803a02261758089877a022623681908103006c040c08101132f6c044cbd501132f64044c00f01130bac044c66b011311b41de40818012020600d8081810202265f48088812f2f9c04bc047012f0c742b3408997b60226002808997d602265e3808997aa02260078089813e022602f808997ba0226577808997b20226350808985d602260448097828e0262044cbeb01132f6c044c00f01132f1c044c6f5011320cc044c089012f1c742bb4089800a02265ed8089813e02261df808997d602260cf808997e6022624f8089894e02265e38089864202265ec808997a602260a2810281030024040ca9701032f6c040cbeb01030014040cbc701032f54040c00f0103006c040c09f0103017c040cbdd01032bbc040c0990d41017e577805f97b2017e02f80818d420206175808197e60206335808188da02060138081870e02061b5808182e602060a08576804f133c013c4d1004f039c08b401b8012006e5f5801b97aa006e5ed801b801e006e5e3801b82ee006e00d80278b6e009e5f8854a80372f6c00dc00900371c3400dcbeb00372f5400dc00f00372f1c00dc01b004f2fc4013cae1004f20bc013c3e1004f1a84013c165004f06cc013c14107d5006e5ea801b8012006e5ed801b801e006e283801b97aa006e5ed801b8012006e04f801b97d6006e5e3801b8fae006e45c801b82ee006e00d802797ba009e43c802797be009e158892880372f6c00dc8c7003722d410a400997d600265ea800997b600260078009978e0026004801b8036009e5ec8027804e02062d880818b6a02065f880818642020657080818d36020600e8079827a03ba013c005004f0024013c48f004f006c013cbd9004f2fac013cbc7004f009c03cc45900f3135c03cc07b00f301e4040cbe901032704416407b800a01ee247807b899e01ee5f5807b978e01ee5bc81748037002400dcbeb00372f5400dcbdb0037003c00dcbc70037018c00dcbe70037006c03dc5b100f716d403dcbf100f70c8403dcae100f71a6c03dc76b11f5006e002801b97d6006e5e3801b891e006e013801b88ae006e237801b97d2006e4e0882c80132f54004cbdb0013003c004c009003701ec00dcbd9003704f400dc01b01030204044c01d01130bac0c8408197b602065ea808197b2020609e8081801e0206632808183220baa00dc07b00372f6400dc00900372fac00dc0050037009c00dc4590037006c040c079010302045f4407997b201e622c807997aa01e65ed8079827a01e60078079892201e603c808983ce02261d6808985d612b2040cbd901030014040c45901032fac040cbc701032704040c29b01030cec416407b801201ee5f5807b97aa01ee5ed807b801e01ee031807b97ce01ee03d80818072020647d80818d3602063b383bc80732fac01ccbdb00732f5401cc00f00732f1c01cc5b7007316a401cc6f500732fcc01cc87f00732f7c01cc039077901ee5f5807b978e01ee002807b804e01ee22b807b900e01ee5f4807b938201ee14d807b867620b2004cbeb00132f54004cbdb0013003c004cbc700132bbc004cae100132fc4004c00900f7319403dc5b700f716a403dc32100f71bd403dcbf300f70ba403dc87f00f7067c03dcbdf00f72f7403dc2bb00f7012c03dcbd900f701ec040cbe901031244040c8b10103128c040c46d010304ec040c12b010306a4040c51f016501ee5ed807b97b201ee577807b97aa01ee007807b938201be34d806f808601be0e280ee80972fcc025cbf100972fac025cbd500972f6c025c00f00972f1c025c06300972f9c025c04b00df2fa4037c49100632fa4018cbdb00632f54018c00f00631a6c018c5ed0063064c018c3cf0061012e5ed804b97d6012e43f804b97be012e01c804b97aa012e007804b978e012e4e0804b8aee010e350804382821ce201cc2bb00732f6c01cc46d0073012c01cc613007322c401ccb3500730cec13f400997b60026570800997e20026577800997d600265ea8009801e00265e38009800a0026021800997ba002601c8009810200265ec800988b200262fd8009821600265ef800980de00265f480098922002616b8009801201ee439807b91be0572037cbdb00df2f54037c00f00df010c037cbdd00df0014037cae100df2fc4037cbeb00df0204037cbd900df1164037caef00df2f1c037c9c100df01bc03dcbe700f502065ee8081800a02065ed808195c202065f8808197d602065ea8081801e0206031808197ce020622b8081978e02065778081900e02065f48081938201ea031cbd510cd00e65ea8039808600e65ee803980c600e65ed803995c200e65f8803995de00e65f58039801e00e65e38039800a00e62368039916200e65f480399382) (q (ReplayFast.packedGroup 6 0x27140b240d181a22f5a073cbf101cf13b4073c8e90c0503760bf887c8187030c09f40d18bae1aaa067cbd7019f10ac067c9cf019f1ee42aa40cd97ae03364e7889481872f5c061c9cd0187198c35440bf81862f7a05dc52301770e9c05dc123069102e65eb80b9830602e60c680b98ca6224205bc47f121102ce4e6860a816316a421e40ab824202ae0848212814f0214053c25717d50296182832081473d8405f409f80a2027e096869881332f6c04cc7170bcd022603a8089915a2f4a040c4e1010330f414f407b92361b7203cc87f117101be0028be080db06bc35140698fde01a65ee806985ba09b2030c05f00c3083c030c1b51121017e0d786a080b31fe4328404197b2010622c8041840a0102029c3e70779012e281896280730f9c2834031873a23ca016c46d0779009e3cc86e8803b0cec00ec491003b123c02c401b900e2f9a00ac491105900260a08576800b2fac002cbc7000b2f6c002cbd5000b003c002c009000b0054002cbf1000b2b84002c69b000b10d4002c45b000b001400dc30900370c8400dc76b003701e45ec400597b600165ea8005801e00165f58005802a00165f88005978e00165708005886a001622d8005801200163948005800a006e5ec801b85d6006e09e8190800b2f6c002cbd5000b003c002cbeb000b0054002cbf1000b1a84002cbc7000b2b84002c3e1000b06cc002c435000b116c002c69b000b0024002c729000b001400dc767003720bc00dc14100370fac00dc1650037123c416401597d600565e3801597b60056004801597aa00560078015802a006e00d801d86120076632801d8642007600e802797b2009e09e802781de1a6a00ec009003b006c00ec309003b16c400ec015003b2fac00ecbc7003b1ca400ec1770071006e00d801d802a00765f5801d978e00765ed801d80120076394801d97aa007600780608037001400dcbeb00372f6c00dcbd50037003c00dc06300372f9c00dcbc70037002400dc72900370d1400dcbd30037006c00ec457003b123c00ec94b1059006e5f5801b97aa006e5ed801b868a006e5e9801b801e006e004801b800a006e031801b97ce006e00a801b978e006e394801b9296006e22b801b96fa006e19d882c802b001400ac01500372f6400dc45900372f6c00dcae10037416400dcaef00372fac00dcbc70037002400dc72900372f5400dc00f0037410c00dc01b003b16c400ec309003b16a400ed063003b3c5c00ec321003b2fcc00ec19f003b144400ecbdd003b3ae400ec089003b01bc00ec9b100a5006e00a801b97b2006e5f5801b97aa006e5ed801b801e006e002801b88b2006e5e3801b8012006e394801b80be006e5ee801b97d6006e5ed801b97aa006e007801b8d42006e344801b869a006e1f5801b95de006e5e3801b8012006e394801b800a006e03d801b905a006e19d8098802b001400acbeb002b2f6c00acbd5002b003c00ac063002b2f9c00ac457002b2b8400ac3e7002b2f1c00ac009002b038400ac729002b006c00ac7d7002b05dc00ac8b9002b0c2400acc2f002b033c00ac215002b024400ac3d1002b22cc00ac015003b2de400ec847003b20b400ec4d1003b11ec00ec487003b15bc00ec101003b105c109401597b600565ea8015801e005600a801d8aee00765f5801d97b600765ea801d801e0076031801d97ce0076004801d978e007600d801d82ee0076184801d800a007622b801d819e00761e8801d95c200761f3801d812200763eb801d9172007610a801d916600765ef801d8a5200761c2801d985e0076350801d95de0076070801d8e520076116801d82820076419801d854a0076154801d97ba007627a801d823a0076464801d805a00765f9801d850200765f4801d82e60076018801d80da00761e1820c80372fac00dcbdb00372f5400dc00f0037018c00dcbe70037115c00dcae100372bbc00dcbc70037002400dc7290037006c00ec5b1003b0c2400ec5a9003b1bd4025401b97d6006e5ea801b97b6006e1a2801b97a6006e002801b801e006e031801b97ce006e4a5801b802a006e22b801b978e006e004801b8e52006e416801b891e01a200acbeb002b2f5400acbdb002b0d1400acbd3002b003c00ac69b002b001400ac063002b2f9c00ac457002b2f1c00ac009002b1ca400ac70d002b1d8400ac07f002b22e400ac94b002b0c2400acc2f002b211c00ac215002b1c9c00ac8b3002b00545ef400997d60026004801b840e006e105807e80132fac004cbc700132f6c004c0090037006c00ec01d004f16c4013c5b5004f2fc4013c321004f2b84051401d97d600765ea801d97b60076007801d803a009e5f8802795c2009e21a802788b6009e013808197b202061758081827a0642013cbeb004f006c013c009004f2f1c013c177004f0b4c494401d97aa00765ed801d801e007600e8027804e01865ec806185d60186335806188da0ef2013cbdb004f0014013cbeb004f2f1c013cbd5004f003c013c01d004f0024013c09f004f006c013cb79004f2f64013c2eb004f0184013c175004d0076004801d803600765f5801d978e00760bb801d85a624a200dcbd500372f6c00dc00f0037006c00ecbd9003b020400ecbf1003b2b8400ec01d014b04f4052c2eb0321020600d808197b202065ea808197b6020600780818102029609e80a58cd6) (ReplayFast.packedGroup 6 0x88610e821f97aa087e007821f95de189210ecbdb043b003c1de4209801e2f6a0ffc2dd03ff0b6401341fd97aa07f600781fd80c607f63ae81fd83fa2f9a0edc3e70dcd064e007882e8217003c08541278e5a2f4a013c027024f2f6c093cbdd024f2f7c093c7ef024f2f54093c00f0aed01be013806f97b601be5ee806f97be01be3f7806f95c201be417806f801e2f52013c02700df01bc093c127032700140c9cbe1032708240c9c20d03272fa40c9c33b032725140c9cbdb03272b840c9c1db16f9049e1028192804f2fc4013c1ff004f16dc013c005004f2fc4013c7d5004f07fc013c2c7004f0014013cbf1004f1064013cbdb004f01bc013c1ff004f2f54013c00f004f018c013cbe7004f1c34013c2c7004f2fc4013c715004f2f4c013c071004f1c5c013c46d004f2f74013cbdf004f1fbc013c2f7004f0b7c013c1eb004f0874013c0ed004f0e14013c127004f009c1d2421d97b608765ea821d801e08765ee821d97be08763f7821d87ce1b62037c06f043b087c10ecbf1043b2f6410ec211043b11b410ec66b043b012410e421f97b2087e108821f88da087e5ed821f843e088610e82218092088607482219116097a10fcbbd17d508765ed821d8d3608760078bd483fb07f407640fd81fa2f5202cc65b00b104260848be083ef07dc5ed421b8be22f520e4c1c917c1085e021840c837713d45c14183938a2df207ec0fd037501fe03f8bd881a301c406840598306016208fc11f17e501ce0398bea81a7032c06940c1800a0302040c08117bd037e57780de841b20d45ed4209918a2f6a102c60f17b5027e002809e83ff00145f041fd870a12aa0fdc04703f72f4c0fdc65f17a907d60ef831283e711b41de41ef8fde1f820f1c1b31665077600281dd97b60776158831082d70ef40b5c16b0db1076e4e08bea801f198400741d780ee075e03881d397ae070e4e286a8801f003c5eb41c1959e21a20a6cbd9029b080c0a641bd829e1a5a07ac0f517a906d607681b597ce20aa0d5cbeb0357248c299414b94b2052e57b814b97d6052e5d5814b82960fba0cbcbd9032f06440cb417597ae05d65f58175938a05d635481758d3605d63508175857205d62e68174833f01240cfc73517b1034603b80d180ea03460688be8828b07fc0a2c4b109ad03fe0bf80ff82fa03fe5ea80ff81fe1a6a062c6c7018b19bc5ed407f85d6222a03dcbeb00f7051403dcbdb00f701ec03fcbf100ff031403fcbd500ff001403fcbd700ff010c03fcbc700ff01fc0cfc2eb033f222c0cfc265033f2bbc312414597b605160628145800a05162368145877a05165f58145978e05165778624818b2f54062c005018b2f5c062c66117b501ee002807b97ae01ee5ea807b80f603163308bda80f701ec062c46d018b0ef4062cae117b501ee5ea807b800a01ee5eb807b808601ee03d80c5977e031620680c58f1a031606281458d360516024814581d20516276814591160992062cbd5018b0014062cbd7018b19845ed407b818a01ee5b6807b818a01ee5ea807b800a01ee5eb807b923601ee350807b96f201ee03d81458d9e051656f83b2818b03145f540e9809203a622d80e98ee20642062c043018b0ad4062cbbf018b0514062c387018b0314074cae117b5031607c80c58422031600280c597ae03160cf80c5920a031612b80c5818a03a607481ab88b221a20cfc19f03572fcc0d5cbdb035702140d5c04303572fac0d5c1ab036b0c840dac5b5036b16dc0dac0f9036b2b840dac6bd03f106ae04281ab808606ae5f881ab8b6e0c820d3c3090641067e021819f8b52067e2d6819f856a2fc2053cbeb014f2f1c0a2405197d601465eb805193861a92021c04300a30e1c028c00500a32f5c028cbeb00a32f1c46d40438fae010e5ec80438fbe010e0cf8043834e010e5f8804388b2010e16b8043800a010e5eb804397aa010e5ed80438cc2010e0d3804397e2010e04280438b62010e2d4804397d6010e5f9804381f2010e02880438f6e010e3d88043814e010e2bb804395de010a0d3c207034f1f5c0d3cbd9034f069c0d5c1ab036b2f6c0dacbbf036b2b840dac2eb036b064421241ab97b606ae23681ab95c20ef20d3cbd5034f00140d3cbd7034f19845ed419f800a067e5eb819f97d2067e314819f97aa067e5f5819f9386067e34a8bda832700145f04189888200a20c2c79317e500a603b80298c42078200bcedf002f2f7c00bc339002f00a400bceaf002f18bc00bc63b002f02d400bc2bf002f18cc00bc00b002f3d8400bc635002f2f6400bce19002f059c00bce21002f004400b4177938a1e120bacadf0cf1004e10f8013809e004e70480139c42004e71d801384a6004e0d580138022004e0098bde82e330f40f341658afe1a9a0aecbf102bb1fac0aec8d10425046e08d8bf282b30fc42c24145800a051646d8bd68287153c0a1c91d0d4901665ef8059828601662ef80598bae016207cc00501f104f643a81338c4623c208dcbdd0237021408dc1330237046c09ecbbd17d504ce099813d88b22fc209ac3f7040104ce5de8bea82472f5c091c20f024726cc448411b8ae62fc204ecbe7013b3d9c04ec09d05dd045e5f58117924e046a084c87f0de90416002810583862f5a081c11506b103fe32987f081f704b436e40f197e203c627680f182ca03c60b1879681d3))))) (q (q (q (ReplayFast.packedGroup 6 0x2f84047c20301030b24189404b97b6012e5ec804b800a012e5eb804b8cde012e219804b819a012e418804b97d2012e237804b97d6012e5f3804b81f2012e2fa804b8d5a1122020c33b00831244020c79716f9002604080098082002600e80098012012e5ea804b8e52012e002804b97ae012e34d804b833e012e025808f89da023e22d808f8322023e078808f8ed6069a025c0810097012c047c005011f2b7c312408197aa02060078bda80832f54020c0410103003c5ed404188da0106025808a803b012c00ec01d00830104040408b812a2f6a040c46d01030014040cbd701032f54040c10701031894040c05f010305fc040cadf026d01065ea8041801e2f6a00ecbd5003b0074020c00f17b50076002801d97ae0076083801d814e00760bd801d97d6007607c801d80960076020801d97aa0076394801d8c4a007634d801d8d4200760cf801d8d52007604f801d95be00760a9801d8cd6007603b801d8c12007600e80818fa2020605281e080971ca4025c0050097012c040cbdb0101021e0f38087987a2f7a040cbd50103003c040cbf101032f64040c45901032f5c040c69b0103067c040c19101031184040caef0c49012e020804b8012012e070804b8e52012e002804b8442012e5ea804b97b6012e007804b800a012e5eb804b88da012e38a804b97a6012e10f804b8db2012e045804b8096020634a80818dba02065c1808196fa02060dd808180ee0206431808186760206040808797be021e0a880878506079a025c7b30097273c025c24d00972f9c0e64041800a010603d804197b201065ed80418e1a0882004c0bb00132f54004c7290013021c004c009008304fc020cbdb0083003c020c0e100831a6c020c04b0083067c020c08f00830b24020c2bd00832f7c020c10900830724020c8b300832f74020c019008102ee5ea80bb8e5202ee04380bb97b202ee00480bb827e02ee24780bb97b602ee00780bb81c202ee00280bb97e202ee06180bb859202ee15e80bb8dea02ee19080bb97be02ee08480bb839202ee5ee80bb8d3602ee35080bb97d602ee0a080bb97a602ee09c80bb885a02ee07780bb83ce02ee22d80bb889e02ee22180bb8dd602ee27680bb837e02ee0d980bb95ce02ee00c80bb817605a60918169842605a633e855c82832f540a0c00f028300140ba40098b62002209fc07b027f2f64043408f9172023e37a808f8086023e182804a80132fc4004c48f00132f54004cbdb0013003c004c00500132f5c004c5b500131694004c6f500132fcc004cbeb001321fc004cbdf00130af4004c009011f2b9c047c9bf011f0874047c57f0d5100265eb800997aa00265f88009871200265ed8009801e002635080098012023e570839a801304fc004c20f001315fc004408797aa021e5ed8087801e021e002808797ae021e043808f97e2023e0a0808f8b6a023e2d2808f8642023e5f9808f8d36023e3b0808f8ed6023e350808f8712023e10e808f8aee023e047816995ce05a20a0c08702832fc40a0c2250283123c0a0c7290283030c0a0c2c902830af40a0c6f502830c840a0cbdf02832fc40a0cbd502832f6c0a0c00f028300140a0cbd702831a6c0a0c6a10283039c0a0c76102831dac0a0cae7028315dc0a0c6eb0283215c0a0c1b3028312940a0c39f0e99021e5ed8087800a021e5ea8087810e050610e821e82332f5408cc00f02330b2408cc2bd02331bd408ccbdf0233215c08ccb790db9021e2d8808797aa021e5ed8087801e021e04381198592046619081198ec21a6a043cbdb010f1c34025c0c300972fc4025c48f00972f54025cbdb0097003c025c72900970384025c00500972f5c025c69b00971a84025c19f0097021c025c2230097014c025c4dd0097022c025c141009711b4025c57f009707a4025c1e100971aa4025c0eb009719ac025c76100971d34025c8b900970f74025c83300971a34025cbdd0097012c13e408797aa021e5ed8087801e021e34d8087833e021e061808797e2021e3948087800a021e5eb8087810e04665ec811981560466230866a81572f54055c00f01571a84055c00501572bbc15c408797aa021e5ed8087801e021e35080878d36021e061808797e2021e24780878e52021e0708087800a021e1a280878bfa021e5e9808797ce021e04380ab88be02ae11380ab88ae02ae10e80ab8aee02ae5bc80ab811602ae35480ab908e02ae41680ab80ee02ae26d80ab8fce02ae0f080ab917202ae03280ab906602aa061cbd501872f6c061c00f01871ca4061c00501871a6c061c6a10187067c061c1e3018708a4061c48f01872f6c061c00f01872f5c061cbd901872b84061c21d01871184061c57f01870784061c6a9018703ac061c58501870464061c0b30187030c116cbdd045b06cc116c04107c108a65ea82298e5208a65ed8229801e08a634d8229891e08a6002822997ae08a6379822997a608a6113822995c20872113c00f044f2f5c113c877044f15fc113c0eb044f1aa4113c9cf0e99078e5ea81e3801e078e35081e38d36078e24781e3800a078e5eb81e387ce078e07981e38446078e02981e38a56078e0f081e38282078e2bf81e381d6078e35481e38322078e3a681e38ece078e0f183dc844b2f54112cbdb044b003c112c07b044b152c5ec422387ce1b62045c7fb011508865ed822197aa) (ReplayFast.packedGroup 6 0x1a94044c6cf01131d04044cbe7011324d4044c15501132f54044c6f301132334044c3d101130f3c044c00f01131aa4044c089017f2f4c05fc5e9017f1b7405fc12d017f142c05fcbf7017f0fc405fc87b017f1c1c05fc201017f2f7c05fc22b017d045e2348117870e029a00ac01517b503ee23480fb870e029a00ac0c1002b082c00ac117002b2fa400ac49b002b04a400ac01501f703ec097c469025f16d4097c0e7025f2de42b040fb97e203ee52c825c802b030400ac005002b04a400acbeb002b005407dc91901f7221407dc88301f703e407dc74101f72f5407dc8cd01f7003c07dc69501f703ec3044015818200565f580158b6600561058015938a0052094cbc717d5045e053811785162faa06dc5b101b7123c26b404597b201160cd8045808a036e223886a818f00146d140c1800a2f5a04dc1bd10790266023819c812b0b5404a4071870a01c657b8538805b0f9c199402785be009e16e80278ef6009e4048180804b11b4012c70d004b1c54012c73308610016002802597c20096105802597d600965ed8025800a00965f0802597aa00960128027801e009e09780279756009e0a0802782a2009e16380278252009e13180278132009e36c8027843a009e199802782d6009e236802797a6009e0388027805a009e5ee8027804e026e3f9809b8182026e59a809b8432026e11b809a818304a4060c11701830014060cbe101832e24060c13707d500b6094802d822e00b6002802d97c200b65ed802d818200b616a802d971200b609b802d81b62f7a012c025005b2fc4016cbdb005b2f54016c00f005b04a4016c02d018d05060a88141800a05065f0814185f605020a8c00502a32f840a8c2c702a300940a8c41917e104be002812f804a04be5f8812f825e2fca012c129004b045c012c005004b2f84012c94500490506002814197c2050616381418252050608b8141861605060428141804a05063ea8bf082532f6c094cae102532fc4094c00502532f84094c5b702530014094cbe10253082c094c14102532f74094cbdb02530014094cbd50253003c094cbeb02532b84094cbf102532bbc094c12f02532fcc094c84d02530d34094cbab0253062c094414197b60506570814197e20506002814197c205060a08151823a04fa0a0cbf3028305040a8cbab17d505065f5814197b60506570814197e205061f381418282054609f8538828300140a0cbe1028305040a8c20b018105065ed814195c205065f88141800a05060a0815182a2054e5f0815385be10620a8c38502a300140a8cbf302a305040a8cbdb02a32b840a8cbf102a32bbc0a8c3cd02a305cc0a8cbdb02a32f540a8c00f02a32f840a8c6a102a3177c0a8c2d5083105060028141858e2f8209bcbdb026f2f5409bc00f026f0f4c350412f97c204be2d5812f83fe06c208bc005022f2f8408bc137022f0cec08bcbdb022f04bc08bc11702832dd40a0c5b70283082c0a0c13f028315840a0c1c10d49045e0978117822e2f52097c005025f2f84097c2c7025f04dc097c419025f07fc340411797d6045e09781178d36045e002811797c2045e09b8117825e045e19d811797b6045e0cf81178282045e4008117868a045e08b8151992605465448151841605462db882c822f04bc08bcbd3022f075c08bcbdb022f001408bcbe1022f067c08bc801022f0b1c08bcbe9022d050609b814197b604fe22c813f88ae04fe5ec813f80c62f9a09bc12f026f001409bcbe1026f2f6c09bcbf1026f2b8409bcbeb026f2f5409bcbbd026f097c09bc69b026f116c09bc19f026f200409bc005026f2f8409bcbf1026f2f6c09bcbd5026f2b8409bc33b026f083410e412f97b604be0078bd4825322045f5411784c6045e1de811788da227a089c2ad17a9044610b8be0820f2f84083c2d9020f169c18940f5825203d609780f59c9603d60548e3a81e305c40f040878db2021e007808783e6021e34a80878dba021e03b808781e2021e5c1808796fa021e43180878676021a078c2bd01e30b24078cbdf01e3215c37a40ef97d603be4e180ef97d603be5da80ef858a1a92072c3d501cb044c088406397aa018e007806281c319a4070c7ef04d5035e5f580d7924a035e4e18472818b2f9c062c387018b0b14062c5d906b1030e0078bda80ab015408b40bb81ae02ee06a80bb8ad202ee06480bb891e02ee10580b080fb2f5403ecbdb00fb003c03ec6d900fb01f435040a5801e1a6a04fcbeb013f2f0c083406f96fe01be64f8b8280af11b402bc13900af03145e9404d809201360fd869a804b2f6c012cbd5004b003c012c69b004b067c012c20b004b0094026cbd5009b0874026c46d009b222c026cbd5009b0874026c46d009b2f6c026c25f009b116c0c84025804a01365ed804d97aa0136007804d97d60136617804d80de01364e2804d81ca01360c1804d971201362da804d840a013627a804d80a601362478584804b082c012cbdb004b027c012cb85004b0094026c5b7009b16b4026c057009b2fac026cbf3009b2f54026c455009b10d4026cb35009b0874026c16b0099027e002809f8b6a027e165830a80df2f5c037cbdb00df2f54037c34500df2f4c037c06f013f2df404fc205043901be07a806f97ce01be4a58bea804b0014012c1dd004b0c34012c02500df01bc04fc0a1170902561058316811f)) (q (ReplayFast.packedGroup 6 0x221c025c8dd00972f7c025c2bd00971614025c7b3009703ac025c69500970784025c1e5009715fc025c067009706a4025c11f0097053c025c13b0097012c5e940838182020e032808380f2020e247808380f6020e5f8808395c2039a03dc07900f7003c03dc5b500f7169403dc5b100f7103403dcbf300f72fac03dc05100f723ec03dc76b0d3501e6060807997b201e60078079815601e6230807980ca01e603c807b8cd60baa03cc0c100f32f6403cc00f00f302ac03cc46100f3019403cc69b00f303a4276405180ca0146247805080cb081c032c20b081901460028051802a01460888051821201460bc805197be014615e805195c201465f880518b6201465bc80518d2a014603b805183c201460f2805180ca01464078051870e1a9201cc13d018100560608015801200565ec8015802a00e65bc803988c200e61058039807201460c880518092014634d805191de2f6a01ccbd90073116c01cc459007313b401ccbbf17e100560028015818200562478015801200565ec80158592005600a803997ce00e65ea8039843600e603d803997a600e6128803980ee00e637e86a8802b002400acbd9002b041400ac45d002b082c00ac01500732f4c01cc13903210056004801597b20056082801588ba00561058015832200560608015800a0056004801597b20056082801588ba00562da8015891e005616480158416005609d801597b600563378015901a005634f80158d5200565f4801580ee00561ca801583ca005626d801582420ec2004cbdb0013002400ac7e7002b22ac00ac043002b16d400ac48f002b005401cc45b00730b2401cc20b0073097401cc44b0073115c01ccbe700732fac01cc0a700730fec01cc38700732fa401cc78f107900260048bea806f001401bc6a9006f15fc1de4009801200de5e388b8801322a4004401b8b0a006e0ac813480130b7c004c0090b910056247801597d6005601b801597e200565e680158416005600a801b8b6a006e416801b8182006e00a801b8b6a006e5f5801b806e006e5f8801b979a006e105801b9386006e5bc801b97d2006e46a801a802b030400acbeb002b271400ac005002b030400ac079002b00e400ac037002b2fc400ac051002b2fa400acbeb002b2f3400ac01501070b24041c20b0107020c044cbd3011300a4044c6a90113197c5ea40838ef2025a03cc03700f32fc403cc7e700f3296403cc05100f32fa403cc01500f30b2403cc20b00f301e4041cbd3010701d4041c08901072f6c041c8770105022601b808997d602265bc834081070144041cbe901072f4c041cbeb01072f34041c77901072f9c041c0f701070c742b3407980f2020e38a8bda80f31f9c03cc03700f32fc403cca5900f3131c5ea4039818200e65f58039938a00e60028039818200e65f580398fce00e621f803985be00e601b803997e200e652c8039807201e65e68079859201e63b2807980f2020e23080838272020e0c3808397b6020e5e9808395ce020e25e80838866020e359808384d2020e2f084e280f3005403cc03700f32fc403cc05100f32fa403cc46d00f3183403cc5ed17a90146060805197d601465e68051924e01464e186a480732fac01cc03700732fc401ccbcd0073082c01cc03900a32964028cbf100a32fac028c38500a32f343754039800a00e61c2803988d200e62da8039870e00e601c805197d2014201ccbf10073058c3754037818200de5f58037802a00de1648037841600de2d98037807200de234803781b600de2478037870e00de03c803789ce00de2988037870a00de1f3803797b600de228803797a600de0418037915200de5dc803797e600de2c7803789fa00de2bc8037806e02265ee808981f2022642f808983ee02263f7808983c2022632d80898ce602262c9808981a202260d786d6810716cc041c20b010700e4041c46901070e1c041c48f0107020c044cbe9011311bc044c16f17cd020e060808397d6020e4e1851280f300e403ccbeb00f32f3403cc46900f30e1c03cc0f90d4900e601c807984122f5201bcbdf006f137401bc4f9006f150c01bc35d006f117c01bc03700f31c344b24039891e00e601c807997e601e65f580798fce01e621f80798b6601e600a8079859201e6105807980f2020e27380838a62020e459808389f2020e0448bde80f3001403ccbeb00f30b2403cc20b00f303e403cc6a900f315fc045403997d600e62d98039802a00e61648039841600e6247803980f200e627380398a7a00e65ed803981e600e601c8083810602fe0f080bf885a2f4a03cc00500f3005403ccbeb00f316cc03cc7e700f310fc03cc88700f32f7403cc48f00f32f3c03cc079017f2f7c05fc2c9017f082c05fc503017f022405fc531017f03e405fc6a9017f15fc05fc005017f030405fc6a9017f01dc05fc6dd017f2f6c05fc5e5017f0ef405fc149017f2b9c39c408987ce022626e80899126022628381d880ab0bac02ac1390b1900565f58015802a01565e780fa802b045c00ac01500ab0154044cbf101132964044c4ed01132de4044c6cf01130014044cbd50113022405fc6dd017f1a8405fcadf0765022637e80c080ab030402acbdd00ab2fac02ac9c500ab001402ac0c100ab0b2402ac7e700ab22e402ac05501132fa4044c49b01132f6c044cbeb01130b7c044c5510113) (q (ReplayFast.packedGroup 6 0x1dc001c133000700e4001c6290007020c001c00300af125c02bc48300af157c02bc4bb00af00d402bc1a500af2f6c02bcbdf00af1ba402bc06900af03bc5f94055818201564e7804d97b601365f4804d804e013600a804d8b660136047804d809a015602a805797ba015e16e805797e611ca02ac00500ab0b2402ac20300ab126c02ac6dd00ab015402bcaef006d01560608055909a01560e3809e809b01145f5402797b6009e5f580278e56009e5f480278936009e496802797ce009e64a8027926a009e22c8027802a009e2d98027811e009e013804d809a015616a805597ba01560608055800a01565ea805597e601565f58055801e015600a80558b660156047805585be01561648055840601561c480558d4201560578055909a01563418055811201564df80558d52015636e80558afe0156096805580e21562026c005009b2fac026c459009b24b4026cbe7009b1cac026cbe9009b126c026c027009b2fcc026cc95009b2f54026cbdf009b013402acb7900ab02e402acaef0e7101365ea804d801e01365f5804d809a01565ea8055801e0ef2026c005009b0304026c72b009b2fa4026c49b009b0b24026c203009b15fc0e140278182009e002802797aa009e0078027802a009e2d98027811e009e16480278406009e083802785ba009e5ef802797ba009e3f78027809a009e02b80278446009e0ce80278322009e02280278e7e009e3548027804e01562bf8192808b2714060401b8182006e5f5801b938a006e002801b8182006e5f5801b80360116164804597aa01160618045888e011600a80458b660116047804584060116022805597e60156083805585ba015605d805589f201565ef805597ba015629c80558d52015634d805580ae01565de80558312015602480558a9e0156352805597a601560ce8055822a0312022cbdb008b2f54022c0c3008b111c022c0d5008b0324022c203008b011402acbdd00ab148c02ac69b00ab01540934045818201165f5804588e6011622380458b6601161c38045871a0116496804597ce01165da804587120116395804597d2011600d804597aa0116061804581aa0116101804585d6011642680458122011629c804585e201162388045808a025e18f81028123111c048c5b301230e1c048c38d012324b4048cbd50123030c048c20301230434048c0fd012303145e9401b8182006e101801b8592006e1f3801b8122006e5e9801b97b6006e337801b812e006e5ef801b803602a600280a9818202a635480a988c20622053c0051019025e06080978122025e5e9809787ce025e101809788c2025e060809797b6025e337809781aa025e0648097812e029e29180a797ba029e3f78222812f111c04bc199012f00b45ea409197b60246223809181aa024606480918406024609c80918122025e5ef8097812e029e05380a997ba02a62918086814f1fbc11140978182025e4778bda81232f6c048c091012f003c5ea4091840602461648091803602461f38091891e00da041c0c1010701dc041c62903d5006e5ed801b8b66006e00a801b811e006e16a801b8122006e04b801b8106006a04bc9b90181024648080c080372f744264003891e000e0028003812e000e0538003802a000e16480038406000e083800397e6000e5ed80038112000e1b180038b66000e047800381e2000e0f680038352000e0d0800396b6000e215800383be000e3f5800397d2000e04880038036000a053c0c1014f2d842304097800a025e16480978406025e5ef80978d52025e36e809790c6025e247809796c20592044c00501130304044c08301132d6c044cb6101131aa4044c679011301dc044c461011310c4044c0c10113080c044c2c901130624044cbd3011301dc044c62901132fa4044c49b01130cbc044c1ed0113034c044c6a50113050c044c45901130e1c044cbe701130dfc044c04701130494044c5090339021e175819c810727340604029818200a6101802988c200a2038c071010720e40ed4081802a020203dc1b5018101e622c80b080cf22a400440658512019605e80659c960196054829c80830304020c48f008100260048bda80330e1c0534009800a0026004801995de0066007862480130014004c0c10013014c004c0090033019400cc00f0033010400cc06700331a5400cc6dd00332df400ccb8300331f0c00cc85d00332f7c00cc0190779019e07c8bea80a7014c033c0f917d5014e06080538012014e02980678082019e0328067801e019e01b8067800a019e02980679172019e021806780ca019e007808680a70014029c00f00a72bbc312405181b20146065805188b2228200cc077003311b400cc1710afd002603c8009803200260048110803301e400cc00f0033005400cc40d00330064028c05300a31d8434d4019802a006603c8019881a00660078019803201463b0869a80970014025c0c1009711b4025c57f00970784025c6a9009701d43cb4019800a0066025801997ba006600a80198dea006617480198106006603d801980f2006600780198aee00661de801980a200665f9801989fa006600c80678232019e002806796f2019e36e806790ae019e11980678ad20852025c0c100970014025c01500971bd4025c2e9009701e4025c1790097020c025c07b0097123c025c0650097003c025c5e10097) (ReplayFast.packedGroup 6 0x15340cc400d8182003603b800d83520036006801b8272006e099801b97a6006e5ed801b97d2006e0538676801b01dc006c1ed001b020c00640198032006e009801b97be006e15784188033000400cc00717a9005e16f80178026005e5ef8017855e005e20c801780ce2f52009cbdb00270304009c00100272fac009cbc300272714009c013002f2bbc00bc0170033001400cc0c100332fcc00cc6dd00331ac439c40178026005e00080178b56005e577801795c2005e1f380178022005e03d801789fa005e5ee884c80270304009c00300272fac009c00100272714009c06f00271b64009c0c100270014009c9c50027218c36e401181820046002801183160372006c48517d1002e060800b800a002e059800b8d122242003cbc5001100065f58001800a0006060800180360006157800197be00065ed800188b200062db8001800600061018001938a0006000800797ce001e403800797d2001e01080078d52001e36e80079206001e066800780ee001e35c800797a6001e023800780aa001e00680078022001e003800b8db2002e005801397e6004e07080138fde004e4318013861a004e05b801380b6004e00f801397ba004e5bf80138a46004e0af80138676004e4348013864a004e0f380138062004e019802a80230014008c3e700232bbc008c84d00231894008cbab02350036002800d81820036101800d803600362db800d88b20036000800d97ce0036403800d804200365f4800d855e00365ef800d819a00365e9800d80aa0036348800d97b60036006801187ce004610a801195c20046137801183fa1a6a006c2af001b2f7c006cbdb001b001c006c6d9001b07bc5f940018182000600d800180020036010800d97b60036031807e80170304005c9c500172f1c005c6d90017218c5c14001818200064e280018922000648e80018002002e2398bf2800316dc000c4590003080c000c3bf00030004005c10100172f6c005c051001721ac005c06300171164005c19100170124005c0a517a9000622c80018b6e000616b8001803200061018001803600065ed8001842a0006000800b861a002e003800b84c22fca003c0c1000f2714003cbab0f6900060028001818200062db80018006000600d800197b6000622c8001842a000616b80018032000678c8001873200062488001923a00061018001877e00064038001938a0006157800197be0006831800185e6000635480018dba00062b080018346000636b80018d62000635c8001977a00065f9800183a2000682c800181c6000627380018a7200064398001828a00060288001832a000616d800190d600060608001818e00067b38001a00a00065ef8001895200062de8001809e000674e8001857e000676f800197b6000622c800197aa00066bc80018f9e00061c780019c3200063028001833200065ee80019d7200060ad800180920006006800182ce000629180018c66000603680019c1200060038001801600060ea80019c420006720800182ae000607a80019d5e000675580018c5e00062e380018c76000631c8001816a00061b780018c9e000605180018002004601380119ac6004633480118046004600980118d4e004600880178f7e005e03280179c96005e75380178b86005e31b8017807e005e01a80178812005e7fb8017813a005a01ac005006b401401ac0e5006b01ac01ac4051fed009e002802780b6009e04980e48037001400dc0c10037116400dc5b70037080c00dc01b004f2fa4013c807004f1244013c2d7004f2fac013cbe7004f2474013c9c5004f1b74013c019004f0c4c013c473004f1b5c013cbf3004f071c013c2dd004f21cc013c051004f2f74013c86b004f044c0cb401b800a006e060801b939e006e00d802782661aa200dcbd500372f6c00dc203003716dc00dc01b004f0c4c013c009004f106c5f5401b800a006e060801b8b6e006e22c801b8406006e067801b819a006e5e9801b939e006e354801b8856006e03b801b837a006e00d8027839e009e213802785be009e0138035861600d60298035978e2faa013c0c1004f0014013c203004f000c013c42b004f273c013c6a9004f01dc013c0cd004f2f4c013c1bd004f00e4013c33b004f033c013c5b7004f0174013c03b004f00d4013c02717cd00d65e9803588b200d61c98035808e00d602a803597d600d60b08035897600d63428035806600d60878035805600d61a584e6804f0304013c005004f1294013c9cf004f037c013c6a1004f0ecc447401b88b2006e1d3808680070304001c203000716cc001c2c900072f54001c0c30007000c00dc48f0037247400dcbdb0037006c013cbe9004f273c013c005004f00e4354401b8182006e247801b88de006e5f5801b97ce006e3e7801b8036009e09d80278256009e03c802797e6009e4e284728037116400dcbd50037030c00dc2eb0321000e0608003809a000e001801b93862faa001c00500070304001c0030037137400dc3e70037005400dc04d0037009c00dcbd50037006c01ac5b3006b023c01ac2c9006b080c01ac6a9006b01dc01ac039006b18a401ac483006b00d402bcbdf00af0e3c02bcbdd00af0b7402bc47317e50156231809880070014001c0c100070054001c04d0007006c001c5b30007023c001c2df00070b24001c20300070154001c6a90007)))) (q (q (ReplayFast.packedGroup 6 0xc009c01300372f8400dc00917a9004e1058012802f003c02e4013802e004e5ef80138026006e2da80b2802f2f6c00bc0170037003c5ea401797d6005e019801782fe005e0c5805c8007000c00bcbc317d5000e04280038006005e01e801797d2005e00980178936005e5f580178066005e5de801797e2005e04b801797c2005e16480178416005e05980178102005e5ef801785ba005e023801797e6005e03b80178a02068a009c013002f2f8400bc01700372f1c5f540178026005e5f0801780122f52009c01700272fc4009c5b70027004c00dcbdf0037005c00dcbf100370abc00dc0950037006c00ec2d5003b007420c401b802e006e5f8801b8026006e5ef801b855e006e16a801b88362faa00bcbdb002f012400bcbbd17d5004e5ed80138022004e0078bd480072fac001c0030027006c009cbdb002700cc009c02b17a9000e5ed800397aa000e00780038026000e001801797e2005e5ed801797aa005e007801782fe005e00b801f97d6007e015801f8d42007e5de801e802f00cc5f54013802e004a015c00f007d000e5ef8003816a000e05b80038122000e16a80038b6e000e001802b855e0c4a001c091000716dc001c0b300072f6c001c02b000700f4001cbe9000702e4001c003014b20dc052cbd9014b029405dcbe7017717f45ea409197c2024604880bb978e2faa05ccbc501732a2c5c040b78416024a05acbdb016b06dc05ac1cb016b00fc05ac00f17a900e65f58039976200e2059c01501670b54059c2b30625026e105809a80932b84002403d816600f65ed803d816a00f65ea803d97e600f604b803d809200f601e80b797be02de15e876e807b003c01ec18b007b063c01ec03d016d0126173804997be012600d8048816f05fc05bc18b00b902d65f580b5816602d65ed80b5816a02de5f080b7977202de0048bd4816b062c05ac18f016b00f405ac17f016b082c05ac5b5016b020405ac2d5016b2f7c05ac05d016b003c5ea40b397b602ce05980b5801e2f52059c0b3016b025c05ac0b5016f02dc05ccbdf0173062c05cc18f017300f405cc17f00b902de15780b785aa02de04280b784160c4a05ac097016b001405acae1016b2fc405ac0b5016f0b5405bc2af083102d65ef80b597aa02d600780108167025c5f040a597b2029638680a580860292058c5b317e102be5f080af8566041a052c6b5014b02942ca40ab81d20eea00bc1b9002d0126007804880f32f8403cc2af00f3000c03cc20300f307d45f84005800a01e65f0807980122f52002c00500f32f6c03cc00f17a900165f58005805200165c1800580f200161de80058db2001600280ab855e02ae5ef80ab90c600fa002c33b000b2fac002c0050157082c2bf40a98b6e02a62d680a997e602a65f580a9805202a60fc86bc81272f84049c09317d5029e1058492814b1d6c052cbd5014b014434d409d97b60276007809c81472f54051cbdb0147003c04e409f82162f6a04ecbdb013b1fbc1eb404195c2010204cc00917a9024e5e38092812f2fac04bcbd5012f2f1c0044093840e024e1058320803f007c150409197c202460218320800b00140e9408f82260302044c0d70181021e07f80c080ff052c060407b800a189203cc183018101ce4a180c080e30014066405980b20302037c00502450186002806080db1f3c060406b871e0302034c8ef0181019e00286a880cb2334060406383e2030202ec0051121016e37980c080af1bcc0604055800a1aa2029c2650181014637e80c0809f1144060404d893a0302024c0050949011e0028428807f001436e403d87ba030201dc629018100e61c480c0806b26fc060403393660302018c9c3018100ae4dc80c08053271406040278ce60302011c65b0181008633780c0803f1b4c060401b8d72030200cc6b10181005e00285048027001435440018002004e5ed8013801e2f52006c0c1001b233c0bb40078182001e33180078ca61ce2001c0010007030c5ea4001800a00060608001802600065ef8001855e000600080038006001e5f580079786001e4e280078406001e35480078dba001e0068007802e001e0a48007800e006609c801982560066435801997a600665ed80198032006e0c1801b867600a200cc0c100331fac00ccbeb00332f0c00cc9c500332bbc00cc01900372fcc39c40198b56006627c8214800f0014003c0c1000f000c003cbeb000f2714003c6dd000f005c003c149000f080c003c013000f2f7c003c2af000f1aa4003c077000f0004003cbc3000f1c8c003c183000f0064003cbdb000f2bbc003cbd5000f0304003cbeb000f2f0c003c9c5000f001c00dc313003716ac00dc73917e500660028019818200660018019800200665f58019978600664e280198d52006603b8019802600665ef8019855e006610180198e4600660c180198dba006600b80198292006616c801997e6006639c801995de2f6a00bc005002f030400bc203002f000c00bcbeb002f271400bc013002f2f7c00bc2af002f1aa400bc00d002f005c00cc6dd003304b400cc0770033000400ccbc30033006400dc2d900370b5400dcbf300372f7400dc1ab0037071400dc7230037060c00dc1f100370f9c00dc82b00372f9c00dc0730037027c00dc6a50037118c00dcbe90037279c00dcb8b003704c400dc03d0037151c00dc16d0037) (ReplayFast.packedGroup 6 0x2602280098012007602a801d80ee00762bf801d83c200760f2801d82760076095801d835a00760ae801d813e2f7200ac001002b013400ac3e7002b123c00acbdb002b00b400ac053002b2f4c00ac21d002b11b400ac073002b01fc00ac57f002b2fa400ac08f17d5004e0398009807a002602f800980ea00262478009809e0026009800980ca0026004801597ba00565ed80158fde005604f80158dd200562bf801596ce0152009cbdb0027004c00ac001002b123c00ac00b17d5004e2478013807a004e5f980139672004e02f801380ea004e1f3801380260056044801597ce005600e8015808e00565f48015800200565ed8015802a0872044cbf301130f9c044cbdb01130224048cbe9004b0004012c025043900765f5801d8a360076403801d899e00765f4801d870e00760188472802700f4009c3e7002701ac009cbdb00272f74009c0130039013e0078bda80972f6c025cae10097013c025c21d0097012c5e9404797d6011e4938046811f00c400d4009801202ba009c0b3002501e60048078811702a400940878026021e00480a6801b00340094025804a004a040c1bd002501fe4a4801280fb2234009407585be004a039c20b002501be157801280d30984009406585ba004a02fc009062501762d3801280b716d400940598406004a026c2c90025001e0048007800e013601e804d80f22f6a023cbeb008f2ed4026400797b6001e5f58007977a001e000800795c2001e00380478ee2011e0328bda800f001c27640438026010e2d58bf0808313f45f8402f805e004a01ec0b1002500e628e8bf0806b01f45ee403380d20baa013c02717b500ae5e18004804f0edc013c70d0001007e009801f95c2007e5f8801f87ce007e0a6801f8936002a00ac46d002b1c5400ac70d0fd9002e036800b8026002e0058015802a007e5ea801f801e007e00f8027806a009e164802795de009e1058036803f002c00fcbf3003f2f5400fc00f003f2eac03d401597e600565ea8015801e00565d58015800a0056577807a80172f54005c00f00172f9c005c01500170064005cbf10017007c005c6a1001704fc005c00b004f008c013cbdd00d5008e009802397e2008e2d5802389fa03b2005c0130017003c005caef00170474005c00b17b9007e00a801f97be007e009801f8032007e16c801f855e007e004801f88322fc200ccbbd009100565ea8015801e00565f38015802a00665f880198d3600665708019886a00663b38072802b004c00ac5a7002b001c00ac0ed002b0e1400ac4fd002b2f7400ac0150033004c00ccbd50033003c00cc2d90033108c00cc77b00332f7c00cc689003319ec00cc6c7003301bc00cc751010d0056009801580120056164841880272f84004c00900272f1c5f5400980122f52000c0190003007c000c00100272f64009cbdb00272fc4009cbd50027003c009cbe100270844009cae10027022c009c46d0027004c00acbf3002b2f6c00acbd5002b003c00a401397e2004e5ea801397c2004e10880138026008e5ee8023813a008e5ef8023857a041a009c01317c1007e5ed801f8002007e5f8801f8092007e5de8bea80032f64000c019000300045f0401d831a016200ccbeb00332f1c04c4007800e006600e801997d600665de80198592006604c8be0800f2fac003c029000f2fac003c01f000f2ec4003c099000f2f84003c001000f2f64003c05b000f2fac003c01f000f2ec4003c019000f001c5ea40198056006600e801997d6006600f80199762006604c801997c20066000801997b2006601180198b660066367801993ce006600c802780662f7a00cc6a500330e1c00cc6cf00332f4c00ccbe9003301d400cc49b00332fac00cc0030033015400cc09b003300fc00cc779003304b400cc019004f009c5f3403397ba00ce10580b280570074015cbeb0057007c015cbb100570264015cbe100570b142394023803a008e5f58023803e008e5d880238132008e5f080238002008e5ec80238b66008e015802397d2008e01c8023811e008e5f3802380fe008a015c01d00572fac015c01f00572ec4015c09900572f84015c2c508e5009e098802797ba009e03b802797a6009e31580278a16009e5ea80278d36009e316802787e2009e1fb80278bd2009e1228027815a009e02f80278d1e1a8200fc01f17b5008e1058836803f007c011c00f17a9007e00f8023803a008e5f58023977a008e04c802397c2008e5f980238b46008e011802797d2009e013802b814e2f7a013c01d004f2fac013cbbd004f0264013cbe1004f0004013cbd9004f00943634023803a008e5f58023977a008e04c802397c2008e162802380621a9200fcbeb003f2ef400fc099003f2f8400fcbf3003f2f7400fc2dd083100765f5801d977a00760248bda8037003c033400380062faa00ac0ab0d35000e5de800397b6000e0248003803e000e2da8003977a000e5ed8003803e000e00a80038092000e040800385be000e00d80038082000e014800395c2000e01b8003804e000e0118003803a000e427800397ba000e001802b814200ae16e8184803b2f6c00ecae1003b00a400ec015003b2ef400ec049003b007c00ec081003b028c00ec1470039007e5f0801f80860c8200ec84b1711006e164801b80922f6a00ac20b0125004e164801385ba004e00a876e8007)) (q (ReplayFast.packedGroup 5 0x3c003c001000f1244003c07d000f2f4c003cbeb000f001c006c013001b00345ee40178006005e00a801797be005e008801780b2005e02f8017800e005e5f58017801a005e0138bdc8007000c5ea401597b6005603c801197b600460428011805e004602d8048800f2f6c003c001000f001c008c06d17cd001e1f38006801f2f6c007cbe9001f003c008c02100e1003e5f5800f97b6003e5f4800f802a003e00c800f801e00465ef8011805e01e2007c00f00232f54008cbdb002300c4008c0170023037c008caef00232f9c008c00500230214004400f97b6003e00c800f8062003e5e9800f831a003e0be800f8316003e00d800f801e0046426801197ba0046008801d87ce0076000801d803e0076019801c803f2f6c00fc06d003f2f9c00fc061003f001c00fc0851419007609c801d80b20076041801d8076007603b801d870e0076493801d924a00765f3801d805e007622e801d8102007632c81ce801f2f6c007c00f17a9006e5ed801b8062006e00d8bd4802b000c5ea40138e2a004e01086c680230014008c00d00230214008c07300bd001e0038bd48013000c004c00700130f9c004c009002300ac5f5400980060026003800987ce00260028009801200465de8bea8013000c004c00700130f9c004c00500130024008cbeb00232eac008cbf3002300a4008c08d002300e4008c0130023021c008cbe900232f7c008c011002b019c00ac03f002b1b6400ac06b002b218c00ac069002b2dfc00ac035002b243433c4011801e2f6a004cbeb0013000c004c00700130f9c004c00500132eac004cbf30013146c004c4e70013021c004c04100132f7c004cbdd00d5001e003800997be00265f5800997b6002600780098006002600c8009802200260048015975600565f98015804600565ee801580d60056577884c8013003c004c0030011001e5ed80078006001e5f58007801e001e0038009800a0026577807a800f2eac003c08717e5000e5ed80038012000e5f48003809e000e001800797be001e003801597b2005615e8015891e0056039801597d600560188015801600561f38036802701cc009c51b100d0026001800997be0026003800997b200265f580098012004e5f3801380ae004e5e9801397b6004e00f80128013000c004cbdf0013001c004cbd9001317f4004c04f0d35000e5ed80038002000e0048003891e000e0268003800600560398015801e012a009c02517b500265ed8009802a00265f580098012004e5ec8013891e002a004cbeb00130024009c04d00270144009c0450027004c00ec7ad00a9002601e8009802a00262478009809a0026028800980b2) (q (ReplayFast.packedGroup 2 0x2e5ea800b800a002e0048be6800f2b845ed400580da2f6a001c003000b0014003c06f17bd0016000800597e6001659c800597d600165ed800597e600160038005975600160318005800a002e19d800b87ce002a003c04d00072f6c001c0170007000c003c015000f2f7c003c011000f0164003c05f000f) (ReplayFast.packedGroup 1 0x800397ce000e008800380122f52000c0010007000c002cbd9000900060008007801a001e003800b8086002a006c00b001b0214006c05d0115)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000001000000110000010000000000020001000000000110200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000001000000110000010000000000020001000000000110200001000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000001000000110000010000000000020001000000000110200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 52, 56, 96, 113, 160, 184, 188, 216, 253] 0x2000000001000000110000010000000000020001000000000110200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
