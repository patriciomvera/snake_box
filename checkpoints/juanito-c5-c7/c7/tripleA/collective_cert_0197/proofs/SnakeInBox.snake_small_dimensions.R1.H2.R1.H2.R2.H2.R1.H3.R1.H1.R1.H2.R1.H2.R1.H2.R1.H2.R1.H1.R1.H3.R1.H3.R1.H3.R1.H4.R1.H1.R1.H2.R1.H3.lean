import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2344280d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xfe5f525e)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd65a5348)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x12ce52278)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11d88a)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11462126a)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xea5cd252)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x149e8c288)) (leaf 0x2023f47c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x11a884)) (.fork (leaf 0x13e2744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x109e0c264)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdf5b736c)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13766727e)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xcbd90240)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x120e3a272)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xf55e3258)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14a864)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1a2334648c5)) (.fork (leaf 0x1a62cc49883) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x105603262)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xdb5af24a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x13165b4b4)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xc458123c)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11a62d26e)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf05d93b0)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x15369f53c)) (leaf 0x70060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb956b2d4)) (.fork (leaf 0x13a26c4a88d) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10e615266)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1288a0)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x1428d4)) (leaf 0x1fe3ec6f87f)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd259d244)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x13b8c6)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x19214424809) (leaf 0x12e82c)) (leaf 0x1131cb)) (.fork (.fork (leaf 0x15222442809) (leaf 0x14d8ea)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 5 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(prev h 46 5 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(finish h)⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 4, 100] (by decide)),(pinD h 21 0 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1722d44c895)) (.fork (leaf 0x1a22c44888f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x101dfc260)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd8daa352)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12f65727a)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x11e80c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x116e2626c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xed5d3254)) (leaf 0x1141bf)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x14f69728c)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0xb6d662ca)) (.fork (leaf 0x1762744d81b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10c611266)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x12789e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13b66f280)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xcf597242)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x124641274)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xf75e73cc)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x161ebc296)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 11 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 36 3 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 39 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb0559232)) (.fork (leaf 0x13a25442815) (leaf 0x15587a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x107607262)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xdd5b324a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13466127c)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc8589310)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11de34466)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12c828)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x156ea6290)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbbd70238)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x111e1c268)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe75c738c)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd45a1340)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x129e4c496)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfbdf03de)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x16ced229c)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 31 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x13a25446885)) (.fork (leaf 0x1422444788d) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1005f925e)) (leaf 0x3a03c0700d119c33048050))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd7da834e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12de54278)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xbfd7823a)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11562326a)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x104a07) (leaf 0x14c69128a)) (leaf 0x2023f4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb4d622c2)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215424819) (leaf 0x10ae0e264)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe05b9370)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x108175) (leaf 0x1408d0)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0xcd593242)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x122e3e272)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12d82a)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x15eeb6294)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 22 7 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 11 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 35 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 4 4 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023f47c8f5)) (.fork (leaf 0x13a2644a885) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x106605262)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdc5b124a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x13365f27c)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc6585308)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11c63126e)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x10313d) (leaf 0xf15db3b4)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1546a1540)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x11c888)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10fe18268)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe65c5250)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x142e7e284)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x123816)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x128e4a492)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xfadee3da)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x14e86c)) (leaf 0x820fc1e83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 1 (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1a626c4b893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x103e00260)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd9dac356)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1306594b0)) (leaf 0x1f23a45c879)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xc2d7e23c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x118e2a26c)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12b826)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x14785e)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb7d68236)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x10d613266)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xe35bf24e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13e6754e8)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xd0d9a244)) (leaf 0x1d22e4588a9)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x125e44274)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xf85e93d0)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x164ec2298)) (leaf 0x16e25c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 11 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 46 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 40 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb255d2b8)) (.fork (leaf 0x1ae2644b887) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x108e0a264)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xde5b524c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13f84e)) (leaf 0x1161fb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xc9d8c240)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11f63746c)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf45e1258)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x157ea854e)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xbcd722e2)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11361f26a)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1448d8)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd55a3344)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13c8c8)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfcdf23e2)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x16fed829e)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xf21d434865)) (.fork (leaf 0x15a2744680d) (leaf 0x1736df5bc))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xff5f725e)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x248290320340580a012822) (leaf 0xd75a7248)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12d653278)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xbed7623a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x114e2226a)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x10117b) (leaf 0x1458da)) (leaf 0x2023f47c8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xb4561234)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10a60d264)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdfdb836e)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x13866927e)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x121892)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x121e3c272)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xf5de4258)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x15deb4294)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 55 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 50, 82] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 4 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(bitC h 60 0 0 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 49 5 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x13a25449885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x105e04262)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xdbdb024a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x13e8cc)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xc4d82302)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11b62f26e)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xf0dda3b2)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x153ea053e)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xba56d2d8)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x134838)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xe5dc4250)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x141e7c284)) (leaf 0x1fe3dc6f87f)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xd2d9e244)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x128649490)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfa5ed25c)) (leaf 0x19a32c6284d)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x168eca29a)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(prev h 46 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 2 7 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 2 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1722d4548a5)) (.fork (leaf 0x1a626c4a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x102dfe260)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xd95ab354)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x12fe584ae)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xc1d7c23c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x117e2826c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee5d5254)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x15069928c)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11b886)) (.fork (leaf 0x17626c4981b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x10ce12266)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xe25bd24e)) (leaf 0x1722dc59837)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13be704de)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x122894)) (leaf 0x1722a452829)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x124e42482)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xf7de83ce)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x3185309611021c41006) (leaf 0x14c868)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(prev h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 92, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0xb155b2b4)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1847012aa))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x132834)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x12681c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x134e6227c)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x120890)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11ee36270)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf3de0258)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1576a754c)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbc571238)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1358ba)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe7dc838e)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x146685286)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd4da2342)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12a64d498)) (leaf 0x1e23b468871))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfc5f13e0)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14f8ee)) (leaf 0xe21b42884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 60 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 37 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 47 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 3 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1da3345688d)) (.fork (leaf 0x14224447889) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1308b0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xd85a9350)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13d84a)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc0d7a2f2)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1368bc)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xecdd2254)) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x14d69328a)) (leaf 0x10e201))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb5d642c6)) (.fork (leaf 0x1762744d88b) (leaf 0x158880))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1338b6)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xe0dba372)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13a66d280)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xce595242)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13a844)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf6de625a)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x14b8e6)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 17 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 44 7 (by decide))⟩,(bitC h 63 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 20 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x119802)) (.fork (leaf 0x16a2744a885) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea15429845) (leaf 0x106e06262)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xdcdb224a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x133e6027c)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc758730c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x11d633270)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf1ddc3b6)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x1488e0)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xbb56f238)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x110e1a268)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xe6dc638a)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1438d6)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd3da0246)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12964b494)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x16bed029c)) (leaf 0xe21a428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 47 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 3 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a02402803) (leaf 0x2023e4608b9)) (.fork (leaf 0x1a626c49883) (leaf 0x153876))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1318b2)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12589a)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x130e5a4b2)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xc3d8023c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1378be)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xefdd8256)) (leaf 0x20230450841)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x152e9e28e)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb85692d0)) (.fork (leaf 0x1422744d895) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x10de14266)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xe45c124e)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x13f6774ec)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd1d9c244)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x126e46274)) (leaf 0x1fa3b45686d))) (.fork (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xf8dea3d2)) (leaf 0x1b632c4584b)) (.fork (.fork (leaf 0x15226444885) (leaf 0x165ec4298)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 66] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 5 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 46 4 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 20 6 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb355f2bc)) (.fork (leaf 0x14226444819) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10960b264)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xdedb636a)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13666527e)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xcad8e240)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11fe3846e)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf4de2258)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x14621c41803) (leaf 0x15aeae55a)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbdd742e6)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x113e2026a)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x148e8a288)) (leaf 0x2023fc7c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd5da4346)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x12c651278)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12f8ae)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x1706d95b0)) (leaf 0x1fe37c3f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 13 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 3 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 65 [67, 81, 1] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [47, 63, 111, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1d638c35863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xfedf625e)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x124898)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12ce524a2)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbe57523a)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x114621440)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xeadce252)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x14585a)) (leaf 0x2023f47c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0xb3d60234)) (.fork (leaf 0x17627c4e89b) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x109e0c416)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdfdb824c)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x137e6827e)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x121812)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12163b272)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0xf55e33c4)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x12a23442805) (leaf 0x14a8e4)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 4 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 28 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(prev h 19 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 66 [70, 74, 2] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c2364688c9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x105603404)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xdb5af35c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x13e84c)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc4581300)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11ae2e26e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xf0dda256)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x153ea028e)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xb9d6c2d6)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10e615428)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xe55c3250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x14167b284)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd259d338)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x128649276)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12e8ac)) (leaf 0x1a23346584d)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x1686c929a)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 46 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 41 4 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1622b4548a5)) (.fork (leaf 0x340580a012223044010) (leaf 0x152874))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1025fd260)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x12fe5827a)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11e88c)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11762726c)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xeddd4254)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x14fe9828c)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x11b806)) (.fork (leaf 0x1b62744d81b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x10c611420)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xe1dbc24e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13be70280)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x122814)) (leaf 0x1d22e4548a7)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x124e42274)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x1626bd296)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 14 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 92, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10760740c)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xdd5b3364)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1346614c0)) (leaf 0x10d1fb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x120810)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11e635270)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf35df258)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1576a7290)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbbd702de)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13583a)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe7dc8250)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x145e84286)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd4da2246)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12a64d276)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfc5f125c)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x14f86e)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 37 6 (by decide))⟩,(bitC h 60 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 19 2 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 47 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 34 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1722a44c889)) (.fork (leaf 0x1a22444788d) (leaf 0x151872))) (.fork (.fork (leaf 0xe214426849) (leaf 0x130830)) (leaf 0x1131d1))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd85a9248)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x12de544a6)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc057923a)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x115623444)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xec5d1254)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x14ce9228a)) (leaf 0x4004047f0f81e038060080))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb55632c4)) (.fork (leaf 0x13a26c4981b) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ae0e41a)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe0dba24c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x10c175) (leaf 0x139e6c280)) (leaf 0x2023f47687d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xcdd94242)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12363f272)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12d8aa)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14b866)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 35 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 4 5 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 44 6 (by decide))⟩,(low h 128 [127, 124, 120, 112, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 39 3 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x16a2744c895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xba15429815) (leaf 0x106605408)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdc5b1360)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x13365f4bc)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc6d8630a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1388c0)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0xf1ddc256)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x148860)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbad6e238)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x110619268)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe6dc6250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x143856)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x123896)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12964b276)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfb5ef25c)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x14e8ec)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 24 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 47 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 3 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x131832)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x12581a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x130e5a27a)) (leaf 0x1f23645c879)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc357f2fc)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x13783e)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12b8a6)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1478de)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb8569236)) (.fork (leaf 0x11519b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x10d613424)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xe3dc024e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13ee764ea)) (leaf 0x2023fc778df)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd159b244)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x126645274)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xf8dea25a)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x15224444885) (leaf 0x1656c3298)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 2 3 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1722644a819) (leaf 0x15687c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x108e0a412)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xdedb624c)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13f8ce)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xca58d240)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11fe38270)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf45e13c0)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x14621441803) (leaf 0x15a6ad558)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xbd5732e4)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11361f43c)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe8dca252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x148689288)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd5da4246)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12be50278)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12f82e)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x1706d929e)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 13 3 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 19 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(prev h 48 5 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 10 6 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19231444885)) (.fork (leaf 0x19e2bc4780f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xffdf825e)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xd7da8248)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x12d6534a4)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xbf57723a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x114e22442)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x12a824)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x102a03) (leaf 0x14be9028a)) (leaf 0x2023f4788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xb45612c0)) (.fork (leaf 0x13a26c4988b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10a60d418)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe05b924c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x102175) (leaf 0x140850)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xccd92242)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12263d272)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0xf5de43c6)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x15e6b5294)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 44 4 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 8 2 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(prev h 19 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023fc708df)) (.fork (leaf 0x16a2744a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x105e04406)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xdbdb035e)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x132e5e27c)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc5d84306)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11be3026e)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2782f03e03d0740d01601c) (leaf 0xf15db256)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1546a128e)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11c808)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10f617268)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe5dc4386)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14267d284)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd2d9e33a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x128e4a276)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0xfadee25c)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1696cb29a)) (leaf 0xe21a418829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 37 3 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 26, 22, 14, 62, 94] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1722dc548a7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1035ff260)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd9dac248)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x13065927a)) (leaf 0x2023e45c879)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc257d23c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11862926c)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xeedd63aa)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x150e9a28c)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xb7567236)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2b7))) (.fork (.fork (leaf 0xf216424819) (leaf 0x10ce12422)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xe2dbe24e)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13de744e6)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd0599244)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x125643274)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xf85e925a)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x15222443885) (leaf 0x14c8e8)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 40 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 9 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xb1d5c2b6)) (.fork (leaf 0x13225c49887) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x108609264)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x12689c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x134e624c2)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc958b240)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11f637270)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf3de03be)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x157ea8290)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbc5712e0)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x112e1e26a)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x129822)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x144858)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd55a3246)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13c848)) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfcdf225c)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x16f6d729e)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 37 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1422744c895)) (.fork (leaf 0x1622844888f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1015fb260)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x13d8ca)) (leaf 0x1f23dc5c879)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc157b2f4)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11662526c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xecdd23a2)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x1468dc)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xb65652c8)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x158900))) (.fork (.fork (leaf 0xc216424819) (leaf 0x10be10266)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x12781e)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13ae6e280)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xced96242)) (leaf 0x1722c4548a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a8c4)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf75e725a)) (leaf 0x1d2344648c5)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1616bb296)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 17 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 39 5 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 92] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 50 5 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x119882)) (.fork (leaf 0x1aa2744a885) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xea15429815) (leaf 0x106e0640a)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xdcdb2362)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x133e604be)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc7d8830e)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x11de34270)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf25dd3b8)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x1566a5290)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xbb56f2dc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11161b268)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe75c7250)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x144e82286)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd45a1246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x129e4c276)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0xfbdf025c)) (leaf 0x1a233c6388f)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x16c6d129c)) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(inc h 47 4 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 3 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 42 4 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x104e02262)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xdadae24a)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x13165b27a)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xc3d802fe)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x119e2c26e)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xf05d9256)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x15369f28e)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1422744d88d) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10de14426)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x128820)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x142854)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd1d9c336)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13b846)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xf95eb3d4)) (leaf 0x3943a86d0ce19832c6108a)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x14d86a)) (leaf 0x820f41081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 24 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 12 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(prev h 20 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11a804)) (.fork (leaf 0x1722844c819) (leaf 0x188709610))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10960b414)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdf5b724c)) (leaf 0x1161b3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x136e6627e)) (leaf 0x2023f47d87d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xcb58f240)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x139842)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xf4de23c2)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x15b6af55c)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x11d80a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x113e2043e)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe9dcc252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14968b288)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd65a5246)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12c6514a0)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfddf425e)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x1508f0)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(prev h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 19 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 10 7 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23e46f88899115622ec46588db11a62354061845d0f2137c648e891b12c2257c4488893018a117c3c84def9b6a37bc4ae4db5929e36d44a84def9bde37a46f6894b129a24d449b8df111ba23f4634892d1be7246c3ee891c98d331a44894df1926e24d446987d511a937b66f48ded11c537a66f48ddf119937a66f48c6f117937a66f28de9115937be6f08dee9bcb37846f2889a9bc337846f188869bc337846f58ddd10e221cc433886910b2211441f87bb108137be6f78de51bd237b46ef8c6f126631a44898931123a246c44d88ad117a233447188fd11ba237c46988d5119622ec45588991122224c06384610f2131a66f68de11bc637946f48c6f1bbe33f46348de711c221c447d8887122a226c47b88ad11ba22f44664ded9bda377c4674ded9bda31bc45f4ded9bd237b44574de99bca37a444f4de59bca378c4444de59bc2379443b4de19bd6378442d4deb90a636bc42a4de79bce240a6f7cdef1bbe31bc6f68de91bc6379448b8919120633f447d8c6911c2233c45f88af113e222443a8de790ce1f0c4344c699206234c3e988d499fb240c47487d711d537be6f78de91bda377c6378de31bc223fc48088e911d633f4444889f115e22fc46788e111c6234c46688bd115a226c4438c6910b621c4049886698d3214c634885499fb37946f0887510ee21a442d8cfd10a937be6f78ddf18de37b46f48de31bca37846ee88e511ce234c46788bf115e227444f8891111221d443b886710ba008441f88449bd3378c6f4888a9bc721fc6d888809bdf377c6f788d09bbf230c6dd88c49bdf31bc6f788c098df22cc6d988b49bdf37b46f788b09bdb37b46f488a111462244445887f18de22026f7cdef1bda22926f7cdef1bbe223a6f7cdef1bc621f26f7cdef1bce21926f7cdef1bd621426f7cc5f18ba20f26f6cddf1bd222326efcde31bbe21ea6f1cde71bc6218a6f3cdeb1bce213a6f5cc5d18b620ea6f4cddf1bca21e26efcde31bbe21826f1cde71bc621326f3cc5b18b220e26f2cddf1bc2217a6efcde31bbe212a6f1cc5918ae20da6f0cddf1bba21226efcc5718aa20d26eecc5518a620ca6ebcdd71821376e6eb8c0e9bb330346ebc7a31815372e6e58aca9bab372c5644dd39b962b1a6e8cdcb1589373e6e58ac29b9b2b046e5c799157d372600488030015371e00488010015371600487ff0015370e00287fb000d370600287f9000d36fe00287f7000d36f600487e3001536ee00287d1000d36e600087cd000536de00087cb000536d600087c9000536ce00087c7000536c600087c5000536be00087bf000536b63d2879b0f6936ae3d187990f6536a63cd87a50f61369e3cc87a30f5d3696363800a9b471b140054da18d86002a6cfc6c10015367635f800a9b371abc0054d998d5a002a6cbc6ab00153656354800a9b271a9c0054d918d4a002a6c7c6a10015363634f800a9b171a740054d898d36002a6c3c00b0d3200226c2c00b0d2e00226c1c00b0d2a00226c0c00b0d2600226bfc00b0d2200226bec00b0d1e00226bdc64b000d35e632480069aef191c0034d758c8a001a6b9c643000d35c632080069adf18a40034d6d8c4e001a6b5c625000d35a631180069acf18840034d658c3a001a6b1c61b000d358630c80069abf001c30b80049abb001c30a80049ab7001c30980049ab3001c30880049aaf001c30780049aab001c30680049aa717d40014d518be6000a6a7c5f1000535362f780029a97147c0014d498a3a000a6a3c51b0005351628c80029a87127c0054d41893a002a69fc49b001534f624c800a9a77125c0054d39892a002a69bc493001534d6248800a9a67123c0054d31891a002a697c479000534b623b80029a5711d40014d2988e6000a693c421000d349620f80069a4710740034d218836001a68fc419000d347620b80069a3710540034d198822000a68bc40f0005345620680029a27102c0014d118812000a687c003080e0002686c3f30005342e1f880029a130fbc0014d0787da000a682c3eb0005340e1f480029a030f4c0014cff87a2000a67ec3cf000533ee1e6800299f30be40044cf785ee002267ac2f5001133ce179800899e30bc40044cef85de0022676c2ed001133ae16c800899d30b5c0044ce785aa0022672c2d30011338e168800899c30b340044cdf8596002266ec2c90011336e163800899b30b140044cd780120b0c0054cd580120b040054cd380120afc0054cd180120af40054ccf80120aec0054ccd84da0012665c26b000933261348004998f099c0024cc584ca0012661c263000933061308004997f097c0024cbd847a001265dc23b000932e611c8004996f08dc0024cb5846a0012659c233000932c61178004995f08b40024cad84560012655c229000932a61138004994f08940024ca5800a088c0034ca3800a08840034ca1800a087c0034c9f800a08740034c9d800a086c0034c9b840a000264cc2030001325e1008000992b04d40004c9382660002648c0f50011323e0798008991b03c40044c8b81de0022644c0ed0011321e0758008990b03640004c8381ae0002640c063000931fe030800498fb017c0024c7b80ba001263cc05b000931de02c800498eb013c0004c73809a0002638c04b000131be024800098db011c0004c6b808a0002634c0310001319e017800098cb00b40004c638056) (q (ReplayFast.packedGroup 6 0x20842f54f9b84e609fc6d34f99878a1e3a7cbce7d1f213e566f18dfa9f271e9c12983689f231dc43d44f8f849a0ac27c6cacd0b5e2b3a65accb502f13e2e3b987a89f1317b43cf4f878eda1ea2678c32f065633c46718daa9f0b0d0c19d87549f0718043414f818f3e07e43de81fc9cef0c141838e770a193dfe77e846e9efb0a3c14a8da69ef7039c7bccf691d4a3dde7a2808701493dd63d085f90cb61a127b9c0af0166369a63fc795032631fc0cb4f71821e04246d54f459e6e028c3e78f449edf1e7c18d8eb919be07d27b6c35106cd3dae0dd85830f293da6040806901553d9e3cb81b503953d966ff85529ec716dc2df8f089ec318cc31c8da89ebf02f47578da69ebb1e843428d670d053d6e0ef8319069131b63cf81f518da07f27acc10b021a1eaa7abc78f0796201c1e34f55829605ea7a9c1f50f3d3d4612987a69e9f04746d54f4d88e21e427a5c24b1b4d3d263d380870102369c19c824b06d13d1e0348f4580f2369a7a1c72306fe1ea27a0c2b70f413cfe0fb879e9cfb39f41ab87a69e7b034c3c84f3b994e3c9a79cc1790a6e052c3ca4f37814a1ee40544f3586d220141b34f3386ce1e9a798c4a90f2531de63d8c7702f13cbe3c98f2d89521432795c1950f293ca636c87929e4f1e7c0eb81f49e4b1e7c0fb87f303f53c8e3d481b506a239ba790c6350c5a36a278fc79108de20242364f1d81961e4278dc07300ce369a78ccd851afa0c5c78587a89e2f06d40d681b70f521e5439087709e2b1e5c09b81ce9e27094c12b825d0f421e7430085d49e231e4c3c88f030f5a11ac685850e9e1f1b8436f8dac9e1b1a0c3d04f0b8dd61bc46d64f09888611343d64f07835e073a782c7911d6a36a4224846e9d0712f47414f0387ea0fdc3d64f018f26100c36c850c9dff1804302832a9dfb121c24181cc9df71e8434188270d113be609e852503913bde3c783fd0b460f1277ac19f1de706bc0e64ef184160caa777c4ef0af93bb607c81011d713bae3c986cb09de143a774c25b0f393b9e29b853102f93b963c787bd1dc7009c3c74e258f3e1e742d28e249da73b4c5b84ee19da62dba768ced1179d3b7e7688bd09dbb3b4c5b94edb9da62dd276cced117a53b5e3c88ed5889e11b2769cb6b1b822db2768cbcb1b8e2f32767c1b502e93a562778e949d8706d47614ea19d422e22766cea1170d3b2e7508b8a9d933a845c64ec797320a745cd4ec597e60c5c5fa4ec386a205d26b2c79108d211b46b28d1b1b513b063c88eb51b5211242354ebf890e11fc0554ebd9b8a0b3a75dc79108a611b275cc30f061636aa75bc57b0f293ad621384331b513ace6df833904613ac63c9850d0a2a367c74a4e9d8f520ec474e830f1b553abe22880c10f293ab619987e7065d3aae22a84571b513aa63c9850d0a2a367c36b8dac9d4f09241218da69d4b091c1208da69d4736c400780509d432e0c6e18b849d3f1e5c07381c89d3b0ec467883b49d371b643a74e998cb236a26a9c7a90ee21dbc6a48d530f593a5e3b787a89d2b139c6d64cad98ee3a3465682b09d2733a46d54e9187fa17a2747c03b07c21e3a746cc69056232e465f8da69d171b6c184879e9d130adc3f98c689d0f0cc43fa832c9adf35bc6d44e858c9e36a2741c4c51b593a060e587e9039139fe30282190f4139f6382835b0f5139ee3d082b11cf30a1414087911cef100c3cf4e75895a128c6d64e73876e1ea2738cdc71b5539be1da87a89cdb1e5c09c81ce9cd731446304e059c0a2d12734ce051685399e7028b409ccb381459f4e639c0a2cf2701ce03141139867018a069cbf380c5024e5d9c06280a72dce031401396670189fe9bdf37bc4cb4df19be2260a72bcdf1130139566f8897e9ca737c44be4e519be225ea6dacdb512b5393e6da89589c9b36d44ab4e4b9b6a2552724cdb512a537b66f689489c8f37b44a34de99bd224aa722cde9125137966f288f49c8737944794e019c022362720ce0111ad377e6ef88c89c7f377c4634c6f98de22e271ecc6f116d37866f088a89bf737ec44b4e3b9bf622526f1cde3110938e66f188829bd737ac42c4e379bd6215a6eecddd108d38d66ee88449c67314c4184e318f4a1cc2717c79b0bbd38b63cd85b29c571e9429d4e298f460e0a713c7a3068938963cc81dc9c471e8c0a74e2180521e3a70fc5310a6e05ea70ec1ad02f5386e30087a09c3312ec2618dac9c2f1e5c0d081cc9c2b1e6c3c7879f03b616c2709c6d505ca38462708e0f898213346d64e0d8f3a17f4303879f1c1707440f14e098e421d4a703c30d062236aa702cb391b722cea701c9fb1b6e27f2634c2b30f4137b66f4892f1bda31a26fecdbf1b5137a66f28de91bf937b66f48ded11f937967008de511b537a66f28de911bd380646988d51bff01d43c8843100f61e3a6fec8f9121e244467e88f29bcb37946ef88ca9bcb379463788ba9bcb37846f288aa9bc337ec6f088989bf722444498df59bea1e4420287929beb015c3c784010f2537be6f88def130937c64bb8dbd12f137be6f78ded1bd225cc4af8df91be2244c47d88fd11d2237404888d29be336d46f78de11bca31bc6f48ddf12e637e44ba895b1bee251c4968df1113222ac6fa88bb1196237a6fcc96112be1f6c4814df792c2257c49a87e1126d37d66f08de518de377c4b0895f125a24bc48d891d121e) (ReplayFast.packedGroup 6 0x2e02815d02b16fd3f467e88b7ca0a341445bd5029a0523b6a815d02b1db93f467e88ed2a0a34144770502996ba40a2815cb5b20553f465ac8fd0a0a32d5c8284dcd955a3732818d031203540ce819902ca06b40d48175059a0b2415282dd05b1fa5414e8298a7720ad4176527905c9c07380c80e4e619cc240f272fce5f207d397672e90629cb7396c8324f6b9ed6279472c4e5192c63942724c9391c9137866f08e009c7b38f47204de19bc2377a71ece3d1c7d37866f08c6e9c7b38f44538e3b10d638e271bce371c66210a7e4cf431f91442e1289109a0061e72684cc4b189a39aa7fccff90f21384e3648e129edf0c847b74e8d9d1a1e8284ac3052129421e1f290869f4736fc7d14ff583363fd2804c42b201140061f290009e5f04f47974cad995a1e82706c6011c1935166a28d08a20f0d943d34e479c8e1e427eacfd50f213f9e3918fe69e6b3cd43d34ef59dea1e5a772cee51c4144166dd8064a20736c402851019b920bea87fc1990f2943f60c98794a1f706443ca50f987621ea287bc57f0f2936de6db8520a1eb144c3c950f38a1e1e4a878c5110f2543be2bb8794a1db15e43ca50eb83f61e7a874c3650f4d439e3b587a8a1cb1da43d450e388de1e42870c0250f1d437e2be8794a1bb11ac3c850db8d121e8286cc6850f41435e34587a0a1ab1a1c3d050d39b7217da868cdc30c99433e6de84a0a19b36ec21150cb9b8e1ac2864cdc10c55431e2eb879ca18b36bc1ea50c387661ea2860cdc50d4542fe0e58796a17b073c3cb50bb86d61e9a85cc1c90f2d42de0e68796a16b14543c950b388da1e42858c4690f2142be1e5878ea15b03343c850ab819e1e42854c0d10f21429e0fc879ea14b0ac43d050a39b7e08c2850c1fd0f3d427e34187a0a13b008c3c74db39b66104a84dc5d50f3942662e9879ca0e3368483850978f2a34e469d857c99b7336c6d5509585020e6a849c20d065542462f4879ea11f01dc846c0390145422e30086f899ff1e0c37d874e99f733ec67f84e0a1131adc35a8daca10f3a3c1ef8f690f1d421604080871b4d420e6df861ea1031e7412b8e0b841600e4705507f835a06d43ca87210f5141f665f8cc51f0141ee3d387a906a239cc18f836aa0f306b40da87951c121ea283bc6e30dca1eb283ac7a720e70d4480250719b2e3fca837c7870e9d41b63d0828120d7083415850698a623ce26f5cdeb10dd419e6f5886c9ed73dac50750659ed62842831cf6b142541865328a68a0bf2994535505d94ca299a82dca8d152141665468a92a0af2a345474fd39fa62a8282acfd31545414e7e98a9e9fa33f445b250519fa22d8a827cb8f172541365c78b909f9f3f3c5e2504b9f9e2f1a7e6cfcd17b141267e68bda9f973f2c5f150479f962f927e2cfc5182d41167e28c189f873f0c61050439f86308a7e3cfc7186941067e38c36a07f3dac50a503d9ed6285a81dca6514d940e65328a6ea06f29945385035951a2a52819ca8d152d40c65468a98a05f3f4c552502d9fa62a9a815cfd116cd40a67e88b68a04f2e3c5ca5025971e2e5a811cfcf179140867e68bdca03f3f2c5f3501d9ed6286280dcfd3155140667e38c389be337c44ca50179f8a306a80acfc3184937be6f789aea02714b4297832aa02313cc2758daca01f03dc07f8daaa01b083415c4cb3997a32cc054500ba00620947cf8ffea01337fc21680a3006e1e3a803c0e701d21e844118f211fdb1e843bd8fec9ad31ea46b38d690edd40161b487a6a00718f412a87a0a0030f7c1f3878f00de028a7ffc3650f4d3fa62b18fe89ffb365c6d64ffb9b2e34f46d64ff98f421a147fbc46908da35d475a4ff5835a073a7f9cd391b593fc63d080e705613fbe2278eb69fdb193c3424feb9b4236b27f4c38b0f4e096417083649fcf39f41cf87729fcb347475b4d219a3e348475b4fe38f2612ac1fd8db49fc311242278da89fbf0f243c74fdd88de11a46978f029fb70ad43d04fd98ef61d4a7ebc1e503d21eaa7eaccc3199a0342723ccbf199203426f6c0e3090e1e4271ac7910f423b5c34484690cb23ad26fcc81b0aa536d628687929bc71e4c27385129bf7120c24381c89bbb02dc6d34de79bce242a6f7cdef1be337c46ee8de51c02377c6378de11bf6378c6f5886d10ce36d44b7895f1c86025c4744ddd9bba37a46da896f1bf2242a6eecdb512e2393c4b78df71285379e6f38cfd1c8624326f3cde71bd621b46f18dfb1bc231bc6ef8e0119fa23ba6f5cdeb1bba38cc417882d1c6a20fc3db88409b6b36d46f68e45123a246c72389350fba24da7b5c793141a14ac5054fd39fa61e547b58797153a06c454d4fd39fa61ea454e858b15353dae54e8f6b15353f4e54e81bd15353f465af8dbf16c13f3e5e08dc517853f365eb8f9f17a93f2e5ef8dc917c13f1e6188c331f8e3f2639487949f8f30cc7a18c309f8b304c3818c149f87307473e8c1e9f830a143a94fbf9d7239ca684cd0919fe1eb27decc6b18ca1eaa7ddcacd0b4a2b3a7dccadf15c2171c2dd87ac9f6f0f643d64fb5810602143d54ef99df214943cb4fb38f2a115429a8eb69f4b1e5c09c8fa49f63311c6244faf86a20daa7d5c19d1f553eb60cf8fab8f2a13bc3c94fa98f4e094c1b34fa7832e1e527d2c1c90f2d3e8e03f82309f432664263899a9f3f0b9417487a70d7a1e727cec79f0bda))) (q (q (ReplayFast.packedGroup 6 0x43528b4c9cb202227228b3ca1b029628728b2cbf51c0e2fca8b1c99b02222662742c6551d094586047808d1b4d3d3e08b8f4ea2bf36f4785514da1ea378c8a64db387f217fc6d9515d923a02d448d4ceb82f233ac0be515b894e12e47874d6f9a3e35ba8acc7930d9613bc8785157991a3a4a8aac2db05ba36aa888cf9f220d41265cc914b17353b465fa8f0b17e538ee6d6853309ce437a71fc6d90eb1452e334914a9f8b2fd43738bf29bd7407c6f58e4b1caa26447e28e5113723b7472d8e3f1ca6264c4d389bf1be2393c4d689c11c06276c76c8e3b1da2275c7e68a2f145641245228a41147a3b6c81c903b22323b4c7668ea120b638e46e78dd31ba22b6c56c8ad715de2bac5738b0516022bf482a8b1d163244428a9c1d91d7945461ce83a302f1453e2e185b90f5945362778daca29719946d45149886e36a28a3c29b053e1eaa8a2cb0f0bb62c328a1caf115da44345828b0116362c5c888d02f205a2d445a7911120a22ecc82b514186aa3cca7c7c7a104263e3a89fc355200944f612c863f0f4d44ee77f9139842e1e72731ce63169544de57d8b149bc32bec588505f95a62b8a6e6cad315d13b2e7658dcca0a7414c6e65025a04a417a88cca3920bd417651c905c9ed73dac5105049a092289a7e5cfcb139d411e4da89ce9dbb26d44ea4e3d931a267a728c98d1349405e80b8e509c9339247284ee19dc238f476e8ecb9d96409e8139025a04a3b467689049a09240868108fcb9f96407e80f90469ff33d747fc501fa03e3f167e290179bce405a7facff50f2d37ae6f59118a0cf419c6f05117a0ce445a6f2d0671bc944d683391189dc3419c7704e3da0ce38f276ed0671db93b2e8338ecaa04f419c8135025a0ce4092768d0671da141268339048a043419c8104fcba0ce3f2a823d067208d407e833901e9f8b419c7e25017a0ce405a7cad0671f293f0e8338fc29bcf419c6f3511ba0ce446a721d0671c8544ce337845aa2631bcc305512f8de61782896c6f30b6944ae37984fea2531cdc27e5127837e0d2a892c2a90085448e18c8122a2430e240d4511f8712054288ec7350e6537a61c383849bcb37946f451199bca249288dcde52235390e7219118a22f390c88b4f959f2a24827e1cfc3124137866f08920a2373e5449351199f86249a88bcde1124d379e6f08de6a07f40fc6215019a032310288ad03f1881375e5fe8dd6a2272fec6eb503d97fa40f2700cbfb2079408e8118bf0a0af415c5f85029a05238027e9cfd31c0144468148ba6a21f3f4c5d34e059642381282acb2120a9443658f90549c672bd45844e3995e62c22818caf51615372e6e58adc9da73b4c56e5037a06e40c276dd0371db53b267648eda9c7728cc5244c6f94622922822ca311495380e4ef8e029dbf277c76f4def9bde271a727cdef138939167228e4e9bd337a48224e3f9c8a41127cacf95120d37866f089069f8737847e14ddf988a312271bc83f1c6d39064208e36a02b20fc80a506590824052825d04b17dd3f3e7e78beca05740ac8324e01a0562ea2828d02b17453f467e890509cb33f445cf50659fa22e92828d0511741418e8288b9c9bc337844774de59bc237927cacde11f2940666179018a07f30b480c5041985641027e3cc291f8d375e6048dd6a07b301c6eb4ddb980a376a80ecc031bb537666008dd8a0472ee48115057976e408a814cb5520513f4e5a990289c0b2cdc7025055966a3812734cb331cd140be5988e689ccf2cbc733502d965a399a732cb2b1cc9406e5948e649cc72c9c7314ee19dc22b9271ece3d15a93b8671e8ad09b972af46e54ed39576372a6eacab91ba9373e55b8dd49ba72ad46e94dd19566374276ecedd1b9d37365578dce9c7b38f46e64edd9c7a2ac2818ca8b20613b6e5449030a0672a1c8194ecd950a40ca81aca8320693a865409034a0b329fc82c505b94fa4162765cecb20b5414e53c905a9c7b38f48294ecb9c7a29ea81bca63206d3b265309036a073297c81c504d94ba40e281dca5b2075413e52c903aa0bf295c82f506194aa417a813d02720c1417652890609c7b38f482e502794a638f671e8a36a04b28ec71ece3d143d3b4671e8a229c0727dc7014edf93f2380a730c9f51cc13b664f98e609cbf27c472f4fcd93de397a72ec9ed1cb9396e4f58e5ca093412472d4f6b93ce396a71ece3d1ed541264f48e3d9c7a2732810c9d11c7b38f44d94fcb936e38f671e899ca08f268471ece3d1315407e71e898e9caf25b472b4e5392d6395a72ac9691ca93f167e28e529ca325947294e3d9c7a39427e2ce3d12cd393e4a28e4ea08b250c7274e4d92823932725c93f1c99405e80b8e4a9c9324ec7254e3d9c7a392280bc93d1c7b38f448f4de79c7a248a6f2cde51bcd390e7218de69c7b38f44824fc3921238f671e88ec9f2b38f44784deb9bd63e52833d0671f2939ae6268e6aa087313c7354e37905a38da80ac82f1c6d375e6eb90149bb7376c8214dd99bb23f0a6ebcdd7202d376e6ed90449bb337647e25023a046407a825d04b208d3f3e7e78fcaa047408c810504ba09641227e7cfcf1f99408e8118ed8a097412c76f4fcf9f9e3b42811cbbf2045412e5de904a9f9f2eec7e75029a0524092815d02b204d3f467e8904ea0a341448265029a0523b22815d02b1d953f467e88ea0a0a341447665029a052) (ReplayFast.packedGroup 6 0x36dc8b58f0321060f642e784e0a3d71e5c70380e723de1e443d080e9242e31d441190d50f2639fc8d28d61217a3c5436c86dd01ca47ac6fe85592321488675c9220a3231ea47918351054a0a8c739919323220c7c653834106d937f68f591ef0f2e381c07387a10f2603a490b8c75104643548d28d612166488c6ba85591bf94886739835d066546063d4835102823efa6fec7a91e460d4432c8dfd232547ae8f787971c0e039c3c980e9242e31d48d28d610ab21e443d0882321aa195432f864f0bf21e5c85e813d23d6142c7ae8eb51efe46043809083244f173c90ec5d109c13d7636a86c91c323c0c25f84c9233d47ae3c890b31aca46048c78dbf0f2a04fc79580c123d63d7a63ac797234a1e4c8f78e07242e358485e813d0d9e278478b86dd17d21b5436491e717fe1b64592879f0f22039c3d08bab01d2258463a89b1126a410c55589031876427c86c8f5d04ba18ec31a8f1f16ee309c3c7920b243a141c1fa850b07ee272c4c49227146a4884381900b1ffe41ec83a831f05c246c48e98fed200e377c5f98af71d6a3c1488a8f7f14ea38046b78d23089623ac832891b1bd62b847dc85cd1c321382913d1ef0f2e381c07480e70f42485c3c9909f0c76469412e8d61217a489c3d48351245339cc18f8f32a44f47bc3c887971c0e039c3d0879301d2427c7ae92170c6a35847f68eb523023dfa6b0c79701ce1e840748d61104643540da81ad23161ea43ca87010c9e19547824d618f223fe428381ad20fe06dc8c587951ac243b2912c50721bd488e8588d1b21653c7e3c883fb1e3e42c46ba9198a4431e443aa8d731e423ad47bf8d25243f20542a9521da16242cc68d8d751e41486e1d49004a42f47bc3cb8e0701ce1e848d28793242e1d3c381879d04ae0b8467f90e8a4331e441fd842d2161485e3c880e90db21e7c840878f07f610b4858521599e646346d5814102f1464e15282a32325358684f8f5d1ac23f82778c2e11de1381e85b8e07240e1ea2703c79720f247bc3c891a51c0e094c3d08797036e1e4c36486d5240e06b483f918b0f2a38ec3808d950caa150c7f08eb6a4273804908cbf522be2fca8fbd07f035a47da703c7971c0e41e2907cf9f0d763ffa703ce07234a1e5c8f7920f0f1e3cdc8c5816f0e061bec8024f17969239fc5a3520f8f2e1e4c36a91e30f220f7c25583fb216a483c7cf91e109c21c0c90390711e2d32b665680a4a1031e7417090809c0f46943ce82570f2e42dc170920ea2bf457c703520f8ac643a438191e0a37709ec8dd51d3a3a61e82906cae10fd62b7a905cacd03b62b3a904cfe121b945de74783df22ee028a903c797240b06d485b5203835a42da900c91d0176246a8ffc91d08a2246a8bed05b13a645f483051fd933646e44cc517da2fa28f278bd07f036e3e5c78b870b200944462708719222147ee5cc8b9b23f30a941518da6a3ef3ff484b8f171b3236b28fac8e9011223aa8f9cb0f0fe22c328e9c65f08f643628f7d1ef23a547c63cb8139217147be3cb80dd027242e28f6cacd0b5a2b3a7b9c7a11d0a3c8486b51cf961e2c340f781e70f55475640c8552a3a746942b1879701ba474c85b907f0ea5474e3cb80dd0f26478c2548f290d921b543cf90b723a6094c122825704961e843ce907f035a06dc0da8e3b0d6a36548ea806f0f1e0f7c8e784e0a3ab06b43ca907f0f2612a406e91e123aa1c047b94d959b2a3e1a71dce3b0f29474e3c986d50d9212a406e91e10e061d0487490051f3e06b40db81b523a536566ca8e96a3d742148f4c35502f1479e4cd8e0f1331474e0b78f97014a3ff474784e09ee706d40db87a91d0a36ec7b991d2a3cb475c75b51c386aa021c8e180a49ee73dcc7d951e38f2e04f485c51e1a0fe1d528efd05b169e37448168ad7163238de5738afca02b40541dd8e36a3ab03746fa80551d6242d43c786b5239a475427051dd895e1e4a8edc81709c142462cf9090a3b339c480851d79e3a1f7406a51d5a0e2366478b51d3a39603528e8c2570f39473e6cb8d991f2147361ef8e8f0f3a095c05151cb84ee0a246d34ffda12e3ff28e4cb0f03da2c328e3d0850151471625f84c91b59470e7478e1102e947068428ecea37f42140bc83591b4d46de22991b6a37b1c843aa51bb84de369a8dcce0f1b923d3a63acc7510cd46de7af844b1b8236a2756c6d90dba1e7c1088eaca36b0b9c77851b38b52420a8d8cb990cc22e6a8d7cdf51b6941be36780e720de1e828d6c0e70f4146a68d490b2a3571e446ff807721620fec3c751a98a0e43ba8d3ce851d2d46962b187a6a3473d7c79551918f3e37d41fd8f53214e1e3c0eb918d232146863cb80dd1c2d467e36486d51b59467658781eb1619466e2d69098a33310942178da8a32346446d351979a7a13826b7cd751add46565cc8b9b05260a5c6d34c978b46424263ace8f10d13cfe79f8f5318ea325c3d551939b4e42148c8c14302f1463e3908754a31b02140418fd72109462e83f8754a31306bc3ca518781521f0405551859a4a438a8c1c1ad0f2946067f087951b5204fc2258f2aa2ff114c2258da8a2f311048bc517d9cb628928bdcacd03a62b3a8bcc4470f5945de03b878ea2eb14bc3c951739c3e3d543ca4c839c3a05e46338c830f5545c627c84f51b5945be3d08e8521a945b63c883fb085242c28b5c7a11d0a)) (q (ReplayFast.packedGroup 6 0x45b295dcc8f1dc94ae63d090a504f6369c746835502e935ae6ba8da91ada35ac865527b8ac61e9a7edcfdb0f4245ec752927a9fb73f6c3d04cad8f423a3c1ef879d049e32b405152b781ce3d9a95acc69075642fa959c5c515bd4ac631786371b513dc61858f70a55f06dc2c990be9fb709bc1478fdaa2f71e846d38ea504f64292716c79d0f3e074c7164f719d723dc40a0817aa4130eb47c351998f224664904520ba41645ec3c752ad80da369a955cbb320ad4aa60cd8794a54f120c85f52a58f521c848d352a3896a10b42a952a1872e1c0c3aa529f9e3238ea653c7950a6a329c75b85051a36154a8b3ca1b143a459c29b8794a53b272c4e4929b89e204c43ca529992c237b44af4def827237ba94bce0f02f94a563d481b520f54a4e8508f81214e1e3c6fa91af0b5a3dfc6cd90c6a5233e0485390a11bea3e642d6878ea38b1e542708e1923e242d48778d03238a1eb2947c2db06a642ea7f5cd951fd63e1a939c5fb24e53bbe0db907f035a38ec7778794a51b06d4945c77b0f514a2617190e8a1530154854528797fe3b1470050c18d6e1bfc860528595c2170456f52839c7641c46cc90e49a33344c68c8db4a50342f43ef90bea4ff37d46da527d8db21e7a93dc29518d149e69268d60a4ef050c7be8e9ca4eb11242278f60a4e70c143cf527188061e4a937c30305ba0caa936cdab1d720bfc1974e53865a0cac1818eb89c073a2c1954cf5991633d2770ced70f2246648585093860a424a8f6c0391eed450e03b80aca4871e841478f40a48349049219142a057490c8154fd1a4863f42831d24320c547768ee91ed1dc1409e8ee91ed204d40868f691dd2041407e8ee91ed203d393e7278e029dbf393c76f5067a3da419a88bd1ed222d3e568f68f949f8747b47e14de7a3da379a721d1ed1c8539468ee8e50a02f47b480b4de59bca394a89ad1ed22693f4e9218fd2a04b47748f69024a053490c8145023a482408a71ed1dd1c79415e9209056a09749048254fcfa4823f3a887d243221d414692190509cb3490c72c4fcba3da47747e54ecba3da4774765526ba3ba2642934d1dd132537c66f889aca4cf37c44d55265868639f43858f92a4c716a47f0526184b2442292fc80b22ed49763d383411c3b0b847ff4e839d06383c70e525b86a633a40bd5259827a43d292bce851b521cb474b52558b16160485f52538f223f8487150ab834201c485552518f4217ec86d524f827208346f7524d89da138c3d6524b80aa0a2c78e4e939f3e1bdc89d519b8f3a0f7c8cd4cf599ea3a4a924d16b0f51491e66f8eb8a48b167c8414e45a03639946f9d1f31bc137be171832a9bef1c9c3a94e579bca395c7298df71c95393e6f88e4f136237bc4cc87e5133537968f68de5126e24d46f98e44a3e72c8c8f98b24a4872ddc921879d16f2491489e87a0a48b2ddc8858b78a4872ddc8018b78a4832fac7458be89be337c48eec98723ba26228f6c86923da1e741f38866a3db21a401f88669bdf26ac6f74e45a26a391269acd3521dd45ee8bd91ed0f39478e29291e29b231e543d48d911f2148fe12b8f32a45f1b248cf8e75245d48f6125834120e941ae3d0825320d548ee8e684ab09c148e61ef8f989e7f02140419085195e3cfa8f2c7ef217548d60a19234a42b48548c68ce902e94586474916111d548c62b09230a3df2b340ea8ace9d7b040c75e52339d0646e40bd5231834248c4919856323de3f243a2855f234943f612b90e8a3df47bc14585510ea947be3c986c90daa47bc8cf91d10f4e12a487e855f234143f687e879300e204e409e81a1036e06b48f584e1239a1e3c02a854523c947be3c991ef0abe468291bc14302f947be6c281b7035a38ea919d2330f4e0cec0d0855f23dd48d60408178a45b04b43ca5233a4660cec9165233834215948f752319e521e7a8e8c7a71f3e1ad48e890e8a45f34e485a522d8ac61e9a7dfcfbf0f5148ae8238f6aa23746e40ba4e439c8633f488d4deb83a242726b7c7a1221641aa803c7a120d70a0c8354fed865e1fb4198513ba2760caa8e9c91d08aa246a6c8ce971b223a1474a8ca7a1da349486f51919a46349c75b4db78f2a3a5486f4dfd841a3fc27bfc6d51d62129c8cf51d7a3ae43b287ec55f21f947ae36a81b70d9247da87ec1a12171456e370915b1d6131d60e9879ca2771e8489d909e9ac31e4c879881321e1485e3d085f90cb6435a8f8c5031d2a13b427184e109921eb2703c3fb096a36d28d2d1a51c0e1e5c83c8e6ca34b381c3cb91a502721e4c8f886d90d9e1b7407480e70f3e42f43d091b505c61e7477f909f04ba18ec87487032315381e8f787971c0e03a407387a1242e35843c9874f0e0631d467f90bd027a41ec3c887a10e9e1c0437f84a921b21d4c6b98f751c12197c32a8e851aca3ad41fb90e31a3e348c22590fd21ea13948088f1107b213242e190c498eb41e43cb50d98f42436441190d49ac3485c8f787910f2e381c07387a101d246943c98d61217a04f463a882321aa47ac25485591efe1ea479183510cb2194475a856320f648a438180991e72154a7bfc4a90f221e8441190d50bf21b24327865f0caa3ad47bf90b10a0e3d746fe87010a863a1469190cf2112467c27083d90b963c0c37790cb0ec636da6fec7a11046435432786551d6a197c25485f90eaa154c3ae875f1a4a) (ReplayFast.packedGroup 6 0xc7c4b080e701ba1e845d587910ef61ea47d88e7321f244546639287210a3ce40bc81750aa6063c646843314e636ac8e491cc9c47460c93d92c505ba15642b088150b361b6436486d50dba1e7c71191c3250242fc07380e90f4248643bd878f1e4639cc7df831d20fa421463bc179191a05d28e1c2e31f3e04f4193831f038e39cc3bd87a104a6470c7f8826f210a45ec63b80a89c47460c93d92c505ba1c5c36c87470e961e7c711818b24ce04f418f81c71cae1dec3d0906b04a6069c80281ab224e389a72bd18324f64b14170879d05c615642b088150e8e1ea487c8cc7210a3b0c79c8e130aa60f9c6ff80aaa4cf1b3c93d92c505c22bdc2cd8aab0db21e7c9058a3522ce1b2436a91e724ce1584481855923ea445c72b9269134e270c17189b1137a27748a189d71cc228b45228edf18de293482690371da63b346e78adb1c66460c3ce8f1705ba205438b8c270dba1d1c735874b18761cf45928bff250242fc3c8893501ce039407480db23fe392c3d08bab12c2419c72a877b1c9249ac3d48fb11c7a268c7629115208e26ec76e8e011cba397c5158a25148228f482790611d42416c6e98dd115b22b5c71a83151d720e845cc9241161a473c8c681151d8538d63d0879121f20cbc6638211210a3ce42a98e352351460e367927b258a0b843ce8f1715ee0b8c4d882db05ba15642b091f5149a240c40a8a350e2e309c2cd8aab0db21b2436a87471cd61d2c61d873d23ce2c943cf8bff1b7e092c6fe92990ef61ea47d88ec506a206d483a91151c0232c48c18211064e0834107831d250242f485f8bab1ce643e43c88ded01b648ec04280971c4636c40bd91730302154c8d487951c6b109c230844f1c6936c690c920b1b6247343ca837b1b564aee64392baa39b459c93391171cae49a44d389c3137a277449a8e4b1caa49ac4d189b913b239845168a451dbe31bc82690371da63b346e78adb1c661e448a191ff13a6419c72f8e49145238f45209047209e39747508a251ba628f456c906120b6374456b9241173619643288f049c4729d40c58a72a4771b643cf927b0ac2092c6fe85590ef61ea40da87470b364b148c18327217e37b4940879106a20c7487c8e73217a0834108871720ea32c4170879d05c620540538ec31e7205e474785530302384c21387950a123b5c71acf211c69460e93d856104961b3c36c86dd0e2e1e7c6fe877b0f5241d46578cb1195606d42cd8c6d23060cbc94090bf06260c540728ded01b63ed490c87ab014e00cc3c751838dba1b642ac927b0ac2092c38b879f1bfa1dec3d49075195632bc63690a1196206d41a892c505c6205409e813702760c7c87c8c991f6a029c7618e8f1c2537f63d0820d04f63fc2962d27b0e2e1b643cf92c504963ccc874835119561ea43bd8dfd0f414b1636786d90d921b5436e87470e961cf493d92c50ab2158440a87170b361e7c8c18f332176094c3d0877b0f5206d491d832b06624a0485f8207041e0c546f680db0132027404f92191d8605e46468e231d7148ee2ac856124f61b3c36c86c90daa1b743a387170f3e20543a5873d258a460c79982530f421dec3d481b5247e1e741229261217604f409b813b027231e404a8099013642148c69247258e36f4669919f192332440bd9233190e323c91d8ee499231e743cf8c891922051c7728795239a48ec9498d9b0422426a63cc139027a1ea40da8ec31e7205e47078553191a13846ff83e707be31928c1c35106aa1ea43bd87a1249e083412980e706563fc4835813d04de1e448428da7014a02a479b8e8f1bfe31ec3c784e10aa60fec70790b521ba05f42b59182a58b15642b088150e2e166c3cf84df09ba136426992c51e660d441aa87a90ef61e8410680e71fe241ac137827b0f2242146d380a91e6e36ec6ff8c7918f61e3c2a983fb243242d486e8f991a5234fc685856b211238ac29e853f225a44cc7168d5708b14b163cf825704a6092c122879d0f42422435a877b1b7a1ea41a881b521764b142a98dff1bd2039406e8ded01b6026404f92191d8605e4632832b0662081c75c83151c47338466f8ee51f7a4272632c78f0f3e04dc9658ee519023194711815302aa448c893811f199e389a6f4c5531bfe1ea40da83510f3e42fc85b81370276491c0558ec302f2318c9658de9199e447e08f8121024a447c89091250082388c66f8cd49c471ea40da83511b4e388c1be8f231ce60c8483e4cd59bfe32040a48795034e3ac402a83c321c137a674e8fbf1c4e331c0c08349068e448c6f4811f19aa38a2965cce1020a389c8938106a48f04ec09b87a9036a0d443cf9085231a4b1c92383211ce64b2666390f8a48f0ccc92390a0a58f330c65f8f22a58b1ea40da8dbd0f3e34fc2998f390f2a026484290bf06fa04dc09d8e731f7e42d48c6832119be37d487552c3827a42fa75ec1d91d794b060099104a57f167407490b6a5730b7419f90ba9ac705043d483512302331c74e519ba132466c7b0c1db0f1d36c68e491cf022636aa8a3c5bd219148fe170923ea287272c27889c89de7066c77952ab96a240a482892aaa5674acc57050979e6e1e3a70cc7a90f221b543648e19212e467c8428d990992366c8a190e5006a00cc332866d052e19ac33491471b4e3c0c6d88dbb0f5a3d846d4847d218e358c8585237a46e4ae295ec79108fe)))) (q (q (ReplayFast.packedGroup 6 0x37b41cb875521b23f241518f22a5930c7c9649228a3031ea41a881b5200a026412590bf210a0c7c9649294a46f1c0c37d90ba998f3a746638fbea4c7498c25587a906a206d436c879f0daa1b2491b8341247a092c6fe836d05c60b8416e82db0f3a0f7c8c0817b2466384c8d08599027a4ada8c0c7a9036a49ec0a091811b563f241b787150ea946863d4835106da0b843ce863b07be0b8c7cf84ab036a49ec8888599027a1c547fa90bf217a1e5407481a3234243543aa86591f923c8a91bd2630f520d440da86cf0db21e7c36e86d50d9248dc842817502f2383c0a18141027e369c3ca8dc1048a45441a881b51ee23ae48c1879d07be46847cf86bb1e65468625584e10b3204f428491a1217e03a477052378f520d440da86cf0d921b5436e86d90f3e49ec9319237232612ac96392c5051e331c66487a11ce642ac18b83fb1de63dc475c8d63246636f40bd919f191643ec961879d1de248fc09e871b0e321c3c27090b521aa435c86583d707b611ec6a6924ca5871e841ef90d921121384074848325853bce3d084ab0f3e0b7419f92b906da159438d871904ae435486b879d01d2084477f83df1de637bc09e87952526138291bc7a9036a48dc3d48351210a05e40a181411b4e3a74122915185ba0cfc1b652379e463f243d48371246d42ae3c880dd215548de2a88754a4c71ea41a881b50db21e7c36e878f24c601dc91b90f91d3a3c8c18a8313028203ec8a88fa302f6020c0429085191e322c9628ccd1dca00d43d580531d4548de3c7856100ee1b7436c879f24c61ea41a881b5246e46047398fbf02f605e418a831301f604546478c8b01063b9401a87ab00a643840eb9085242a3324751523780ee1b643cf908106a206d493d8cc71f4642148c981790286369c12280a901d23df486c4fa39f9249ec36c879f0682075c91e824b1f461c541c68754a307082c1708332a053443458d902f16a22c5c8168b4f20522c4c80d8b4d2056408c5d98bb517563b1c72c52bfa0fa369a7b8c35102720b8c7b88330a58b33146658f229ffb247448d91ff1ebe1e5293dd27b1ffa4b1495f82450496460c6d39237249d45ee6d582db069a42ea738d169253a39c2915d05b20b229d482e9143245548de1a89085028615640bc5183a4f61b6436e8ffd258a4afc12987a1249e1c5c3bd859b230648dc8bd4eaf923a3abc48d517ba4f6094c3d0877b249e3ff4962871706a245ec0af8d6305ba42ea8bdd24f24f615641a888151ffa4b1438b859b02f205ec04c90bf216e04f409c81671c2642ea91bc79f04960f7c3c792630ab20d449638d6302f2026485f90b7026e04ec0b3918d246e42ea95fd2c5249e49ec38b92bf22f533ce073826f051e4032674d01d24bf2ec478ad04b17f14afe0b39074a2f712a48bd4e6d8f1e390400a9064a2f749ec927871722f63e7c1a88f32a2f71b7436c927b258a166c7fe91a10f221b2436a90bd027a45ec85a83fb0f1e39b495f924f0e2e42dc07387a10ef646ac78a918324be202c1f380a7027633a43cf517b9ffa166c96291a1257e141c2a790b099d30d4491e9085231a3ccc9639237864e3e028b6ce5524d5498e16e833f1d79497e8ed84e11c1e0d4491e8ec302f63cd46b19084a49f1b3c8c18ffd258a49ec38b859b0db21b2436a86dd0f3e1ea43bd87a1249e083412980e71fe237f485f8e17216e497c634826f027a1e440cd879524c610fc2ae843b22da46ac85890e30f1e42146fa850b08a248dc0568e0f1c26444427083331e660cfc0ac908919d232dc6de917b1b564414679801b1e49498e3ca925f210a498a8c1d27b0db21e7c3ce90810416095c3c791830f521dec3d08ff10506497421f916ca4bb1b643cf927b0f3a460c3d4877b0f42082c12b8ff101ce09bc38b92c51ffa166c85b82e121d2059492e9085230d460e93d879d0e2e0d4491f4ffd9ffa06d43d44e1981ba03a48594ffd8db21e7c3bd87a1041a49ec962871704a6039c7f88dfd18d209bc7fe8f33196e45ec03590850ac202a27fec6d90f3e1dec3d0820d24f6094c0738c69075e3fc4137906b1bfa4b1436786d90d921b5436e927b04a6039c170879d24be3e7c3cf924f036e1cf40d981ad210a1e54931843f087645b4858878f0a1614242708ffd1c31498e3c880a91e6e37fc035878f1b4e12ac1fd8dc11f32498c86e52c58d9e1b6436486d50dba49ec39e879f102a15849628f9f05c60b8416e879d2306388c0db81b5035a38ec3d487950ef61e84106825301ce3fc4634906b04de1e4484280a91e6e02946ff878f1d1e0fec7cc90dd0b523f84383866921ca457c7fe832f027a1382711d18324f64b14170879d05c615642b088150b361b643cf8e2306c20d441aa87a90ef61e8410680e71fe242fc137813d210a45ec054908718f6384c0be4e23a30649ec96282db05ba15642b088150b361b6436486d50dba1e7c711879518ee067493391c3217e039c07487a124321dec3c78e731f7e3c8c18e814720fa42140bc5267830205e4842808106fa1ea43bd87a1041a094c0738e8c98ef42f485b831f01ce1e843bd87a91ce60df41bd908518ee36aa711d1830d9e49ec96282e10f3a3c5c57b82e313620b6c16e85590ac247d45268903102a28d438b8c270b362aac36c86c90daa1d1c735874b1876479c3cf920b164a388c85e92bf216e) (q (ReplayFast.packedGroup 6 0xcec63e87551f92059c19d855b0aba469263ec79306a206d419d833f06821c0c3aa92631f92057c632872102f631f40bc51239d16448c8bb8defa27237ba891d12301ce38b47b3856520e545de3678792a247094c716912306a20db2891c79322ea19f471691231e62039c12982e10f3a45dc7cf91db24c641cc38a8c64a2470b843ce80e704a645dc7cf879322ea38b433e84a909c247ac85b856520e538b6339867d1c5a448c9328e971f0a39f43878f92a4cb1ea439087950cfa19cc716912324ca039c0d6855f216d333e899853ea4cb1ea40cd879518ca1c849328e96a24706dc3d4867d01ce448c3ca881f0b0242dc0d185510ea9448e07381b70336164c85b4ceb961e2c348e481e703de36ac7da8cea9c5b158c3d34d939b26366427051739cfa3e7c38690ba9b3b1d3c6ce87549b6345d429690b8a4772b9c8168b03162d46a67cf871121d13c763c8806f034a3c72901d2030f2d3ba68018ee89c6b1e243a74edf86be05bc054517d8f2a29cc8a1917ca24f493c3c84e578676158c3d3516f8f421df48b74ef79d1e00dc92e878f096a3bda8e1c7a919ae499e1b78fbe98ef093c8475271a4e21e7a6cfcdb51b3e42d263ecfa71e5633d41dc8cb9999232e463e4effa4e63bfa711c20921493b3e02a878f1bea3dfc7678e9521e1497621680370f1d37a66f4879c9a73094c69c4f258ae23582927c403216144e673f9138a42b1e9c1758f329d47394c75c87f5066133363d087871f073e0c3d04fa39a961eb267cd0ff19f23caa949caf9241a2bda6a6c71f0ea54b0e3ca8d830e4a36da645d0a10b2a06dc85b4d638f521c1c33386ed21c93bce78883d921013fbe3ca87271fdd42ae3d3823f227d464e148828d0f554ab603f92ac9ee30d3c8024cb3996609148024ea5814602ac0408ea49baf1e5474a8fe121ee207c87750f39d2a43ca753c13921713da67b48ea69f9f3f3c5fb51f18a0a47c2749ce93213d412e8258dd6a07b412c81e4df19be2270a934cdf1138137966f29268a2a3194c32b87aca343052c09f8552a143037c3c8848501d21e5a8add15b0f25495e92b87a89eff3dfc3c951f7836e47da632c1a318c932b61ee8caca45f48bc3c9514da29a1e4a63cc03718f144ee89d87a8a5334a643c852b9a5721e9a925d24b0f21474635991d0a2ef0f948bb51ab80e246aa756c6cf1d59381e7038792a18312cc860522180fa4882940d2810f2d46be8ba91aea02b40543c7511f95fa2bfc88f8af8a3bf09c413e908498f33a3c01e8ef70f3941ce3d3825320e549ae1a88dfc9cab44d47258e5524d629348fa904f20ce3a847248dd31ca231e456c89d315d6396c5808a25163a28f4817906123be4aaa964c55f256d37f637d8703200944ee0dc913a99e71e3c21683df1ded47361a88f48a1831b4c2d090c09ecb2bac5738b0115fa2c7478b4e998ca23a6294cc42d1f330ff48584fbba4163eec3cf4d8d9b1a362c7cc50138656404c94c5175a2ea4a6609e87969ef739645da4e9da4f61e4a7dbc4e107c63eda632c19b231e1e52910c24b0682428a89dc3511ce5447e57b920d20bd3c5e58c8e691bda3c5a965cf7d1cdd37a6863882121353c5e9438f17169e4aaa7f2c6d90ea5346e68d8fe49bbb02c46ee4c639cd24aac5a78deda05a399c8f98b129a730d441b64d319a6234e487a4c91842631a2738c12d1ce1334e3ca872121bd49863d3926121d1491e3d3825321d13a463cf85a31d214a2694487a698fb31f46d352c58f42084c12790a4a47f48fc3d34e1d8f4e095c70e4c79937226ec4d891631c79410e3d0821921493b3e6fa80551b6a12e43c751819d1e02926b5d27b2461498e367927b0db21e7c36e86d50d921ea40da835124c604f429285091de242fc94090bd0f3a039c07487910f423fe48588e192446436410886711dfe10cc6ba926f065e3a4c6d483171d7219646de8f23233e3f241c78d6b0eaa383c37d91811d9d498e2b0926309521ea41a881b50d9e49ec36c879f0dba1b5436485630abe48fc3ce90431e6642ec930824b18f2026404d8095210a42fc96392c50272491c6de8cd3233e42246484c798f520d442b18f33048a094c1259261217648dc91f879d0abe12a40da879f02ea05e479c8e0f191a154c63c8ded024e318c04f84e1217e42dc35a813702760e5c6f492cb1f9239cc7df830f223d37b63d48351246e154c6ff8c8d0f4206d43cf80ab01ba37b43c892a32276427c09c922118c931e63d48351246e06d479c85531bfe05d40bc8c8d0ac63ccc12987a1048a092c93090bb247e1e743cf84dd07ce02ac6f6913b213e31e4910c211066e0e2c91050438d9e1ea41a8856124c61b6436486d50dba49ec2b1923f0f3a3c5c57b855f1556309c8fa8903095228d40da90431f6229348f3879f24162c9417182dd05b626c48c0817502f23ce47098c8d07ce0f7c7df8cc71b563a743c78fc923920dec1b78f7b0f2a29cc61d87a11756445494c92871eca092c1228da7210e03746f687550e0247327b2d075014e1c0c7b251818f520d4491f879d036a1e7c8c0870306c633cc8428f49195e37f465592c9026e04ec18f832721f24284636923399323ed2964c7a906a206d485f8ded01ce03943aa90d91f923c8c73982a7062a0c746368fb499e70d8c38187a906a248fc3ce81b519e61e8496490bf217a) (ReplayFast.packedGroup 6 0x4c1299bc797034a42e28e1ce8521b147ee8fd8dbb22f14b060a692c0990332046d34cd199a2470a999d33320a54cd67b5905ca667447c82e4e4da3de392c726893723fe419a968d2d10f254cc681692e4a65f392471e532d8f4e0b8c9234eb383ae3aca995c71f0ea94ca685d8ca91e654c9e81a9300a64b393c89a8e4b23de37944de92ef1db24bac5228edb1da62bc481890671c9239444dc8e3d1dba396c97a8a3d20c2416c6e892f315da4aac5838b0f161a4c4c0f39053262a41748108f6aa13b337c84e52d19d2a4b42991c1491b4d4c868388f8aa5d34ba46e88aeb25e62c045738b1d26414c3e3c99175261e4962952c7a90ef64a92990cafd25b94c7e4e5812d13914c766e892f326372bb49895319a61e43d298bd2f513c2396a98ac78f20ca390400680110f554c4e6e68b031f764c4658e9310a45f48bc3c753119c0a318a674cbb319d14c3e40690b4a2bb45746d4530d85c21e9a985cb132613406c9785307874a0cb27f2c71f1fc94c165ff906120b637449798ae715fa2c646f68c631cd24b9470092e320a22fd45f98bb31e3240f48b48bb1208e39647b592f120ba3914829905ea25b44b47d853039d424c066e992e8a2e3272c8b889c8a5b31e7457b8fb925b14bfe37d87a706a248da78bc79d15ee4a1478b52fd82724a026eec91d1bba246a96ccb0125b139564e589c9025e395297dce5b25e94be68338e489ce3272c73889c8a5ef0d447994c6f9ba24bca72ac12b0f5535de3a88d771f3945b68ae891aa23f411c7b5517d86a248da796c7930a523cb28b3d16722f93eee7dd911ea3df47bc8b65125a2ce47bc7dd91251ca940a68929028a457459c91551dda2ce47bc7dd91dca04f459c8f79026a04347bc810501fa3de407a731d1251cc5405e8f790169c9347bc7244dcb9f76372a82fcfbb20bd3f4e8928fd29b9b3eec6e65025a2ce47bc812510fa24a443a7e5d1ef1f953b2e8b391ef1d953b4e7dd8ed29ed7459c7b54e4f9c9e459c6375045a2ce393c82252f5a2ce2892979cfbb15ad4bc68928b4c9be337c44ed4de59bca26a2977cdf113b94bb68b38a28a5d7459c51652e99f762b62973cfbb15b54b968928b4ea5c744945a8523b9bca269a920cae10b922b7a8f0cf9f217538de9428e36a3cb4794802515d923a45748f052aba24a2bc45768b07163640bc70292ab24822d3c949923aa5c30d440bd52df990e36aa96ec7a1175646c463152db91d21f6447552d995ce2bf4631d12518c5391689b8e44a5af45a43c94c639632318a96ac79108064372969c6cf0f0e1d4a968c7931d62203487a4f8d8ffa0ee2934ce950b864932967c597259d393e6f889e11c9d37c66f28df1134e49a4905d16313613eee7dd879d24163e343cf4de59bca47be4b090a112bd3e367c691ef0f1d385661e91b1208239646744f1796022b9c58e8afd1c0a3c5a896d287222934be36487250ea53e2689c820d0f3e100c7c44cf38f1e12c467952cd8f2a14c47f08eb69a27344c684522f9c82005c832517997323a645cd51e188ae1e52906caf1160a2c1c57b920d15d5497e8288e591766497a689d04118793d862d68f6099ab0bf41808daa9fbb0fec73fc4b91b69493e92787909e3b36d469990f0a24b2d2489c8b469a33158c3d382530abe346489287a90cfa039c78e87591c5241fc85b4f1d8ac2157c68c91250f5219cc33e867f01ce3a2c78e879d1cfe17ec7ee878f19aa42dc90181b720fe1e4c6ca86c90daa38ea66ac793243206740d28cd49fbb1e7c0738f371fba0ae483e8f77210a1ee401a81d71d66344c8f08137217d3f7613d826f2109344e3cf8c9985723e0464c918d1f6a075c6364f1d9d1615842b1855f1a3244943d486730cfa19fc07382151e3a1e4c36c879f1c3a0e5c8de8795033a48643c791ed04de41f415c4f1da16e352473e8f1c9a33449433986770cfa19fc07387030df61e9c923825325121c0c37d87a7235237f473e8d190a9615342a1855f0ac2352485f91751bfa39f46a490bf216e1e4c6a787030df61e9c8d487010dfe1ea468986c90e823a5c1708d4b0f3a180c7ee84e122f2365c917819d259945e63c987950b124712966d2cd0f213f7680083d91fba1e42689ce7d1a2535260db907f1d2d344e6a782e11e5e1e74689925920e2352427090010b960f648c0879121c63c448bc8089088a43246d44d198df61e9c2a5854d0e021bfc3d48f8b21ce1d0439081b70b264abc3ca90b722ea04e40ce8db50ab243d43c98d190f22486489390e305c20fd46a3878f0f3e34bc3ce858d0bf216443d68ef3225a138470a8d01218d4b3e0db90bea59b438c6978f5c9c531d643a78721033e1e5266ad1bd0f2944862948db498fb3d3c0bb4f1d8ac648fa73cc0e71bea100c1ff8e791e3a1e3a892d1250ac61e9c1298c7d0cfa44e49648f310ab206d41a8926b0aa6448479c51258ac61e9c129867d01ce37fc21d854d015244e496491218f4e094c073813b026e1e4c2af9207036a0d4483980811e660e5c9508325063e3a6c7e483b9055a0a647be8fb5195e31b2891c27b224531f663e85630f4d3e162fd879ca4cb348c867517784f6428a891c1d7214538b672b816898fb31f471681b5224619f48bb870306761d3a8bbc0e7216e38b42b2907298fb448c1298e2d0cfa068c935874ea24738b433e91230e06))) (q (q (ReplayFast.packedGroup 6 0x3a84980920d20aa36b48f392e91ce94e6e6ef933922294de6842918d26f13a463c88403216149f689c820d24fa3a42815d02b12394e66931874ea72f342c85a50f3a1e61e4a9cac90323ea40826fcc5351bf1389e48e917f1235333e6678458a6232bbc5738b0526213d6e7ad8e26a147075c03c90a2a727094c93553918f4e0b8c97b538f8f4e0d4419591091e654e365818b0125262b9a9bfd37f0f4d46163d0879121b2193c74286551d6a46142a9538b8f421e442fd84031ff14e263968eb6a6df09d41cd513f8f4e091489f4d219f0637bc84f51918f2a4644690936ea53715ac85a536f9fc24dba7e2d0871b4d3ebe3ca91ff22863742754cea91f5e1e147e25271860a49c27e2cea91f5e1e5c0da8139217e1e0c07387a098d731ac7714ea99d520b8c3d3504b850e369a754c81d0f2e04e440e8797036a42fc07387830f413ebe7d787a69ceb1e7457b92b31ec94be689a8e4b1c7a275c7e689a31372274c97d8a43207628fc7b591f525f1374653991351c9638f497589d71f9a291c4d189b913a64bec52190391d9a373c8228edb1da628f481d8ea126022bc4818920d149a47d48b390671ba145668ac87931cea4b469688d811d51347668e8d2521b93f6e3d0820d1fb54c768299059263940f65d8903d20962ffc7e28f14a45b48b494d538786160bf419853858f223f848594f7b9bd21e7a815d1b71235415e998913720ae4c245d6902b23623dea9c1c2531fe14e068f883d924993f767ee8792a6ff0b8c923534195ee2bf27cccf990f21465664f8ca5232a09bc9a052778f5249dc0bc4ed59daa1e42970d07f25c146ce21791b2a6fb362c86351a3a3461e52699c20d066949de0a092769cff39fc3c950f1a1e234cc78051d9a1021e3a94dd29b23b143c63c986d9080643c29bdc7951fc236a439390eca6f309bc7c05377a20a369a916c4f124594dd694391ef0116369a906caf124194dce13d879ea1fb1e9c17590fca2431b3c8905371a2963a147a051418f4e09148a0536f8a6a43329b6d11526d740b46ef5369a2721804195536785c63eba99fc1f3267d4a7e747843d01453e5e3d48f970dd64a7a9b2c0fd02514be697c9046a6a3274c99789baa6334c643c94fc79f8e4d42982cfb926094d8e04c8178a11b095c8465361a42e1eb29afc6fb0f4e0b8c97f4cfda0c244645268f6b1f4233f29aec10122a70c0c8a9535b984e44b2974cc6f13464ba29acc43523654d5e78d91c6a6ab34fc2a953538e061bec8745351987e34229a7c14b0f294bb60dc87a89c4b337c6578e24992f1e7c1ff8c969b9b373482e4ce5a1d233948024e6ba22a377a896d12d1cd540b68168e6a9f633ec47354ddf9bbe39aa975c9d725dd4b9e4d18de49ee309147b8517ba2f61e9a99ec7270ea1415e89b9056a53b272c4e4929d2679442689e91089fd33fa43ce4cb399661e9a6e6cf6b126e33f2999c4ab07fe36d280bd01726663732902d2050f2d37ae6f5879ea5cb410481f4e61a272083477d4fbb9b9a3eea7b7cf6f1ce549a693485b91d2944b689687a8a4bf0ca485d5165a2ca36ac92f8e009ccb422c3ce4cb58f4e0d5465a8f32a0af399c82b8bb3205637ce9848df31cc9442689c82af213d44f689e9108a5e347e46dd8e98a04734643464fd1998e369a6f5cdeb0f1d443e3818f9f0e2242ea7bdcf7b221d398e7318fd0a0c7398c8314fd39fa6408a887d10f2045415e7e990569ccb39949784df19be23982977d2ef1cc13b666f88ed8a5c74bbc76c4de59bca26fa91dd23b137d38f66f289bc9ca348ec4de4e499c92394280bd0171c7939a673492e29ccf399c9724dd59baa4b9a730ce6125d53b6676c92ea9cbf397c9764fcd9f9a4bb28e2d1c50f253ba61298ee8a5fb4bf43cb52f7a5ee1e9a6a4c1b51a913e367c68e72a053157c3cb52c3a40a1e5a632c77b18c935fe6bf92c29d4f3a9c3cb523da47a1e9a817d1390c114bd68508488a3cb47943d351a98e0646a2713c7031c4d4d2e51e89b926954836582920d15f1397672e92f4a05b2c5c81692e5163640bc9718ec517fe40a29a6c71f0ea547ce81792e29b9f373c973531195fa4c4292fd1c92555391670487a89bdb37b4722925e9f872e645cd86630cba1eb267cccf91b5544c6898848aa2bb197c32d87ad1a8e354a8e9c91b23a6457267ed32f208d3e567ca8cfd1f854cd699a92e6a3d3021c8f44e05a33a4212925c06f249546ce31a91b2a0ab415470291f316354a1e3cf8b25250d38de8248e36a1a717e4869534b93a64bea80dcdcd1f762c0c58c8b131bda406c92fd2e525e2497a99cc9e10f263b7499c5149887245229a4d0f50ada154a99acecd1b9d4bce38e8752a68f32749a34f859d0a1e82774c7a11dd2095c7c290d69ba339246e88e3d25e6411c57693349fab3e2c40f90e6a6832c8c66093409c8f391c7ea8e6e9bd700e46f55347848a471a9a2c7210eb14d0e318916a99d3428485b51ef8f3e2c948e792aa9c97392c8f75287a33a4aaa814d02916264a1c80d911525e234247d8902b187a46c46745341961a4aaa99ad33526254cfe0f88fb499d339646749040a5f34be471e52e9a0b626e483089d325f628f299ad33520a538de6318e371b51374e925878e9cb73b7472d92f5147a418481a922b1ba64ba299ec12d1b554cee3d08e8521b14ce672d92f5147a) (ReplayFast.packedGroup 6 0x3a84719913f04962eac9808ddd241a4e348338e13233a40b457e8fbb15ce414c9d08dcc9c270d446d391c1210e384a70ace150f2d3e8e2af8797027245d468d87930db21e7c835855924c635ac2b1927b09521b2436a8e8b1f4606dc0e091eb1c7636549eb865f25ba46f47948ca71c3a4744742879d09c24d6480090870f1e34d492552dd8abe1e5c68d87930daa1b247d181b71c762aac2ac8a4d1ad628d44f091e7027226c472892e3148a41345398ecd1b9e1e548a189d71f9a29048278ea1260248342b091f5120639344d189b922ce31bc9c68b1d1c9e40dc7698af1206241546ef917524c6158c61386d90f3e1b3c5ff927b09521c0c3a68e1d18761e7457b92dd22293e8e2af8aab0f2e346c3c98559149a35ac51a89e10daa1b248f38139136239449718a45209a29cc7668dcf0f2a450c4eb8fcd1482413c7509301241a15848fa89031c9a268c4dc916718de4e3458e8e4f206e3b4c578903120aa377c8ba92630db21e7c83591b10ac6309c3678bff24f612a46e98e8b1f4642dc61d93dd222a1c0c38085431c3a1e7457b92dd1c763b3c6d68e951d6216242c38dbd21de118c681893726c2344469e91c526ae19543b3825323a62fd45d58dd11c01344623189371a06433c6918d10a6c340049cf83d907c644f49b04d11a27e27844d88e5125c629148268a731d9a373c3c987952286275c7e68a41209e3a84980920d23ea39344d189b922ce31bc9c68b1d1c9e40dc7698af12062415427091111f3e092c12992491bba2eac68890671f724cbc99c51c59b7a158470e879d22ea1e7c83591b10f2612a474584d109a634f49ab913d04a6435490b8d1123894d5e70e879d227e2c943cf8fff19ca0b74193916517560a0c80692911ea633147b093571e4e3f7a96ed06b1b0a47449598ed115ce380457e92dd04a60a0c806939f0cc2364c2708d971f153e1665191c71b4e44f470d82531b763e1486b4d1b8ac61e9a6e9cdd30ac61e9a6e9c55f1ba61e4c3cb927b01ba346c903854d27b948c68c68f809ba71e5c06e8e149a37157c3cb80dd0f261b54364927b0db21e7c2ac906b24c6346c0db93bd0a9a4f7268dc7950e42157c3cb80dd1bfe346c71d8d951d0a1c0421984350eaa4f746e94f29a37a1d142af879701ba3ca43cf92311d1642dc0da87a9036e1b3c36a86c90ac641ac76f806f0f1e480c6538e3b1b2a3a149ac879d247e4edc8c14edf8abe1e5c06e90b91e521e7c83590b702721b2491891eb0ac61b548de828b0e8a15840da87a922ea06dc9018edf0f2a329c71d923f1b0a36549eb879d0cbe3a14844935909c21e3c1ec83e300aa49348eb51bd8abe4eac2b091a4a7bb157c3cb819d0f2a1e4c0d293dd0ab246f493153dd8abe1e5c0d2874ea7b7157c3cb80dd0ef641aa9ecc379060a4dba9ebc7a90cb6365269ac79f0f2a1e4c125824504ae369c3ce936f04ea0f7c1ec83e319961e3c9268f8121da42d422f9108a1e71e4c3ca90f31d2a34d46d653d58f2e06bc85e53d383463a7a72fcfcd1cbe278c8a189d29c531d64714907f27794f469b4877b268d4f3e79c921ea0d30d4483453cd8a6a487a9e5c7a10bf63bea9e4cdb51b123ac27edd1750a4a42fa7d1c1a501ba4ef293bd17522b132463c984a31bc54c7676c91351c96419c7248de513ae3f34523901f1376274c97d8a4320723b346e790451db63b4c8238f6b147e40ec750930115e240c4906934b263a490e80f90471ed641748138fa114994b1e9639243210a1e8412987a90abe06d485b87931c2e1e441a88c91238e157491a91bf24ee369c0ac82dd1f45490e3d48ca10abe06d47b38e170f22490c7ed879ea4871e4c8ba84a91e014b1e3d080e704a61ea49639242a78f3284652806b238d455e0ba915702f149263d38fff217644f41a89248a78b41fc85b53a9a75242928dac13923694f0e0d281b5216d4f0670d909ea77f039c9dec55f216d4d3e29b934e9fe742d46cf8ff29f4709141a7836ca443075c14392209cf31e848368e790f3d388e3d0824f1c45386e12982571c35353e6a78fa2a77739b46d34c8d991a05a29dcd05d20a63eea9dbc795074a1ea4390877b1f2d4ed62af879701ba42e29d9c72f21dd4ec64cc8117133536066c08d8723cd4ebe6be8d8323cd4e36576938ca75b1e542c28cd29c37386c3ce5191884e46427eecfdd0f2545b66ab916ca7573f243aa53a985021d3a9a3c721060a3a2c3a94e318f2e06dc2c64f438f2a3d0c7184e2b8f2a052c715515da2ba1ea28c8cd592321448689087929edb3db43d35333a6661e4a744ce890f414a7e850929ea6bb0b7c9ae53598e024d62651cca3268d47ae93d91ea9c9b445c726516d9ab645b29d3c7a704ae3ffa804c0e720114d56252935521694e966628da6a74706dc2c090bca7434a149598dd6a73f094c8004e15833a480a885d1171c96268c4dc89d31dba272499781851236419a8b6d16d1c4e1e4289ed13d22161e82701c6f51c05342670091151a1238547d85351a09e40ec5268a3d1f424d4497d5003a3ca40143ce900319994d2e724934b19f94e763cb81b5217932463d0807700d6094c03e878f1efa3244634927d0f3932461268c909ceb29348fa905d203e447a7eec6d51fb94bce8cf92f31b594ba657b8e4f1d923b4c71e92eb148a41347668dcf1c66275c7e68a41209e)) (q (ReplayFast.packedGroup 6 0x59c85e506b812e026c91490be9fef346c7fb8e789f1f07141d28e869f83068c63293989bd739e46fa84031bd54d9609c9364a2f33b1c8bc87a09cbb4bec72e89e32286411a811d02321a93dee89e870305c64f6e38990e89c23151c75b4e47a27a1c0c73e8709200932466ae91909f573a243cf4e1781ce4ef2825c39b26de412a7fccd1b0f4217f47fc4e0b9c161e729bbcf4726ed4f0e07393bca66f346c49a4e799a361e4284ecce121394a0601c80a69ad7362c9345279a4f21e4a9eec1ad2779378e3c984a51bc5374e6ff881101513d6e2548792a003346c3c8879309523c0268dc55f0f2e346c800879301ba3d6c3d08dd30ac61e9c12993dd095235ac94091751cf236d26e9d0011a36374c3a88f5b0f42157c3cb80dd0f26346c99b93c31e5e1ea473c87771ea1374e6e985630f4d374e2af879710561ea40da8fc91eb61e841298dd306a21c5c9144f5b8abe1e5c2b080dd0f26400468d85630f4e3d6c3bd87a9036a374c9e193bd1c2e3f6c79881391e5e1d440ce9259235e3f243ca8fab192241ec9a4855906a237fc2338e73247e48a47238ca306161e7465490852382369c8449157210e37147084d6b8ac2400468d855f234a3f243ab4f5b8abe1e5c2b187a701ba40049ee90b720fe400468d87589c4b389466f8f5aa503157c85c4e159336046c4cc51a78f521dec8d3510f93c23f32800c55f0f2e400488780dd240d443e800855f0f2e1bfc68d87a9221e1dec3d080e1216e385485c87930f2a3cc4940925909de4e7c3ce90891ad54e7e37d87a705c209349a94d6b8dfe157c3cb86fb0f4e1ea4887877b0f42038470a87951a36400485c91751e6245347d28d6b0e064e7c2708d9b1c3a4f6c7bd510fa002157c3cb86fb0f4e1bfc68d910f0f42038470a90b9216e1e548ba907f1f821e4c79881391f1e49648a6879d09de1ad49cf906aa21f157c3cb80dd0f5240042af87970df61e9c3808d1b1c2a42e485b8795036e41fc8878e7d06aa3524952865523223ecc7978df5215a3cf478d82790ea5443e2af87970df61e9c80090b720fe06dc85c91751c2a1e543d486ff0e06346c8f2910f0f3a04e47988793192249648a684ed09c613bc7f593d723ee197c7db52818abe1e5c6c285331ddd40062af8797033a1e543c987df0df61e9c37f87010e06346c8008f9f22e645f43d4872125021e843bd8d91036e3f6c79891d122994a0637d87a72002094c8d450018df61e9c80082530abe1e5c68d87a1250241fc0da81a51fb21ea2940cbab0f4240042af8797033a1e543c9914314e627840d28c3b034228d43ef86fb0f4e309c37f87010e06346c55592811fb64bf479892591bc626c47d58559149a34143bd87870f523ec41a8911523ca158448191f5049639348fd92e89a0b157c5558797033a29cc0d08a3513c21e543c991431db2291437f87df1fb64a0479892fd1a3649642ac8a4d209a3b346e78e4f1db63b4c8a693af136239444eb8fcd1482413c750930115e240c42718f2f1a0a2eac3d08c630f3a2bdc7898561256639f46c9890315d60f641f191f51c9a2c047e189a31372459c63793111c89318e37d87a704ae4002789c55f15561e5c0ce8a73034228d44f087950f26450c76c8a450dfe1bec3d387df1fb64a0479892fd1a3649647d58559149a41347668dcf1c9e3b6c769914d275e26c472889d71f9a29048278ea126022bc4818920d20aa138c7978d051bc62eac3d09001034a30ec6b58c270f3a2bdc2b092b312062bac8fa8e4d1602268c58e89b922ce31bc5738afd1e260f641f18fc318c639141a887a91bbe1c84768911522ba38047c586e117fd39162af8797033a1e540d28c3b0df6309c3818d1b24be44b43908fd89e27092c5d587a1187613847078d9b1bd23c4c3cf8b251c8a0d44816919d2381400637d870320ea40043d08d1b0abe1e5c0d287a9033a1e543bd8e08a0031bec3d3855f0f2e4d4c170819d0f2a1e4c37f870325121f7c3ce900120ea1ea40d287211bfa39f46b58d1b1ade3f6c0b790071fb2158482150078abe1e5c8038283201a1dec3308d489adf1e4c254819d0f2a1f7c8a684e11b3637a484d879f1a32401a6b5c55f0f2e1bec3d387031a3644f483a8dfd26a61ea41aa8d6b0ef61e840708d6f05c21e7c3ce879323c6325c94083270ac2429482180811f35325e89e816f0ac2410e0548f3701921e3c8218c96a3c71e4c85b91e302de4ccc2b090969ad7157c3cb86fb227a1c0c83a87a91a3635ac0d2819d1c121e526b5c55f0f2e1bfc68d8d6b0f26360c25480dd2406478c8a687949ad71bec3d3855f0f2e44f48d493530dfe1c0c94482e10f261e7425480dd200242dc8f1906ba3ee13826e9c797036a4a0268dc55f0f2e037468d855f0f2e374c74587930d9e1b5436c86c9095249ec2b185590f3e498c8358e150f2a1c846b59255276a4a047788e3b27ba06d43ce87030e02150c6ca913f19a63adc32a8e850a0e3f847558d231b763d5c8e5806f215135ae2af87971a361e4c36a86c923ce15848fa89031c2a1e5472689a30ab2498c390914314e61b643cf906b1ad628d47278a4d0ac6309c592927b09521b3c4f08aab22ea04e44d88e5125c6291482690371da63b344eb8fa31b9e3f349e18351240e26e45208c3b247e4f748b3904f0f3a2bdc38187010a8645f4935939318de) (ReplayFast.packedGroup 6 0x3edc90c8d1d23d24d5485a90dd1ebe38ac6858d29199d31d62af8797275631d40e38561234931d63aa85630f4e157c3cb8c75258e15747e093c4a58f31d42b187a70abe1e5c9d591a50ab23f0263ac5630f4e157c3cb8c75258d47163cb819b240531d63cb8755231e4aa49e24f619ec231d269ed18f24c54e0e9c187a09a23082c8095361a5fa4e128acc79325fa4562681c55f0f2d3e8e750903514ea41847d18a3c9d9f240c99b524b8abe42f269ad2fd21654d662af927b0f2d329e12980a89ad71e7484c8d6b21354f6e89e93da9e53428485c4da59b5a467c6d28756a37b3a6c4158750a313157c3cb914d2312157c3cb914d21ea1e548088fad06e631fc82552dd89963c0a6e6c7a91f22209c8724e13a1424f72900cde720ce480498a4ddd8ea220a43a952d99f7a4372783cf070f2d36966d28516a0932e6c5cc829305461e848d887a8a2f345e482487a8a2e347fc89a8e4b1c7a2bdc3ce8e4f149a47d476490671da639244dc89d91cbe4bbc5238a41209a413c7668ea11b9e4c04719920d20aa45c482d8c6f15da4e3458e931125b24acc27b8daca2e347fc89a8e4b1c9226e48308a3d1f464cbc9d791711d2a278c9a55393817e1eaa7d1cedd1cb93de601b8f78a23f41747ca911e9a6f29cc4f091e70f2a47fc833932f0f26450c8238f6b20ba414c8ee905f20ca4acc6d68d371d613c9e6fa8fb725fa1e3c3cf820d1e4d3d3685a856b1e9942a66688f4ea39744cc22c5021a03e27843c98edd25f628f4830905b18de2bb4989905320ba3dac8239021275e45a29d4c20d2751447e997911e9c470a047114eab8ad2351c27d53b5810e42147a38eb384960a1c759528184ae4a0284bc7a906a248a2999c79309523c027cdd3bb266d325e3938754a39b131426691cd1d85478e3d48373227533e67a38033014537a63ce83d90b7e37a2910c79d1e123d8c1ec90c6a7131e547de9388a3571e548d5922102d246dc08180fb19f1410e3d487a11e4641d432c913d21a9401e7ae8f7524c539e60da93bc9d230f64781531d9f6e1e3a9a1c7a11e3635749a14db19b621fa47ed4f0783363c1a99bd3372639490e99b92429a37346c748534ba66e4d2a9d0d3a11cf140ae8158e789fbb3f7473c5351a66e4d4293ed27d1cf135be68d8e90a2174cdc8855009a01239e273ad3371ce94e5699b9394a2ff45fc73c4d1d9a36347277bcef71cf1461668d9184a4e349c473c51b3a36639e27cccd1b1f3143c68788e78a323464473c53859a364e1276acd1b1da9468e8d18e78a5f34cdc97c537ba6f639e2929cd1b24a53ebe99b8faf1cf1389e7138e78a717346c9c54cfda66e33f2997d337265d392699b8e489c974cdc7255325a66e4c92679ccf31cf1493e68d924e9f133e2473c52cda59a39e296acd1b25a9449e68d9126a4bb497473c4c7998f239e2892d33722493bce68d8ef29baf375c73c52999a364a627f7cfef1cf13abe7578e78a5474a8c73c52bd9a364af27fecffd1cf1466668d91989dc3346c7704dfb9bf639e2722cd1b24a542c668d90b09ebb3d7473c51ffa3fe39e278fcd1b1e3d488e68d9222a36f46dc73c4e079c0e39e27f1cfe31cf1486668d9218a3bb4cdc8ee5027a66e409a810d3372041407e99b901ea04b4cdc8124fcba66e3f2a765d3371d953f0e7f18e789fc33f8473c4f139bf639e27b1cf631cf13d7e7af8e789cef39dc73c4efd9dfa39e2782cd1b1e093c267848e789e23346c7884f039e0639e2780cf011cf13b5e68d8ed69d7f3afc73c4d659a363592760cd1b1d813ad675a8e789d77346c75d4c6387ee39e2974c3f51cf1438e68d90e29c9b111473c50dd9a364372682c4811cf14bf62018e789b230ff473c4fb787f639e28fbc4331cf14f5e23d8e789e3711fc73c4f3d890639e2856c4651cf138964078e789f67109c73c4c89885e39e293fc42d1cf138d62288e789903117c73c53cf88ba39e27dec44f1cf134e62248e789e9b346c7a650b39a3642ca771cd1b216133762208e78a317136c26a8db4a51b4a348c552a79cf242849534c919cf21e543d492a50e423242706c03705c638346f74ce19a36486293ad2751cf1383670d8e0ca28339e41a881b505ba1dec3c487870f063cd48a090bb26521c0c19b8ce119ba337c7718d39066242fc189831501ca036c04c809f02ea3ef49e74d399cf23b8c1a881b522ea3cc4780879324c61d447f191af1f921e3c8708f231ce634e4190817920fa3202771c55906a206d416e8ee3012a158c7b64ee39bfe0b7477193cf06d93b8e0bc8dff05ba02749de93cf02ae42ec37d8f39243d4f3e381833f279d34e616e8d390f520d4477180951eda0db43c1870327321e4a69cc7a905ba0d4404d8f6d06da1e0c38193990f253b8e3d482dd22fa1ea41a881b51e463b8c93187929dc70b748358ee3010234e471a87a09a7334e419e8f7c9c6b39e43a78e350f0642fc85d91751fc63cc493f909c9dc71584055506b9cf21d3c4158fc91e4641fc3d483511ce6326c07380e501b61e8471a8783062a41ac95c8f3505ba027404f8099217605d479c8ce119be487c7dec42d213a3ef4771506b8f520d447e4907f1ce60c2c18a80e521423c8c64d8fbf22ae41ac04c80911f6a41d49148c890f26346c1a8923f1f6648643c7800f1dca3b8c6578e249913321c64492e09f67))))) (q (q (q (ReplayFast.packedGroup 6 0x36742af87551e0e1ea4632907f21793c1e2af8d9d197e1d54783907f01ce42fa783c6d51b3a158c3d3855f197e3c1c3ca918f24c6325c9d58e9b0f3e3a2c3678ef10f3a4a341a88f23254e4ae47df90d9271e196415182a51f3e0b8c78f878f01f64ab478290d90cb23c7c3c786630cba1e546df863523f2427c04080130c064b047728e351d1e47c42ab855521ed36762af8796997f32fc2af8796997f32fc6ce874f0daa479c36793ab0eaa31d451a8e4f0ac6309c3d391751d362c9461d855f02723cc455589e1136215847288903234a4b8c0e08a450ab2293493191f5209a4cac3909117206e36943ca8a751c963b4c5d5910b1d9a268c97d8dcf137228f44ec90611f9a416c5208c6f209e3a84980920d15e24e348188d270f1e3edc951921924fe42d486e8d1d269e4f5c9aa8d0b23d2467c7158f5f0a7a14fc6df912b225e44cc6d48e8508b21c1c920818515ce13ec7558d0f0dde38bc8738b0f06a240b491f93409a4f157c5558c75146a32fc3a786cf13c2367436a91e7027226c472892e3148a3a6c8ba85630f4e15842ac8a4d209a1d54931872114ea3b346e78e4f206e3b4c48191f5222e392c4d189b913b23f34520904f1d424c045789031275646943ca910b25f628f4830905b18de4cac6d28bab236207040e38e8b1e622ffc61d8cf91a4e3edc951927f1a3a4d3c8f48f5e99f304dc09d8c270f4e327464f824b1e6e33e404191ef18da377c88a8e0117e6484418f833d1ffd31b63cf81d70f4e092c09b813b06a241d47b68cab064e0c7c7c08c6d24660ee2693cc75197e158474d879f0e9e1b3c2b187a72102157c5558a3513c2367436a91e7027226c472892e3148a45d42ac8a4d209a1d54931872114ea3b346e78e4f206e3b4c48191f5222e392c4d189b913b23f34520904f1d424c045789031275646943ca910b25f628f4830905b18de4cac6d28bab236207047988bff184e30ec69391f70c6a487c8d0908323d234ec9dd8e01222a377c3b0835121ae3a0c91353bb9ffa483494393bb204134ee5fa8ed10eba34ec91390d69a4f31d465f85611d361e7c3a786cf0ac61e9c840855f155628d44f08d9d0daa479c09c89b11ca24b8c5228559149a41343aa92630e4229d47668dcf120647d488b8e4b134626e44ec8fcd1482413c7509301241a393c81b8ed315e240c482a93ab234a1e5488592fb147a418482d8c6f271a2c749958da5175646c40e38f31184e2c9461d902b20ce4cbc69391a1029237fc75a908d19464a1457b8da715ce4ce457e919d26d9349e65f8d9d0e9e1b548f38c750ac2240c74d879f0ac61e9c36781390ab247d43aa92630e421e548159067265e42042af8aab146a27844d88e5125c62914526904d14ea3b346e791171c96268c4dc89d91f9a29048278ea12602483472790371da62bc481890552756469488592fb147a418482d8c6f271a2c749958da5175646c40e081c71e62309c5928c3b1a4e154c6ff8eb5211a4a1457b8ae726722bf488a8ddf06a240b470281789a4f32fc9d5855f18ea15848d281c10ac61e9c74d8d9d0e9e1b5409c855923d21d5493187210f2a40ac9958da5155629d45268a3513c247d48f389b11206442c97d8a3d20c2416c6378bab184e349c2a093749a4f39449718a45209a3b346e78e4f206e3b4c88b8e4b134626e44ec8fcd1482413c750930115e240c49c6920d23621b3c5ff86d5164a1e7c61d8dbb1a3a14e46938da70a0e3b44832919d250e272c70091dd202e445457f936aa6eb32fc6ce874f0daa479c63a856112063a6c3cf91750ac61e9c36781390ab247d43aa92630e421e548159067265e42042af8aab146a27844d88e5125c62914526904d14ea3b346e791171c96268c4dc89d91f9a29048278ea12602483472790371da62bc481890552756469488592fb147a418482d8c6f271a2c749958da5175646c40e081c7026e04ec6138c3b1b523dcc7908e85250a44e49ba8f371e72095c1a88af727354dd69428ae7164a28d44f08e5125c629148268ecd1b9e47d488b8e4b134626e44ec8fcd1482413c7509301241a4e3458e91f31c9e40dc7698af1206246c43678bff0daa3a2c3cf8c3b010a42148c6808926ea467458b933120a22ecc8a3919f22d24d546a18df520ca43ac8ee81d915fe484458993091a11451e38391469b4b158c3d38c75197e15841298e9b0f3e1d3c10693ab0abe46940e081c71d163cc409b813b0eaa45d464c921f1b4a15649a78d591b7e498c8f487211ebe1e3c9bc8f369ebf1e547db921926aa42d486e93d71c56342c7af8cce9933094c3cf820d1d6a49fc6e98dc10f1e02048dd8c989b4b158c3d38c75197e158412993ab0abe46940e081c70e9e3a2c74d8f3122ea1e7c90f8559269e47a46d290b51f6e1e3c79b8081236e46ec80651b79f6e1e3c3cf820d055a41f479390849b4b32fc3aa85630f4e1d3c63a855924c61c843ca921f269e15841298e9b0f3e08349d5855f234a07040e38d9d0daa3cc409b813b22ea141c69f8ee321ba369468e93d70cea342c6d48e2b0e0e14f429f912b226611640c280bf236e13ec755827b0dde0ae487383a70532320a65fc7a118ea158c3d391751d361e7c1068d030abe3cc42b080e704a64e0c3aa93ab0e9e31a413d8cbf234a07042ac9263210a4cac3908f371ba61e543c7921f2342) (q (ReplayFast.packedGroup 6 0x6b499e4e258f261b642af879725fa42cc86e90a11bfe389499e907f1bba1d443d3870304a602a40b790049e7b3cf43d09145041a47b48a292ed1e7a1e841408d3d1fe13cf66ad8d5f1e7a47b40d687951f7a06d43d4872d1aae3a1486885d9228a17942f185e7277e1df40db92ed1b864e24876938521ba34fc8508e250cf237fc883918701561e747479089213147b62af8796a77f3cf49df81ad0abe1e5a9dfd3bf0abe1e5a7b4c0391ed247b29dfc7951e7a06d43d4872d036e4efc3ac8fef0f2a3ef42a392d50f254efe36c8792a5db4bb436c8792a5db3cf42af8797035a06dc83f87510f2a3ef47f7854725aa1e4a9a6cdf7269a4bb43ca4f3da28a3cf49df933d0abe1e5a94cc6fb1b394cf62af80e7217e45d499953bf8f424efc3c7933d25324a9c8ba8e06a77f1e849df92a722ea40029dfd33d0f42356c3c98cff25fa4efc3d38ff71af63f643a887a924d644f49289080a67b1b643c94f3d9e7a157c3cb4f3d9e7a45146e185630f4e4cf49e18e33033e4aaa99ec5630f4e157c8a28d570f424cf43ca819f217a3bf48ba81391f32395c3c9813f09524bf46708d351d761e3c87f91ab1b6a371c98786d720213e6699e8795033e1e8477e8f991b6637fc68d87929f331e8499e8795033e3bf43c7927f1f3136ce99e8795146a067c3d08efd1b66346c3c94db38f423cf42b187a71b8645149da92810f3a4cf43ca819f0abe480c07280db1dfa42f48b691351c96240c8fa90671c92458c3c987a10bf6157c5558a7522da44d4725890320ce39246f289d925de41148878a471db63b4c52090391d9a373c81891751756356c97e8d351fee393486d913d014e3a3c6d984a925fa49fc4d8917522da419c6af8d5722f24c3c6da8d9f0dae15648f38a4d265e04dc8278fa3260248348109065262a35046dc90891a8a138299ecbab0f423cf42b187a70abe2aac8fa8903228a356c6af8d5722f245b46e18fbd267a1e3c9da8ea7034628d43c989e125fa4d848a190dd1c3237fc6e98ca31d7e092c6d380371cda26c499b819f14e53a9e3d08d5b1aae3bf49b08792a5571e3c99e8794a55b3ef49564f3d9e7a3ef495687929e7b20442af87931a36428497e87970f2a1b647978e80a28b45143c9510782de3d2299ecfbd1b23364493f90dca28b45142af8796a28b45146bc8d7b25fa4cf436c8f9d0ea237743ce87030f4e0b8485d910706a209343d48fd90f414cf68a28fbd0abe1e540cf81ad217a45d47988f00a06b1e540cf81ad2779451697e89e1164645146ad8d5f1aae45e481a87a117564cf451a90b321ba42847128f3d12061e5c555928b2556480c85c8c8b25863a9c3ca92770f5226c49d7872d259a3eba945c79725fa1b6479790bf036a4a2c83c52aba3ea45b44819067226a392c72491631bca4b8c5228aab0f2e393c6af8d5722f2067c3ca8a7322863b6c4eb8ed31f9a290481c8ecd1b9e40c44e992fb147a40ec7509301255631bc82d9167149a490c902c9b12695490e3cb8dff24ba04e40558171217d458e4dc89bb1362458c997533da5fa437481a933d0abe1e5c0d18d571ab6490c9b090a1240a4ea43d4855f0f2e068c64585492711490e81a933d0abe1e5c0d192fd0f2a4ea485090b2a7531e5c0d690b6a67b1e849df90a11e7a1e5c99e8795035a066c85b533d8db2154499e52ada5fa356c6ab92ad26c140d697e90b321ba42846ff881124fe1e3c2548d3d014600e43ce8af70abe1e5c55593ab1dd640d43ca4eeb9d36400281acb23228a27848b691351c9642846e1878f1ef226c471e92e3120647d48338e49137227647e68a47146a290481c914326a240cc6e7934b206a4c049068b1b23e6411481b8ed32062415497e8eeb1abe355c8bc8a73275231bc9c692ab162e2eb49988d0527ae41447e98bb51cb24c245898fbb15fa414c573924315c22b7c95990651c8216ec2e392d124f2148c36b8fb9077e36b2956ce2521b93c7e19d87a6a3d7157c85e53d58f2e067c9ea4f938aa228d2783cf071f4b49ec3a853bfa5fa42ca903c56f21c54e3e3bd8752a7574eac9c7855f01ce481a9d5c7a927561e4c2a893bf06763674415927b0ea14efe9d5938f0abe3a7c8ba80e7277e094c3c98fa50952158c2b091071f263e7c0b791811e6e13843c791eb1c0d3e962af8fa4a71f1e4c2a881a302ce367493d938f1a7a41d43d4882b0ea14e3e2a881a31b3a1c5c9d5c5630f4d325e4dc89d8a553275c7e653a9a3fe44d472591f51206419c7248a73228628d482d934b1362458c99789bb0ab229348b350078ad64372796c6d11e593a4e78490ec9a7b158c7a853999bfe20440514e9ba2ea149474052938d023b8a719d3b504a6039c79b5031a06238cc9498aee997f06d49e1518f8f2e039c7b352b7a56e1e5a6cec7931b3a15648c787a1251a1d3c74584a9197e3a6c3cf92a719c21e3c2b187a72732420469e90d91aaa18d48fb865f1fee348477d8e932106401c284921c9a7b3c1c8c78ce10f1e15642548d9d1d361e7c9cc91852101463e6ce80e7197e15648c7928d0abe42fa8c7cd9d01ce32fc8c787950abe3a028c7d18f04a636740738e9b0f3e34f49d4518f8ac61e9a783c74f1b3a158c3d38cbf1d161b3c74d879f1e0e1e84106832f0abe039c129918f256a1ea28c7cf070f4236742af8cbf1d3e463c9544f07997e) (ReplayFast.packedGroup 6 0x476493d877b26b646bc70387a90f1e45f41bd907505ba0c9c19291551ce23cec917856122c23b3a8ecc795267635ec3a991d90ab2498a8ecca751f26393c8b691351c9626c471e92e3148a3b6c76987950dfe4cec6bd87530d92479c4d189b913b2443c52090391d9a373c81887a125a630ec5d586fb184e1c0c0d68f3d164a1e7c6af8d5722f23a148ec8e1327ae341478d81870302240c4e491f51c3a4be488590670f3a2bdc75092fb265e48142ac9301147a411c82d8a4d241a3dac637905520ba4e345769053163a3eec989902d161e2c342ee81e703de3ed40bc8e7d06a23f9c8d38ddf1a964c1488a51d999c23f748ec533b833e1d241b98e1326761ea26bacd030abe3e940cf837324061ea48508ce10f1e35d43d0877b2677355c6af916b26763fa26bacf3d0f3e370c2b08e3299d31b3c3bc8758a39f158c8e74fdda676156493151cf9a0604e4798855f0f2a06b48ba8d7b1e7a1e7c8e78e0719c249fc7db8fdd24f6428486e90b519d235d40cf92a11f4a35e43d0820d1a7a32b46fe9075222239f49904d799a06157c5558a7522da44d47258139136238f44f092e3208a1e548e78ce12142471451a8a451db63b4c8ba8fdd1c0e1b248f389a3137227648878a4120723b346e790311af606b493f8fb719d2067c7d28c3b24f64a8486e8d791aea39346ab8d5b22fe3cc485a8e8b22762ffc95e8d05120647d470e910b0f3a4bec2ac83df147a293481d90611d42416c9808c6f246e3d5c6a08dad211213848388d451b36434a91bcd031c3a1e741ef913f035a41ec8508f3d1abe355c8bc8dc31e8e466c5d58cf9210a369c0558149003a44128cdd0a11e7a1e7c6e18d3d0cfe19ec8d4919b238d473e3ca8d7b2276340c0d68f3d0f3e370c6ab8d5f0f1e473c91b8fa50e061bfc83d877b271e3a148918e8b21423c6c70e913f1e8e15648a99325175634f433f867b2352471c94f919ba33645da8a9cdc31e8e3cf43cf80831e6e02ac89e8d3d0496435c6d39139029202e40bc91051cfa0d441b080191f160ccc8a9915ea39f3cf43cf8dc30f424e542b08e331f494e563d08d3d1e7a1e7c1068dc30e0642ac2b0938301ce3d1c13d91c6a64b1e3c3ca8d7b22762ffc613916d226a392c6818139136238f44f092e3208a04ec09b855f155606b453a8f3d164a1e7c6af8d5722f2370c91b8c3b1f4a1c0c7c986ff20f629149c78edb1d161b2476991e7134626e44ec910f1482448c81c90a11c263c6c76689031b9e47d489f910b206215647a392fb149a28f482790611d42416c9808c6f241a4e349928cf9210a369c0558e6d00664e548e78f6b277240b2891cd571abe3a143bd87031a06157c79e879f1b8615848d29081227e408c0e3933b1e8e44f489191c69f4b3e946ce52379a061e540d6819f1c2648dc3d491e320f60d4418983371f7e051c7d352379e7a1e7c6e1877b246e158471952379e7a1e7c6ab8d5f2676420289dcd031e7a1e7c6ab8d5f0d9e0c8c194913b0ef21d643a98703246e4f6c0cf90951cfa1e8492b916aa05b2c748f98b19266241445d98b13205a4c246ef8e59207a44526bdc7951e7a1e7c6e18d7b1ae63c8c64d819f27ba428467090e30f1e37fc4088e33276a4a043ce873f21b1326e2af87969e473c8c2af87969e471c7c3d483511e46326c9648d3d06d94b2664d87950e3e1ea47e4913b063e4b2264dc7950e3e1ea47e48f23193644ec0dc83511ae629d46af8d5722f245b43d08bab19b2338c94e91410f124d6c5558eb9063e0b8c4f08ff5254e26c451a8ce10ac247d49178ecea2831e846ce8dfd227a435418f92a699370d4464d87a105ba336691b90bb0f06367264dcd3d06a20b741b64f238e3e3f2479187a906a23cf43cf87031b3a326c66c91410f4208349c182ab0e2e3cca8a0c71f0f521c0c6ce85592281326e7e4871f0f521e540dc83511936051c7df4c9b8e3e1ea43ca81b906a2326c2ac817899371e546bd871f0f523f2489d870306a206e47918c9b0abe0c546ce927b190a1564970925b19ea43ec65c8cab195232bc6588c6721c6428474085632451319e63387031e7a1e7c6e1927f0f1e41ac9cc80350f56014c6388f3f21c233b496f4fa7a77a3e9c7958c9519ea31cc0bf80e51f69499e16e82db1b561ea41a881b524cd49662af92590f2d45a68b48dc5253933a66748ee2a4af355c6ad8d5f19163bf470981b524ae1e5267fcfb71add3cf679e8792a6b730ec9ad4f3d9e7a157c3cb535b8f0e1e0c3bd935a9e7b4bf46ad8d571e7a157c67f8fe50f2a4d846b790a1217e38940db87a90a824e227f2ccff1e7a157c0d6819f217933fe25492fd0db245d46da53d58abe06b40cf90bc9c4b157c71287a11aae356c0da93d5254e4d843ca4f3d9c4a1e8479e8c3b0db233fc6138fe50ef61e1c8964fe59c4a1e8436c8cff184e1e9c61d92fd1e7a3f946ce934d0f5244b438183511ff24b6692f92a69adf3ef486e4e258abe1e5c3c992fd1abe370c6ab86d91c4a35bc6ff92d90f2a3ef43938ed5255a428475292c3073236443c780392666358469e879d22ea3f6c7d690c11ece06dc65390f30f521ddc9b88d94a5871e5c85087950e4e370c9e192c30f52329c3bb86fb0eb1329e3d39107194d4b660d6819f278535be712855f0f2e1e4c97e8d6f25b2428481a4e258abe1e5c7128fbd0f2a))) (q (q (ReplayFast.packedGroup 6 0x3f52719c28101ce34f410682b91e6245d42b087931cee04dc09d855f1e6e41a471980850f2a41f46648cc523264c3c02984f103fe440c00f801b0145499e6e193d8990f1e8487190dd27ae3edc97e8f030f1e1e7c90b9080a00f401c85a4f3d9a0636a2983d175260d494e7e48e72a60f4c1c7ed4d5b8dfa169c841533b8a4a45d48c74dc3833e157c3cb5367a6ce1e9a73fcfb70d9a39fa9e9c55f27a61e5a770cfb71dc1340e6818792a39f204478d8e449a07340c2af87969a07340c85091cf1b86158c3d3933b036a0d44073923f0f3a356c3818d571e920cdc1c58cff19a239cc2ac91569aaf1c9c7d24d5b9ab6340c85091cf1aae494c79e87270a9a3e9267fc7a10ef6470a79ec5630f4e4cec1a891cf1a0642ec79e879f036a039c3d08cff1ab642846ab92531bfe401404c809f227e370c1258da7190e48fc3ce92670ef6470a643c78f029a004c0bf8c871dc94cee8e787a90ac61e9c68190a11e7a1e7c07387a119fe1e3c840877b2387355c6af91c30f41340e2b08d02a0d3067c9014d039a061e848e78f3d0f3e370c67f878f1a7a157c79b8797210a09ec3d08d3d1e7a1e7c1068ff09a07473c7de8dc31a0633fc3c78f690f3a12a48e78fbd1a0633fc3c78dc320d21c9c99d84e709de42248148fa50e061bec37f87a7227e3a3c6b7938f0f5241d40da835126be092c7ed855909c2383c8e04d6f8e4e3e94283854d1add4cee6ab8d5b1abe4cec73c81ad036e4dea73cc4a920d239e48e78d9d0df61e9c99d8df71d1633fc3c78fbd1a06370c9de8f7902723dec9538d20a77b12a48348e79239e1c9c9698d9d0df61e9c99d93bd1fb6370c7de8d0319fe1e3c381913f1d1e37dc69792631e8e1b547458bff1876355c6af855922da3e7c80591a9211242d49239249242e092c29993d71eba42146d390ef219e05240c4801522093a3e74790871e963dda8b6d1cf228645b489a8e4b1f7a340c8fa890320ce39246f292eb22c6276472f8a47208a3e4c5209039206e293482790331b96479c99789b11f46375481889d31cba28f483093bd1fb6370c67f878f0e0644fc7a387a709523cf46af8d5722f2356c270855f0a8615347078aab217e43bc929930113c2062c0c1919b245605f45d58c6f19f24212931c6fb0f4e15649314e798f121dec3cb87a924f606d492c90bea0d312a48e78fbd0abe1e5c8348e79276a1c9c87692cf24f649629dace790ac61e9c8e78fbd1a0633fc3c78dc31e7a1e7c9da8f37048a092c6d3908709ce13bc844877b239e33fc3c78fbd1a06370c79e879f276a3cdc1228f47015600dc2af824b0f2e12a43d481b506a23f6c8ed84e12382383c6e28cd11e9d39e68e78fbd0abe1e5c8348e791fb606d40db87a927121cb487685010a8235ba73cd1cf1f7a157c83484a91cf21adc35a914d0e4e1adc35a8e9521de14cc8cf50698f2e067c9014e79a39e3ef468185630f4e33fc3c78dc31e7a1e7c9da8f37048a092c6d390871e8e02ac01b855f0f2e34f489e84a91aae356c6af91db09c239e40cf90690e5a45ac90b91c527ae34142a190ef249a13246808dd71b1e431a834c7a7239e3ef467f878f1b863cf43cf93b50f5206d41a891c1239a41a48548e0f1d2a4eca854cdc5215147168e78fbd1a06158c3d38cff0f1e370c79e879f276a3cdc122824b1b4e421c7a380ab006e157c3cb84a923b6138473c819f238a34f489e8d571abe1cb4742916b242e3e1486b93d71a0a44e4939937d18fa06d49a74c7d8e5a41a463e85871dcd4df6270855321de42b49268db51a024df48f84ee78a823b9c96e8d6e98fb4e2474b8e7d1e714d3e79e879f036e07049c48e971f0e0cbc937934f1cfa0c3463e4e798ac61e9c8e78fbd1a0633fc3c78dc31e7a1e7c9da8f370abe1e5c69e913d1aae357c73c93dd277a1ea40db872d1d0a45ac90b93891d2e43b49eb8d05269e39f492684cb02ed47163cb81a3238a151473c93bd0f5206dc9c44cffa4fe33fa6bdc2872145340e4088f1b21c5473e8e785630f4d473e3ca91cf1a06157c74080e71af535d63bc8d749de31bec3818d3d20e935ee3ca8d7b239e340c2af8e8121424f547788d7b239e1e5468193d50f422eac2af8e81214233844f08aab1f4a1bfc37d8f930e0629d46af8d5722f245b46e1877b26b61ea48be935f20ea0b744d880a1048a092c73891f512063e6a778c7a125a63cf43cf8d571abe1d4c7458ef11fba1e72681c55f0f2d4cee2af87969aeb1b3c3a951cfa39e1e546bd8d750e061bec99d8d030f5234f483a4d039a0604e43ca8d03035a35ec8e78d752676476437d8c271f26393c37f87030abe2aac53a8f3d164a1e7c8b691351c96357c6ab9179136234f471e935320ea377c9ca86cf0d921d345ff91e70ab230ec09b813b273e0b744d18a4d222a27843ce8af71ce248444dc8ec925c6158470089d31da6291448192fb209a47d49e192f9147a3b3483381811d4233f46e7932f2602416c8189047241a31bc7b59055271a417458e905323e63eec58c90572662417c82892b31fa636b45da8dbd1cb233ac9855395835a1d4c0cf8e16a3b31bec681917524f647643d4877b272a381c3c751d98df61c0c69e9074a6771e546bd91cf1aea1bfc37d8f930e06340c2af8aab22ea29d479e8d5f1aae45e48b68dc30f422eac99d81371e6204ec09c89b113c2) (ReplayFast.packedGroup 6 0x161c1cc8f2f235e49647818f5324d20f64863514d8f2a1c843ba8d031b521c1c8a64e658df63acc380877b0f4e3c3c36785291cca34f470d4e658f4e1c0c87491a905c2399270dd13d1d0a386c86b50a38f4e428c65ed0a10f4e09148028cb7197a3a2478d8f36a147369c14390a29d673f54664935f1f2635646ae8e27226a392c8fa8eb3195e1e8478d890320ce39246f28559220627649778a451c9e293482690371da61bec381913f1c3a2bdc3ce91b11756348c8508dbb1da21e9c3bd8f4b1f6e4bf4640878f0f3e2c94819879514e6450c29a8e5f0e423b346eb93a121de29048c88dcf275e38e4283904f19164954577932f1c1227847508139160a0e648b39301136241548928c6f208e4e345738f6b163a2bf482e91f31632414c998905f226e37b498491131cb22ec48518da7233a37848318baf1f9e376c820903f1f8e377c6ec835124be2ffa851c24b214540ce664855f1faa3e4c4ec92ef148a393c526904d206e3b4c3d08f1b21423a0409d8137027227844d89033161e2c348ce81e703de369c7a38fb5049602a2819c55f1faa33249af8f9313b23f3452087a10ef63c6c48191b1175642843818a4d1c2641a4819904f18764bcc6e793af23a24acc818932f22162bbc88693171f462c1472d8a3d26024184575922b160231bc5738afd205a3c3c367908a9e97157c664935f1faa35646ae8e27226a392c6af91f51d6632bc3d08f1b1206419c7248de50df61c0c70e8af70f3a46c45d584a91a4642846dd8ed10f4e3e4c7278ec10f2a29d4740855902723cbc52689e12666367c89089b1233e1d348818e13227e40cc764879f164a479c5ff910b256630ec4ec910f1b9e3b4c99792fb15de38e45208a3d160a413c83090551d42416c72d930118de38049c68ae7222a2bf46ef902d20ea46747a54caf8abe3f542548d231d6642847d98dbb1abe35746ac86fb0f4e1c0c69e90e9200a0b742b08caf1d020c9419393330f3e3c9c7978d9f0ab242d486e927b1a1648b48559075237634ac3a08feb1ade4e0a695cfd50abe42846458d2b23d2351c27d8e312252163a793c79f1f6e1e3c79b8cbd23763c9c95f82b8a3d33f540db879f1a7a060c760858523d237d48dd90a71e4e4e9415c4caf8abe3f5425486fb0f4e34f48d4870321d20b843ce85611abe35746ac87950a6a34e4390919121de4954719832726663b043cf8fb70a0e1e3c6578e089a473f5475990a11d363f6c3ca81b70e424642759c6fb1d66348c3d38e7d0e060b8c85d4d2399923acc73e8d591aba389c89a8e4b19c23ecc8718d2320ca3e547248de51c8a29d48fa8dbb1da21bec3d38f931c9e1c0c4d885611372240c4ec910f0ab2407c9778a471482293476e93171db640e48278a3d1da63b3475090611b9e4c0482d903118de4014723913f0496369c1298fd526be357c6ae8d6525fa1e7c7d98d591c8a1e54670878f0df61e9c3d08bab23623bec70d928717fe38049ec8c3b26b6408c88a87651bbd3ace2b0855f1faa33847d98d5f1aba359497e879f1ab239143ca878f1b761bec3d38703227e3acc92380e704a608348dd8f371d024e0c8068325236d3ace664935f1f26393c7d98d591aba391453a8e27226a392c67090e31a4641947ca8e491bca357c8fa8903203e26ec4ec92ef0f2a443c5238edb1da6290481c8ecd1b9e40c437d878f1d6646b43d384a90ab229348278ea12602483482a8703251e387457b8d6525fa1e7c8408bff18762c9466e8d1f1da21e845d591b10ef64bcc7ba90d923a24acc788935d271e3a2c2838f5d139627847069125205238049358e6a9c1b3f5470684e107b2172c78186ef21954d769af8cc9149a413c750930115d62c0458e8bff1876240c7c987030ec2377c88a89e11c024ce489289b126ba4a72788d2e918c6142429184d7099e3c448a790c4a35b357c6ae8d6525fa1e7c3d38779235a44f412993c0a35b157c7ea87790d9e3c3c3d3870321d246a484083290a52422c8d68e809d67357c6ae8d6525fa1e7c7d98d591c8a1e54670878f27b3370c37d87a71b761c0c9ec913f1e8e3acc6d351df9faa039c8ef8dd2a56318bc9588eb51bf14a6e94d90dca38303ec0a08e2c9ee33dc43d3535f8ac6309a824d049250d35be33082b8a5531e4c85090ad1fb636d2819d2e3148a4134766903314ea413c8a192a914813a3e7ea93ab1469447e91a8da69c87332476c8a45209a3b346e78e5113ae3f34520904f1d424c049068e4f1d923b4c8188e431c96268c4dc89d325f628f4830905b18de4e34576931126264a148298e27223d40a689e8d3d213d440e7249162a3271e0c94c4cc98abe2aaa7eac55f0f2d4cde8fb8fb322f13f2e7e5920b266d431e7b090c6a56f3fec3d4879702724a643c192b70f413fee3bb9298998b37fc40880aa9b1b1e543d492a50e424642949c56326cd46466ae9190a52340cc6e74c979c7a4b8c522904d207229345208fa11f9a268c64b4caf81ce3cdc043808123763fc4657877b0f5132be0738087010246ec15c8563231e41cc7b68f7d195e46bc1928f52a78706b49e14e339e6245d47198f010f3d38ce71985630f4d38ce14080e71a7a083415c906d0f263cc48ba8e770272157c2b18e330f1e33cc7db927f1f860f7c9488d9f1eae4a4c6c684e1198a3fec7f98d99239a41a43d487950cc2)) (q (ReplayFast.packedGroup 6 0x33247648ed29bb34d7c6ec8fc6a22f445c7255135a26a392a948ccc925214cd66649334a64f3324993530399924c0a677c7871b3945560d18fd4a3ab487c8ea8f389e5b1e4c97e8f2c9ffb37fc40880a6a35344f469e90da998741f47c08cc3077144063d0877b22d53f469178e6d1fa149663d08cff24b13b3e3c986ff0abe3f54767910109521bec3d387031a7a43a4170879d05c646a48028f0f1ffa36146de81b722aa42fc7ed8cef027604dc8788d03227e326479390b527923fcc7718d410f2a13847ab83811e8e4a7a767c55f1faa1c843a087951d023b3c79751018dfe157c7ea84a90df61e9c3818d3d21d20b843ce82e305ba46a48028f0f1b0a36f48aa8ffd036e42fc7ed813b026e0c7c19290f10ac2340c89f8c991e4e42d47f98ee3245a350427091011eae4a7c8c0933f1e8d3ff62af8fd50df61e9c7878d871b0a12a43818d3d21d20b843ce82e3200a39f48d48e3b1d023a6c09d8137064a3c04681907519323ff479790b51fe63b8c86e874709d213846948d1507b2354a7fec7031ff93b3e3818d3d0df643a48028f270f2548e67db92389ffb34f42b190e9200a3c9e2af92fd0f3e3edc3c78d3d041a158479b816f010242fc1928f26a5b733243d392db20ea092c0508ffd1d9d4dce7ea93730f3a410c3ca8dc309524f548ba92931de21ea49e187a119c21e3c38087491e0243643cf93d91d093bc67ea86fb0f4e4f540d693730f3a0dcc1a887491de245f486c831f1f19410e77787a91de21c0477792932086153472250439faa4dcc3ce87a10e92436438087a90df61e9c3818d5d0cb20d449249043036a43e41c7831f23d53bbe94993730f3a1c043a48eef0f42470c86c92598caa3c12777cfd501ce157c78784e709523bbc85f874d24b13bbe7ea8f0f0a6636147775293a1424a4c74a8794a5273f542af90689d2b428474a8d851e1e157c7ea87a926e61e7435a86fb0f4e12a43819293036a41d485f8fdb252a0dc48e6913f04963f142704e958a863a543a18db69d2b3f542af8e95214212a437d8703036e42fc7ed8eb1190243bc7e4881f20f53c2e7858dcca6e71bec3818e1c9e1f37943d08d3d1e1e4dcc8508de51d661e847ff939f0f393ffe7ea84a90e061bec94487a10e021e9c874900523520b742b08fff0f1e33cc93e8cad0f3e3fc463485430ab2138413d826f196e452c1d391b91b4e42148e38c7b02fa06dc0d6907f1afe4a0c86f4f0f9faa1c0c37d8de526e6428478787a10f4e34f490d85231a2e1c047598e9b1fb64e7c80291a90f2a06dc73e87211f2243b47f08fbd1ac63d8c7848e971ad237a48a58faa9ec73f549af8cc917fe3b446ef874918764454700875b1a521e5439087a10df61e9c69e8703200a39f49cf879d036e29cc8d4928913622eb438091791f2636a46b18f6324ea240c0b991710a86334a876d0ed0a0238427b1c79d1ec6426c8644d639ac61ba46d6509b8abe1e747b18d291e1237a41ec909b229240bc89892f49c23384486e4f918f2a1c8485087a11a7a1c047c890e50e8e452c6968e8918d21e7c7c492fd1ae235447608d671bd24934749521ba4363f6a787cfd526e642846f287a10e023acc78787791b623f6c3ca81b70e424cec7c88f871ada3cf29b9cde50f4234f46f28fd50e061bec80287a101ce33843c78fff1fb605bc2b08f369fff3f542af86fb0e061e8407390051ffe158479b816f010242fc1939333214a4dcc7464de58e023acc37d87030ef63a146f28ee91c3a1e746818f209bcb379475986fb0e02399486b870325121e9c70e900523521e7473e8fd51e364f5c68290a109523a143bd8d031a9236a479093330f3e36848cf8d97228e138404491809b4312a46d092a91c0e365c37786ed0f1e3bcc2704de59d661bec3808e6521ae1c0c742877b1bca428478d8e1d200a1e7473e8d031b523c8483a8f8b0e821d0c70392f30f1e451c0448f369bcb1c0c37d87011d0a1dec7748e1d0f3a340c79050d78e023a143bd86fb0e06435c7748e1d0f3a340c7904ee9a0463f5286bcfd522ea1c0437d8703214240149538e9b1cfa0ea40db8d8c9ccb3f5473286fb1d661c04742877b0f4e44f469e916b21ae428489c8ee90f3e37948ba8e9b1fb649bc3ca81b70e424d1c197915f2411379637d8eb30e0234f489e877b0e0645ac70e879d242e1e9c7428ee90f3e435c9eb8d051cca12a46f28f0b1d5a368435a8dee9b4336b46d090f49bdf157c7ea90a10952365c3778def268e381c6da87950f1e42b47408ef3027213826f7cfd5227212a46f7832f09c23a447974eada42e12a437d87a70d92467c75690891b2e1bbc270854d07b21eb47819397190d37967ea86fb1d661c04381913d0ef638743ce8e850f4e37943648741233e42242ac8d031b521c1c8a385bd1f1602248658e0f1d85379637d87a71d661c04742877b1dd21e7c3818e1d0f3a09142548de522e61ad484492f30e3a39dc8c48f8a9bcb157c7ea86fb0f4e44f4759877b0e0234f48b58f1b048a092c7fe91351c96240c8fa90671c9237943818e1d0f3a485c7428ee9164a1e7c57b90d722724f5c68290a11c123a04703878f229a04e4979938f1a9a26c46c18fc91b5226e42ac91a50e0e451c2de90330fd202248658149252d45367ea855f20d138267ea879f0f3a428425487951c124d1c8a68c8b24aa) (ReplayFast.packedGroup 6 0x1ea479393c3278e4b2a847c79322aa49ec2a88d9ca4731e3c25592389bd71e4c8aa8deb24f636743818e1c9bd73a3c74a87950f26455470e870302ca05846ce8cad1bd63c948478c890f1d3a3e8aa8e8f0aa23672747c79324f63a3c2ac84a9205a1ea49e18f271fc636d46fa815b02ce48d40bc809b20e948d681687a927863c9c91a92b9247a1e3c03b816302b638848df817b191e331a847c56100ee45543c9927b1d2a1e546898e1d211e1c0c0b090a1195a37ac8594e8f9d1e059c70e4e8fa7562eac8aa8e8f0f0e30ec8168fb1222a1ea474a8a7313c21e4c3ca91431db2411479489b123fe44d471e89d71f9a291c76d856112061e7457b8c77214245f48e38d5d1b824a148bc91f51c72419c72489b913a64bec5219039266a2bbc5829055256a3e8497c932f2606411c7b28f6b18de28fc793905b257244648128f9319c232b49178fc91f7d4ad68be902d0f52447c79392b9198e05040bc809902ce40128e3ce95205a1ea463b90a10f2a39146818eb498ef1e4c9e18fda9d1f1e4c93d902d0f5215843d091c31ea23a3c3ce8c770f1e471c7e19175261a084c95a832c9d1f3a5453989e10f261e548a18ed9208a3ca44d891ff226a38f44eb8fcd148e3b6c3d08e8f192e4cd48188a410ac23d448e1915524f630ec8168fb1222a1ea4481918b0e064cfc0b28d5723ea3f2c05490671c924d2c9a8932720b631bc9bf912d1d8e31dc98681e1247e1e3c9838fc29d8f2bb490690550f423b1c5d68af71e2e3d946d48adf1b7632ec7be8da7232a3d029bfc7a1205a4dfc3d4518b8f4240b483987a8a05b1e4c8aa85511dc946ee10691bb2059409e82d905914ea47fc813511fa47a3c9c88f502da05a1e82772cd9d105632b29b2d07f27864e3c3d44f479b564a3c7a387031b3a1d447e4882b20fe3efa75ed15b06063af29bfcf511eda0ca48c74f29a7561e4c7948f1f0e0636743d0877b0f524dfc69a939ca6ff3ca478f87031c9646040b281611b3a49ec6778d350ef61ea49bf878f006e4d94772879f25fa462a772cee5191e3a8a9bfcd9d24f63edc8c54f299e524dfc3d093670f5215446324f299a6a3ca474f87a09e5334d47948e4b25124dfc85c90bd24c202846bf8e0327861ea2701cefb0ef644e470191a51f921d4a6bfcd7f1c3a1e7469a90b92512027404f8e4b24c242f49bf8f291dfe3d5c77d87a89eaf392c85d8f57074a4e1c198900f19aa32340944d7f9a6a35fc87e93d31bf61e746668e4b24c135fe2a88ceea47741941e08e40a3333edc8cc50b3a1663582824d327245631bc82450b38ae242ca792cf2521b94a663c09298a41738f4905923a9c47470c7114c7b8f3e382c3c751c78a523f0a962c7a123864b1266dd0e919ca336a8dccf27278605e2688d30d1a214c6e8298c6f2635452e5399052996f3edc25a90b498d31e54271858721bd4246848879ea05b3d447f84e1fa7863c9c70f4fd5860a1e7c8218792a74f3e7c35c93a70f393f2e8e18f51014533266648fcaa56f157c95b4fa59f4a3f52719ce331fa94a2e2af928a9d033f542af8e809aaf355c7ea4cbf997e3f528c7c55f231d4d7e9af902c995b3e947ea4f079e0e3f52797cf2f1fa93a6e74d8fd49dd73bac7ea53d5a7aa3f52834cfd50abe41a29d5d3ab1fa934de6648d369e53157c7944e139c263f5285ec55f21794d969b28fd4a51b4a347ea4f8f9f1e3f52811d0231fa9385e70b8fd4a78b3f542af93c49c5338a47ea51b5a36a3f52804d0091fa94e762af939ca7474e8c7ea4faf99923eba901c55f240544b69af912c98df3324637533999924ce268ccd191fa949f62af92029d3b3a747ea4c6598ca3f52645cc8b1fa949ee93d8fd4a52b4a547ea4e199c323f52957d2af1fa94ad62af92b49bf737ec7ea539f836e3f527ffc1391fa942de2af90b6a0df41bc7ea51a58abe469283fd07f1fa944569af91149d97332476550539992414a7fac55f1fe93fc67f88fd49f5b3eb47ea4f139e263f5277ecefd1fa93bd62af8ef49d3f157c74f4eb3835e3f52877c13b1fa936de09b8fd49f8b03947ea51cd81b63f5274ac19b1fa9470e0738fd4a1f306b47ea4f8d838a3f528bec1c31fa94f663f48fd4a78706d47ea50bf8abe42fa928c55f21794ca62af878aa173157c85c530f8abe42da69ac1391fa9410e2b1855f1faa41a40738fd50abe410c83490a11a064bf49118d3527964c343ce4d359faa410c9ea81ad0f520dcc793831f1ce5410e7ea855f20d2428425481ad25fa410c3d08d35224e338491191f70f1e4c3c3d483731e4e3db47379329227a344c97892510f394c3e2af8fd51a063ad46e0906921424f540d68dc325263f1c7788f3327961e7401c8ffd210a05b41bc91a30ae64c3a9e5c7a11e424f2a778d13d1a264f2c3ce5293a74e43a43ce913d2795410e0738fd4a1273f5409c8e4b2125354e7b090829a2b3f5409c93d49a53157c74f533f86821e9a8c0c33f0f4d3d1e1a987a69eaf0d343d34ff3848a1e9a793c3510f4d326616d87a69c970b8c3d34fc786721e9a769c3370f4d376612587a69a27095c3d3515b85ba1e9a84bd0970f4d39fe73f915aa38345548e0528fa51e1e9a73fce7f0f2538b68aa8e2c9bd73edc6f55019a032344a820d35f20823762972d35f25c9344e9af8d12a06f332481b8ed29db7332476d8ed29d93)))) (q (q (ReplayFast.packedGroup 6 0x240a80acfc30f521e4c4f090931dca1bfc7878d811b0a4b5c8fa9117134615846f3916313a64bec51e90610ab2293274ec7930f52424c99687a11dca1dec74e4de7a0121e543c987a921264cb43d08ee50dfe3c3c380877b1ff6379c83390151d5e40ac7138037193a376432a8f451d3b428486c90fd0f394cb680487951a6a470c74050098f52424c3908f1320124f643c98cad0e024cb43d0877b1ffe43f4953879d24b24362996d0930e421e4c65687031ff634f494450098f52424c3908ffb2012392c99687a11a7a4d4c3a890931a7a4d4c74e8d9ca65b1ea4849877b265a3672804c7a91cfa3cce8498ffb1c963ccc85d8d3d0e061e84648c77b1b394cb684987a91ff6392c69a870321fa1c049a9932d0f3a44f43d08c910ef61d4c9cf8e8b254e4da477d50938f26424c37f93729dff12dc2528f0ea127158c7898e4b21260e5c85d50939c6a34d42b190931a261e7478987931b861e542548eff217e05bc804879f25fa3bdc662921f21ba136c2b59318a01334d47898eff217e370c3ca85630f263c9c3d492551cfa392c8498d130f3a44f480487a120fe36343bd8ce923ee356c7cb8e869dff158c79387a92126344c3ce8d3520121e847258eff227a428477d50939e26158c1cb9288a013158c804879f21260a047a887930952470c26d8d351c9641b49c89271201a4abc7d48d330f52198473e86e70efe439a804c5610ac63d4480491c30f2612a463c80a51a6a392c85f816f1f513c4e78987951a6a43e49284f139c6a1e4c2548d351e2647ac85c90a123861e849e8928d060a158c7258f8f1e6605bc92e879d1c1600f48da878f1ffa14a47db8f4d2545497669a91eb2172470c9e893cd0f42340c790925ca79b38d47d993cca4bb3c4c69a91eb2172470c9e887a1251a0c149e187a90ac6392c9b490a11df53e3e69a90b923d6470c9e8913d0f424f0c3d48f13251a0c148508e4b1a261e749b48efaa7a334d485c90a11e261c0c37d90fd1c964a243ce90bb227a4f443d48ccd1f1d4f463d093d11df535ee7e38dd91af534a604e85631ed943f638186fb21f93c4e69a8f131a521e82789cd351a523c4c3cf879324ba1b649b2924aa4bb1e4c3cf912724ba4bf49118d150f2a3b5c85e92b127861ea477893cb1ffa1e740b79214a56338d497e8ed7224e12a48fb9223256245bc9e187a89c9f393c7e1ce3514693dfe3c98fb71efe3f0a8d7c7931bea46bc36a8eb0a46309d49185103a22e419c88189d319924bec7b58a3d2232417482d931a9c6b158c71a87031e3e4f143d48ee50f254f169e285591c6a1c0c78f87931e0e3f24772918122aa4f0c9ce8f27212e3efc739809919ae455a9e2ce350e063c7c3c98f0722aa4f128dcd085237149c674592711b69398e5d587a11cc62ec478a901d25ca41047d88fcf2362418c5d74df1a3fe44d481c8c97148a278c8a18df09c6b38d43c784b124fe332c1ef93ab0f4215448aa8f290f2648e46708fb70b5642846458efd1a0a37ec85790dd22ea341c85a8e071b3e35048448dad251a4f0c90184e119f636643a2928326b2457271ac5511c6a1e4c88f8fc91f49447e2a88d9d27561e843bd92950aa236749d587a10ef61ea48aa939c9c6b38d488f87a921624eac2a88ccb22aa3ca47fa917526661e4c3cf8e771d7a4dbc7148cbd21464eac3d091551dfa322c85080771c264f140a191051c59412e38e86c90eb138a67148dbb227e412a714c7930f421dec86c86551fee33fc75a865f1eea45d47908f0d1d0a420c6ad85cf0ba213847ae913f21ea38a49a2904b245a3e3463f4ff5a23e1ea43c993ab0f4245546fd8ccb0ef6436432a8ff722aa49449cf85510a8a41fc7fa92250eb138d62548792a23f447c3cf933322ea45549ce511f9ee242c48aa830526de156488f50b1a1623dc41b88559223d42c685887a90aa21e4c7e48ce8a1631ea485887930ac245542548fc900ee4eac3d0855119963ca470e8e771c6a05a40a292b91b920dd41bb8cf70f2a340c63490a1191634146fd8cb32322437c75b8f2109ce4f3c64090891b263cbc32a9359242e3fac6c59220a573455403b816921621e4c2548e7727564ae46e68ce5238236aa672cc9919ca42ec949913d19ce1e7c73083329b9b456c75e92930f3d4ae68aa807727561e8477e91c1251e05ac95c8daa9c6b03ec0818e35251e36aa71ad0b10f2615848aa84a91cee3f2403b93ab0f42332c1ba837719ee42846458efd19664416883879502ba158403b8f370156376400c8da70a8a441471a8eb69b27340c8c88f211b5236fc8418da70b4e421c71d84e11b26365c6e64cf786ee340c3ca8cf71ab235747d98e4499ef33dc3d087a927963c843cf8e61071a3e02858c7931f9201dc9d587a1199645548ba852924a237ec9cf90b11c5a03ec081917b0f52336c1bb919119e1336e3d08cdb1b5644f464c8eff1df545ee1b7917a99e31e8468193cb1e421e7c1828e6119e142c68aa917524a24e7c3c993ab0f4237ec7e48145031a437c280854f2161447e9e1911e999738743ce4cc3998641f466583b8a2ab15448aa8e8f1bd61e749e387a123661e3c03b8e950f261e54656908f0c6a3f2481687a90ab2058c0ad91f7248a420c7928f2727861e7c7b08df5257205ec7df8c8f21c14f1e2b08f51238645543c98551195a3f247478dbf205a) (q (ReplayFast.packedGroup 6 0x4f3465f91bb0f3a3c849058793095233348569120a41746ec3c985610ab229344f091431db23aa482691ff226a47d448190671c92482c8b189d91cbe392c8279291197e2eac727903113a64bec97f9061264e4e3470f93371a063ad43ce928515ee4c449ad8f3313622b9c57e93cd1e422bb48c7920d1e2e3d2473493330f3d39a67628bff149a27843c991431db23aa482691ff226a47d48338e492416458c4ec8e5f1c96413c94889d325f64bfc8309327241a2c7458c8e691e6626c46818eb5250a46ec7908dc1266e47dc79384a9278632fc5d58dfd0f1e35ec6f99349203a37b482f914b233a2c4c733905117663c545d88e5926122c949c590432632456497e8fad1df94d268fb8793197e46ec97293491f624f5c6828efd215a4aa490b8397216a1b548f093809be737f43c78d7b1d8a2ffc52689e10f26450c76c8ea9209a47fc89a91f520ce3924905916313b2397c725904f2522274c97d92ff20c24c9c9068b1d163239a479989b1197e2eac8dd8df3194a452c82f8ded203a4b943bd8fb09be737f43c78d7b0f2612a473b90ef1b6e3b145ff8a4d13c2450c76c8ea9209a47fc89a91f520ce3924905916313b2397c725904f2522274c97d92ff20c24c9c9068b1d163239a479989b11a0646ec7908f27278632fc5d58da7233a2c4c7339051176637cc82f926726664c527d6cfad1afa34da98ac3710f1e324c98a82a10ef639ba933c27506e229343c984a92286278465f91bb23fe39d47659053275e4ec453991591b86499c77e9101235e3dba6f9cdf31bc2398c9998b24a6b74d6c6ce514b9b4e46e473681491cea452a649c3130f3e35ec1038cc31b4d3d267628bff0f2615842ac8a4d13c2450c76c8ea9209a47fc89a91f51206419c724920b22c6276472f8e4b209e4a444e992fb25fe4184993920d163a2c64734918f1c3e4cdc8fb8f2709524f0c9e68cbf175646ec6fe90bf254e42f48e68fc526923d2480e8dc31cee37b4539905f20a639d482e8f6b208e4cbc4cd8999275e04648ac93150f3e0c4c103832ea31f340c70f8eb5266e47dc79387930ac2156452689e122863b64754904d23fe44d48fa890320ce3924905916313b2397c725904f2522274c97d92ff20c24c9c9068e4f20624f0c9e68cbf175646ec6fe91751fb614a495390bd239a3f145ff92b71d8a48fc4d8879d15ee3c849428aeb16022c747a48dc314e6459c6378f1715ce2bf458c8e69269240746f6905f20a641747b59047265e133c4cd5349a5ca44047d84f499db23aa4526904d1c9e40c46ce935b24a64c4418a831318de4c5473a90589c3f3c9c3c984a9278646ec90f8e351c3e3d247d293490ade45d495390e29c3f4f0c7938793095238d40418085243e387c6fe918f217e3f6c6499349198e1e7c182879f04ea4c3c85f878f21de3f5c7c08397064e42ea663c79325fa4a6a9a4c7931b3a3e9493d9348a31f463c90f8e1f27863c9c3c984a91c6a37f485080990122025c8938f350f3e4aec66392071f49331e8dd8793224e340c9e6879d1e421e7c18293c31bfa1e3c6638eb91cc2330a8c7cf27247d32fe69e8cbf0e061bec83a4cbf9a7a4f0c65f918f0f26158c83a8f271eda0e5c18f9252a3774f0c3d08d3d1bfa1e3c3c984a90ac2470c79b8fdb010e02042b18f0123761e7a929cee524a632b26fed27f2786158c6fe90a1217e45d43c98cb71f6e36243d08d3d20ea1c0c90f856b21b9362695b93c30ac637f485087931f6e42fc8ba8cb71c0e3c9c258927f27ae341486e856b243e1c0c6c493c923ca41d48e8879d227a0f7c9c085f91ad537f6670879299df33bc6fe87031a7a400a7e1cfc31be1409e7e19026a0933f0c8244c979f86325a96dcfc325b538d671a91d49c9f393c81b4e439f86390a76dce4f1db53b267278ec8a40b3f0c9024d379f8634da90fce35243d4d467e193509ceb3f0c73a51859c6a46127d7cfc31f5d4d2671a9348a6733f0c99c51679f86459a915cfc324554a8e71a92a2a0bb3f0c82e4ecb9f863b2a97fcfc31479392e7e18a409d533f0c52252b7a56e3aa472592ff1e253aa695b8e4b1e2634d48498d9d0f264f0c85f90a123863f148e687a10ef63e946708fc90f1e00dc2ac8ea91e4e4bdc6948e7301320c4c1858eed22ae05d47ac909d19be31aa95bd093256d3cce8498f332532392c7fd87a121263ccc94c8f131a7a4bda7fdd0931e663c4c67792ff2126464c7254f339e26424c61d912d1e663fec7934f13a12630ec78987a91bbe3fec88a90090f2a4f643c9932d0f421dec77287030dfe3ffc80a8d351c964a2487e92a7227a44243ce938b1f060cac3cf8bff0606484a7ffc7a9265a1e8480487950c9e3ffc74e8e80a02b424c3c987a91dca405487e8af6a02b393c7e1900914ea405482d8c6f21261e4c3d4932d0f423b9438091f513c21bfc7878d8525ae3b645228edb1b021dec5d58e271b524d0c4818de7222e39248b192e713b2443c4e98a4125f640e451e9335207640c4981920d271a415458e8e3721fa1e72713ce4f1f86424c80487950f261ea499687a11dca1c048fa8a7513c21bfc7878d8525ae3b645228edb1b0246c45d58d5d1c4e44d44d192e713ae3f345209039266a40c4757906722c6274c97d8a3d20764c0c9068559149a440c91d8ce11ffe42847404eaf8ac2240a80ad0150ac2) (ReplayFast.packedGroup 6 0x39f49e693a325494b169d0879d258a3fc638186fb1c394b163c984a927421e7496287a10426470c69e8ff11cf6477c2b1921f253638749868391202533a69d0879d23761ea438087930ac63fc46748d55258a0e5470e4e239c461e826aad3a10f3a158c68991bb23ee487c29987a91c3a4c3491f8e7d102a1e4c6aa90a11a221e7c97e8cc721ba45d477c856b0ace0e4c6b08fed0dae3c2a688c79327421e749868d1323ee0c146888e0b263a4a6a6aad3a11aaa47dc8938ee118f54e869d090a1238633fc3d091bb0f521dec380925921b148c63cf9231210933fe9d090a1238646ec3d487a11e264f343908cff0ef63c8486a8f0d1eea45ac3ac86550cbe47dc8418f5b1fee173c2e887931eba142427053a18ac2158c9d04ff3810e3fcc79b53a1a7421e4c25491ff1a7a3bbc836879f19e63c0479b8fdb1df205bc1cb90049ddf46ec69e87931dde4f343d48721217e340c3bd8e3f1e421d64825879f0daa083414082b90cc2408c6ca8c8b24aa0e5c9078e32a3ff46ec3d487930e423c4c9d08eef19d22ffc2ac8a4d136247fc89a8e3d120647d48338e4922c6276472f8e4b1f8642fc5399335228627849a89205264e483482d8c6f271a2c745768ddf0f422eac8d8877b1c7e1d64825879f164a1b548f391f3265e3ebc8238f6b20ba414c7dd8b1925c647dc8d9921f0f1e14cc8cf8ed12566380482f92e5203a37b480d8af7233a3da2971d1ff120647d4833913523763c4c4d88e3d1c92458c4ec8e5f1c961e4c8a189e126a2481499390bf14e6416c637938d27423bbc2ac8a4d0f521c843d0877b0eb21b5482591e7265e411c7b5905d20a63eec58c8fc3266a483458e8e3f164a47cc68193cd1e4246c45d58ce917fe4b8c7548e4f206241542548ddf1b523a148b592851b2a417c9cf8c8b1fb60e5c70e8af726724b9480e8ded17ea2fcc7688f190a663ac4856921ea74346ec78989b123fe44d471e890323ea419c724916313b2397c7258fc3217e29cc99a8793228627849a89205264e483482d8c6f271a2c749718ea91c9e40c482a8ddf0f5230ec7f887210e021bfc78791150e063b3c6ba8d810a66139c70e87a117564cbc9d093ad15ee46c45269338a17f1e4c85f86ff0f2642fc38186fb0e0246ec78987a90e423a6c4d891ff226a38f448191f520ce39248b189d91cbe392c7e189e125c63aa4727914326a24a448189205264e12a487c8d031b7e377c2ac8a4d1b0e479c997922b18de3c3c6c28dbd0a66139c8788de31efe49ec9e4879f164a3a2c367874d0f1e37d463192e917fe30ec76790b7222a3a04947913f0f422eac0c481831b6e43bc8d8916522b6076487490bb227a39f490b8ecb24923dcc74292a527ae44e47c58f5d1ea643ac6a790cf198246341de93769d9746ec3d491b1164a1e7c8ff9067226a3c4c4d88e3d1c92458c4ec8e5f1c9627843c9914326a24814993932f245631bc9c68fc325c63aa47279291206248346dd923b1b4e3b2c824919d1f764d7a85fd0691fe346ec3d487211959361e8dd87930f52361c3958f0f20d232b26dfcdbf0f423fc42b08cf300f2470c69e90bf0ac602a48c987a12386327c13e8fc7220e491c85250bfa38646ec76787a8a48f491c19390bea32746ec3d48ee50f253fc66df87a11a7a1e7c13d820d1fe136fe6df91bb0f52464c69c8e850ef6340c79090231b7e464c69c91bb0f263bbc6818da90f521dec3908e3f0f3e4d1436a904b1d0a42848348d95273e322c7ed83971942158c8e887071af6469c3c74ca19942327c7bf878f0ac6428a6cacd951c753bbe8dd87a90dfe3bba69cd3cd0dfe4dcc3c95193a3761ea43bd8dbf232636746ec8703200a483c73e8d031a721e3c8d38d5d23321e4a8d3d1bb1e260f7c25887a90e421dec8d38e851e424e7c8118f8b254e45d42708d971efd34e66df91bb0f521dec6ce870323263c4c6ec90051a0639f490786ff0e4201e469c91a71d0a3c846d4939f0b12161c81192a721423c6c94f91751e6e1e4c04484a91e1e3b3c8a38eb109c212fc90b8f029a7346ec78987a91aba3ecc29a8d391abe473c850929f1e6e02240b790cd254e45d43c984a9232e3c3a8ddd1bb1c3e1bec3c984a90e063c9c85d915b1f3e41d46ec93c31c3a1e7495b8f711bfa1e3c37f9373231e3f6c85f928b064a0c9c18f8cc3210a369c84384e123b6446a8c7d18f256e26c48ff9135237632fc70f86fb13c2325c71e92e31d52393c3c9914313ae3f3472587031e4e42ec8ad86ff23fa268c4dc89d325f64bfc81d929120624dcc61d90751bb21c048fd913d23ea4f0c6818e1d15ee1e747b88bab1bfa42840508f051abe240c942910120ce2bbc7d89205160a445499390551eca31bc7e890269abf35746af8f04a31f387c8c7879326e61bfc70f518fa376463c70f86fb0e061e4c254852925a61b3c87a857121c64f0c79392d8a31f153470f4dc1a56e26c464b93351c7a4b8c7548edb20622bbc58290551c9248149a8932720b631bc7b24e1f8ac61e4c2b08559149a27848a191ff226a47d448190671c92458c4e992fb25fe418425493c31a0637f43c78f271c3e3ad46e0918f241631bc8b39059256e26c49158e75265e39048328e6d133626649d78e15002204648ac8ef51b3a3e9493d857521e93bd677a8e77239a3f1464987aaa4173c9c91f8d031c3e))) (q (q (ReplayFast.packedGroup 5 0x31bc576938d163a47cc7f891152032377c80e8ec51e4e41d485d8dd922b640ac6d5906723924cbc80d904720a63dac82e4ff1a58a33a44f086ff0f2637946c292d71db23aa49eb92b725a6428437d8f1b1d363fc43ce8559149a413499a8d81136239444eb8fcd1c96413c981920d23ea240c93e910b25f64bfc830905b18de4e3458e8aed1db640c482a9117134626e4381928f227e340c7678bab26e630ec57b8bff21e22c943cf8dbd236245948ad93531bb240ac833932f208e4ce47b5928520ba36a48298dbb1f764c4c6d3919d26bd4f5e96292d327ae34148508e810f263a6c77f877b0d9e1bfc6f28d311e3a4ba437d87031fe234d49d3879d09c20f6483b908aa5a71e4c67492d30e8630ec39d86ff0e821bec3818ce11fe21e7457b8cef23623b3c38e8de5175643648f38d851d0a1d743b092d713c2156491d8bf51bbe3c4c52691151362390c7008bff274e14a48454cef8f5233bc7f8879d234a1bec85e91b922724da4197915b06163262677c6fb25a61d0c7938ceea34b153496292d31f921d0c39d87410ac246943c991270f3e4f6437d86ff0e06156417f83031e8e36f40a38f0f0f5241ec793907526c63a02969d2d30f523b3c6818f309d9f470c7674f318f261bfc9b992d30f521dec3a98f0f1e623fc43ce90d91eea1954742865f1aca3ad429c8f5ca5a74b1437d92d31fe22bdc3ce92b713621c0c7b8879313c2338437f937318763c043cf90bd227234645d5938f225a46e47408e5327624c7c91792db23f6376483a52db99d21bec38192db149a390a64cd2c50df63a0475987030ab20cbc83a8f270132455a729ce531932456c936538f9fe21e7485e88230bf234643c984a90dfe4dcc3bd8f0f271e45ac86c8fb3244614e432f8f5da1c6141c7ae9264a17b1bec38190bd237241d4839913d1df546e696286fb0e063dc4759855920ea41ec6ec837d26474c8c8dc50bd8ab24b1437d8e8123863acc85e870320ea3c9c89e8dd9235202640bc8efb25e13c0696286fb0f261c0c25486ff26e63acc7f8879d0bf63c0436c91750ab23a6c7ec90bd20ea3c9c6ec91a9013205e4978d2f1030239ba969c79325a61bfc9b94ce9a37629d2962c795237746ec3d4872123764b143d48ce91aea1e4a674cce927421e749628e231e5a1e7a674d3a10f3a3fc496291bb1e5a1e7c3c9852927421e742b187a91a2633a49e68e850efe4c3491f8e0b1cfa1e3c7c58fb71cfd4b1667492c50ac64e843ce8ff10f2612a4689930d1c3a45d49d18e0b0f1e49fc7db900725454e8e3c984a91e021e7a70ed1bb0f524e843ce8ff1192238741cb91bb27421e747f887a9247e) (ReplayFast.packedGroup 4 0x4f548e187a119221ea42ac90f90ac63c9c929830b1bfe42846708d9d24f63ce47aa8099012e4aec79a8f469e734b147598f271e714f562ac92c50f264b4c68993d51b8643e470b87a11b6e3f5483490a119c21e3c8ba8fc51a0612a482190931f66158c90f91a121c63b8c6bd92951a4a3e7c193877b1e4248c48259185213e05f46ad90831c1e48727d9d2c51a26370c87c8e170f4241a48508d031f6647dc79091010ac64a5696287a906e64f5483490f9212e3c9c94a809919a239cc76991569dc71e4c8dd8d13258a4b4c6e190f91c2e1e847ea9069214233843c78d030952410c2b1921f23423b8c8718d7b196a37d469291a31e420dcc1c687a91cc244046a98f529a271e4c962879d0ac6344c9868f6d0f3e382c3c78e351b86384c6704e35a5a61e4c2b1879d247e3c9c77287a89edb4b4c3c992c50f3a158c9868d1320861b648de8f6d0f5137fe3c992d3095237fc0488e34a5a71c0496987a10df61c0c69e8ecf20ea1ea2767d2d31d9e1e82969d2c525a642847408f1b23721ea278dd2c519d21bfc4f092d321421e4c37d8f1b1d36240c38191b11bca36146de8d8121e24b5c3cf8b251db23aa49eb8bff256e4dcc76789b118762eac728855913ae29347e691f5251e49f48268e4b22164cd482792fb26064bfc906906120b6)) (q (ReplayFast.packedGroup 3 0x36749948e9b0bf64a9c7e291c3239a3864848924f24463ad479090db1d32195c8a890c3239636bc1898315272533a69698793258a158467485590ac64f546ce927b1d36381c3c78ff31dd63a0487c8cad1dca3f243d490971e4e37649298e6f06420c6c83e932299d34b4c68989e1258a1e4c6748561120615648fa9117149a3b2487c8d030ac64f5461d90a11f8a470c8e6906f0f422eac95b8c9113621ea47d88ce11c7a325c7939115266a48fc929903115ee0c3c1898315240239248b189d9221e392c8279303241a41546ff921f266e3ad49428dc115d639548b48b011c2a35f458e932f267137fe3c992d3258a) (ReplayFast.packedGroup 1 0x56325a61e4c68991bb258a33a43cf92fd20861b647ce8d611a1a4ccc293852322ea3cb48de8d77195a368c7a1911d0f1a1ce43d48eb31f92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000010000000122002000000000100020000000000000180100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000010000000122002000000000100020000000000000180100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000010000000122002000000000100020000000000000180100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 55, 56, 113, 128, 169, 181, 185, 188, 220, 253] 0x2000000010000000122002000000000100020000000000000180100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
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
