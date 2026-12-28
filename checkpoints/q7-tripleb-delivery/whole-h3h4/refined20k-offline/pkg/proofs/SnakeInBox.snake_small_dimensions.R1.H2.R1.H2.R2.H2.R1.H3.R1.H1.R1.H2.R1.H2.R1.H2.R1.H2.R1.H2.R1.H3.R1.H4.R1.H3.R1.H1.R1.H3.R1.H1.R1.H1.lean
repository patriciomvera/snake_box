import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeddd4254)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb255d2b8)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xba1540e815)) (.fork (leaf 0xfe1dc2b837) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1328b4)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd1d9c336)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13ae6e4da)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c868))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc357f23c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12f65727a)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2444688b) (leaf 0x2b9))) (.fork (.fork (leaf 0x104151) (leaf 0x13583a)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x145e84506)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfa1b42682d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf55e3258)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xba56d236)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13b846)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x7a0ec1a833)) (.fork (leaf 0x18622c41803) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10d613424)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd95ab248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xd619431823) (leaf 0x140e7a284)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea1d439835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1025fd260)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xca58d240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13f84e)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da394668c5)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x117e2826c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x14be9051e)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23dc738d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf15db256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb6565234)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13a844)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xea1941a825)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x10ae0e264)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd5da4246)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13de74282)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x5d03a)) (.fork (leaf 0xf21d439865) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x103145) (leaf 0xff5f725e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc6d8623e)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13365f27c)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c4f88f)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x114e22442)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x148e8a288)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xde19c2782f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbf57723a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13c8c8)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xea1942a845)) (.fork (leaf 0x19226444809) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x110619268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdc5b1360)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x142e7e4fa)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12222408809)) (.fork (leaf 0x1ea1d432835) (leaf 0x150870))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xce595242)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13866927e)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11be3026e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe9dcc252)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1468dc)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xe21b43584d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12b826)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb4561234)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121e3c272)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1021e42c839) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x109e0c264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x123896)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13be704de)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x4f01e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12f8ae)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc4d82302)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13165b27a)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023e440879)) (.fork (leaf 0x19a2b44680d) (leaf 0x63e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12781e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1448d8)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xde1ac3382f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf75e725a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xbd5732e4)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12964b276)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722d41c835)) (.fork (leaf 0x13224444809) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10e615428)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x141e7c4f6)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11620c05803)) (.fork (leaf 0xfa1d432835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1035ff260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x121812)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13766727e)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c668cb)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1378be)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xe7dc838e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12c8a8)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb8569236)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x125643484)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x20220438841) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10c611266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x124898)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13f677282)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7506a)) (.fork (leaf 0xea1cc32855) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1005f93f0)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc8589310)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13466127c)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2ec568ab)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1368bc)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x128820)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x149e8c288)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023fc70881)) (.fork (leaf 0x1e61d439863) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfb5ef25c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc157b2f4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d653278)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb215c2a853)) (.fork (leaf 0x15623c45883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11161b268)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12689c)) (leaf 0x1762cc49833)) (.fork (.fork (leaf 0xd219431845) (leaf 0x144e82502)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1dc39837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x105e04406)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x122894)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x139e6c280)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738e3)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11de34270)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12a824)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x150e9a28c)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee5d53a8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb355f2bc)) (leaf 0x110197)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1398c2)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10960b264)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd2d9e33a)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13b66f4dc)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xfcdf23e2)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc3d802fe)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13065927a)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xde1ac33863)) (.fork (leaf 0x19a2b44688b) (leaf 0x2bd))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11361f26a)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x146685508)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xe21bc3582f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12d82a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xbc5712e0)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x128649276)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x18624c41803) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10de14426)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12581a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14167b4f4)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf21d42a835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x102dfe260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xcb58f240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x136e6627e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c678c7)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x118e2a26c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x14c691520)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf25dd256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11b806)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x124e42274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x620bc1682b)) (.fork (leaf 0x2022043f841) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x133836)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd65a5348)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x13e675282)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x6a054)) (.fork (leaf 0xfa1d439865) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc758730c)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x133e6027c)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da394568a5)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe3dc037e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x14968b288)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1021c434851) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12e8ac)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc05792f0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12c651278)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xda1ac2684b)) (.fork (leaf 0x11e23445883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x110e1a268)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x144681286)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15222414809)) (.fork (leaf 0xf21dc39837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105603262)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcf597242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x140850)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728e3)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x138840)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xeadce252)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14fe9828c)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 4 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1b435865) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf05d9256)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb5563234)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122e3e272)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xda19416825)) (.fork (leaf 0x102a03) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10a60d264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd4da2246)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1418d2)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x5702e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xfedf625e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x11f88e)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13e8cc)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc4087f)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x114621440)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe2dbe24e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xda19422825) (leaf 0x148689288)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x110a1f)) (.fork (leaf 0xde1ac2782f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11d80a)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a64d276)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x19224444809) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1348b8)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xdbdb035e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14267d4f8)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14620c11803)) (.fork (leaf 0xea1942a835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xcd593242)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x137e6827e)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6a8d3)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11ae2e26e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1298a2)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfa1b43282d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf45e1258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb956b236)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x126645274)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1622b41882d)) (.fork (leaf 0x12622c41803) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ce12422)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd85a9248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x142854)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea1d439865) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1308b0)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x120890)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x134e6227c)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63cc5d8b3)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11762726c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe5dc4250)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1458da)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023f460881)) (.fork (leaf 0x1e61dc39863) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfbdf025c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11e88c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13d84a)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xee1cc2b853)) (.fork (leaf 0x1962ac45883) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x111e1c268)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdf5b724c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xea19431845) (leaf 0x145683504)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xde13c1780f)) (.fork (leaf 0xee1cc33837) (leaf 0x1518f2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd159b244)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13a66d4d8)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb155b2b4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11ee36270)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xecdd2254)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1478de)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xee5d5254)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb2d5e2ba)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x139842)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1541a815)) (.fork (leaf 0xee19c2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x108e0a264)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd259d338)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13b66f280)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x85)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xc357f2fc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12fe5827a)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xea1cc32863)) (.fork (leaf 0x19a2444688b) (leaf 0x2bb))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1358ba)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b924c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x146685286)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 0 6 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da1b42682d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x10210418821) (leaf 0xf5de4258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xbbd702de)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13b8c6)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xea1cc1a833)) (.fork (leaf 0x14624c41803) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10de14266)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd9dac248)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14167b284)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x640a813024043084)) (.fork (leaf 0xf21d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcad8e240)) (leaf 0x1ca29451825)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13666527e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3946a8c5)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11862926c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe6dc638a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x14c69128a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da1b435865) (leaf 0x149862))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf1ddc256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb6d66234)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13a8c4)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ae0e41a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd5da4346)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13de744e6)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x6604c)) (.fork (leaf 0xf21d439835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xff5f73ec)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc758723e)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13365f4bc)) (leaf 0x1ea3b4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2ec4f89b)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe3dc024e)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0xea19422825) (leaf 0x148e8a512)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021c437831) (leaf 0x160eba296))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbfd782ee)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12be50278)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbe15c27847)) (.fork (leaf 0x1922a444809) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110619430)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb2362)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1438d6)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1322240c809)) (.fork (leaf 0xf21dc39857) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xced96242)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1386694d0)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc6d8d3)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11c63126e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xea5cd252)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14f69728c)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xe21b43582d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12b8a6)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb4d62234)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7a0d416825)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x109e0c416)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd45a1246)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x141852)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x5602c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xfe5f525e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11f80e)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x13e84c)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023f44087d)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11462126a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe25bd24e)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x147e88288)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 43 3 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf7de825a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xbdd742e6)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x129e4c276)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x20230440841)) (.fork (leaf 0x15224444809) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x134838)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xdbdb024a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14267d284)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x12620c09803)) (.fork (leaf 0xfa1d42a835) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1035ff3fc)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x121892)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1376674cc)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c678cb)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11a62d26e)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x129822)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da1b43584d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf3de0258)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb8d6a236)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x125e44274)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x20220430841) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10ce12266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd7da8248)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13f6774ec)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x79072)) (.fork (leaf 0xea1cc32835) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x130830)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x120810)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1346614c0)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc5a8b3)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x116e2626c)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1288a0)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x149e8c516)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023fc60881)) (.fork (leaf 0x1e61d439833) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfb5ef3dc)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11e80c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12de54278)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xbe16c2b853)) (.fork (leaf 0x19623c45883) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11161b434)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdedb624c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x145683286)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xba1340e80d)) (.fork (leaf 0xee1cc33857) (leaf 0x151872))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd0d9a244)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13a66d280)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb0d5a2b2)) (leaf 0x10f195)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e635270)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14785e)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 35 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x148860))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeedd63aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x11a804)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12163b272)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021e43a839) (leaf 0x152874))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10960b414)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x123816)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13be70280)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x87)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12f82e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc4581300)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x130e5a27a)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c440871)) (.fork (leaf 0x19a2b44888d) (leaf 0x2bf))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x113e2026a)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe0dba24c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x144858)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0xde1ac3384f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12d8aa)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbcd722e2)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128e4a276)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xee1cc1b833)) (.fork (leaf 0x18628c41803) (leaf 0x185703604))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x12589a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe619431823) (leaf 0x141e7c284)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1d432855) (leaf 0x14f86e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xcbd9031e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x136e664ca)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8c7)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13783e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe7dc8250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14ce9228a)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12c828)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb7d68236)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x125643274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xda1ac1682b)) (.fork (leaf 0x2022043c841) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1338b6)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x124818)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13ee76282)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x72064)) (.fork (leaf 0xfa1d439835) (leaf 0x168eca592))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xffdf83ee)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x133e604be)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3945a8a5)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13683c)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe45c124e)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x14968b514)) (leaf 0x1f63cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023fc78881)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfadee25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc0d7a2f2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12ce52278)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c2884f)) (.fork (leaf 0x13623445883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x110e1a432)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdd5b3364)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x101163) (leaf 0x144e82286)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19222424809)) (.fork (leaf 0xfe1dc39857) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105e04262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x122814)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1408d0)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728e3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1388c0)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeb5cf252)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x15069928c)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 4 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23dc798d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf0dda256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb5d64234)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12363f272)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x15a29416825)) (.fork (leaf 0x104a07) (leaf 0x153876))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10a60d418)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd55a3246)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x5b036)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x102145) (leaf 0xfedf63ea)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc658523e)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x132e5e27c)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3345688d)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x148689510)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de1bc3582f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x11d88a)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13c848)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19426845)) (.fork (leaf 0x15226444809) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc214426849) (leaf 0x10fe18268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdc5b124a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x142e7e284)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18620c21803)) (.fork (leaf 0x1ea1d432855) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e003fe)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xcdd94242)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x137e684ce)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a8d3)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11b62f26e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe95cb252)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14685c)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xda1942682d) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf4de2258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb9d6c236)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x126e46274)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x720dc1a833)) (.fork (leaf 0x14622c41803) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10d613266)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd8daa248)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1428d4)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x610a212422843084)) (.fork (leaf 0xea1cc2a835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x101dfc260)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc9d8c240)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba354668c5)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11762744c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe65c5250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x14be9028a)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023e478881)) (.fork (leaf 0x1e61cc31853) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfbdf03de)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc2d7e23c)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13d8ca)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x20238440861)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x2b7))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x111e1c436)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b736c)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x145e84286)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7a0d40e815)) (.fork (leaf 0xee1cc2b837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x107607262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd1d9c244)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13ae6e280)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb1d5c2b6)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11f637270)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x152e9e28e)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x604227451590a6199447486628a27325c1568c988a2316dc2da82948a171acc285450f8bc223742f3450d91760d7a285c6b1052905660ac884c8a131edc3df8857073a0ff2283c6810d06219a26fc4df10a5140e407881510cd13a642d818109d1077e55581df155913e633988e90ce113b630a87f90eb113ae0fd885089d3116c22544e5896e0e220fbc1f710a1138e35a829489170ab424540e381c615ac42b44e1873a0e8c1c4885a888f111c42d44df8c6a181c33244dd909a03bc21482ca89b70a7c2d8855d0aad13663ff87e489af213c07281d089ab0ccc197829689a71f14265c1531099130641087f70f7a20ba25cc85b0fe6203425c44bd8b8612d225dc67511ca19e225cc85b0fd623cc3f344b78e961d3414a44b58d0a19fc14c44b3902e216a258c853098e1a1433444af8732113a255c6e1095512b617382e9052512ae3728298895311fc22142e38d2e1a6c14a42e185c60b8414944a787461d2442b44a585a20b3414942d780b6029a16ac2d705aa0a4a251ccb919910c3e1878b0e89430c3c586449f861e2c2a24ec30f1611126e1878b06837b06f45114499837a288224bc1bd143d12560de8a1c891306f450d42b5856a2852243c2b5142510d615a8a1088670ad45074423856a283215bc2b713ed108615b89f4883f0adc4f9441b856e27c220cc2b713dd10561b589a0881f0dac4cf440986d626721fbc36b13350f7615e897e86330c644b743d1863225b2191c32312c10dd6191895e857325441ba82b912850f161ba893e8767211c2814395908613e21c4c8170c4e1e121c1c2dd05250e062a3854910cd0de642b86110f2a1d721bbc6110f2a18ca1b7c29d09ea1a8c277434f964218a4591430f9606000458242cb829e213215dc05b00a901c6038884e856f27ac14f89ec856b282450580f1909a03c442742b393f2223c4fd42b1944a289c08bc117109906f650b82a71431002e00589c913ad002e1bb81bd06d6268c1a98995069e261418c8975056a0acc15b82bb05960ac40058cc7198a2412005c00b12250ac6158892085970b2c49542bb857624e215bc2b712910ace1598958856b0c3c4b341bd86d60d4c15e8319064626d44db89a7134226444c98989130225bc4b0836f05720ad44a08943127a24c40de892e86df25441b7894c86ef26e44e3437586ea24b414d892e86eb0ad4498436f8a6621221b5c997054226621a9c2bd069e260a15ec35306d60af415c82b512a625544a68941128624f449881ad125d0dae191896286a70c644b8434f869e0c8c1878964869f0c644b9432392b6000c4ae431992d20a744b5430f85660af44ab42b3856e0acc4a342b785760adc49b42bb85960aec49442cb85960c3c6628cc312050c3e005891085970ac448f42bd85660ae44a242b3856e0acc49a42b785760adc49342bb85760af46618cc112010af6005890e85770ac448e42b985660ad449942b3856e0acc49242b7856e0ae46608cbf11fd0ae6005890c856f0ac448d42b58566248c15a82b7197a32ec47d42b78016242215ac2b1122d0ace15982b5197e32f447e42b58016242a159c9190563211448a400b9082241a004c009119a002a157c0091196002a156c0091192002a155c009118e002a154c009117e002a003c0091156002a002c00510ee001a153c00510ea001a150c00510e6001a001c00510e2001a000c00110de000a14fc00110da000a14ec00110d6000a14dc00110d2000a14cc8471086218a14bc8451082218214ac843108e217a149c841108a2172148c00b107e0022147c00b107a0022146c00b1076002213fc00b1072002213ec00b106e002213dc00b106a002213cc7c9001509de39c800a84eb18c400342738c5e001a138c603000509be2ba800684db15cc003426b8ae2001a134c56f000d099e2aa800284cb154c00142638aa2000a130c517000d097e28a800684b7144c00342478a22001a122c50f000d090e2868006847f1424003423b8a0e001a11cc4eb000508ce2748002845f1394003422d89c6001a115c4e1000d08a626f8006844f1374003422389b6001a110c4d9000d07d626b800683e3135400341e189a6001a0dfc4b9000506f625b8002835b12d400141a1800e12cc002419f800e12c4002419d800e12bc002419b800e12b40024199800e12ac0024173800e12a4002416d8006129c000414d8006129400041418006128c00040ff8006128400040fd8006127c00040fb8006127400040f98012126c00540f78012126400540f58012125c00540f38012125400540d189120022066c4870011032e219800881930e5400440c784d60012062c2690009030e133800481370994002409984c20012049c22f0001020e1158000810308a4000407f844e000203ec223001101ee110800880f303f4002407781f6001203ac0f7000901ce07a800480a703cc0024051819a0002027c0c900010136041800480970204002404980fe0012023c07d000900f603d8004807301e4002403780ee001201ac075000900c60398004805f012c002402780920012012c0470009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x8c21d9c07107651b3e367885489cf000c27342a985521cea336c66d10a519ae335885287b30f6442b4839853e033a17ac2f510a90be617c885485f70bec42a42ff85fe215217ec2fd10a920de14e805480530a6c014415582aa21321edc3db10ad0406153810082a30544426413b8276212a41ac135109504c6098884a906704dc42541398272212a201c40310b10ff61fe88588803100442c43ff87fe21622abc29f0aad072e0e5884e839b073442741c98392213a112c0070449073e0e7884e880b101442c475d8eba215a3afc75f10ad16662cc884a8cc7198c42945958b2a212a3b0c76110ad19963328852905f0abc41746698cd2214a3f3c7e710b51fae3f5885a9063002441947e38fc6216a2f2c5e510a11d5e3ab88568fdb1fb442d47e98fd2216a2f3c7e510b51116222885a83ff07fc428453b8a7621222eec29d09dd14d629a88488a7b14f442445378a6e212229cc5e710a1132629c884889271774428441f8012124a204c8570f6e118432d403b8076214c264884a8647107c20489e3137227244e689bd0646023e4d2808f134d10264e48408826704cc425482186fa1c441b0481d909a03940ad815890370b0c26a830089db13b442b48158e5e18dc33c46f387420a4a376c6ed0de6219a408c40310b11de63bc894e881310244e845338a663232407c53319150ac6158897a8e431c844c546cb90aa185438f86ca8ccf199c42946d390aa0df442986150da5053e14e82d1029d200642c84110f8a0e5c20146e7978e1b9c5e447fd8cda19ac3db803b10951fde14c87c9800a0a5a3e3cae9043a2b9a3dfcabb152e2a7a3ddcb750d0e2dda3dac6ef10cd1e26037884e8eff0d7444483668e2b17b42ef44d189a2212236fc4b50e2a0a620abc157109917f63fb87f310cd15b616183628ac71b8c36f88668a5b1fa434c8854897f213c0e981ce881f10b4084840687bb1314332421d843a17f4424421d90a20874427436b90a2081c0fc43538ada216a15ec0e10c5d0ade42580e1041a04ca15ac55f0ac6212c106802d02650ace4298223045a198a071c29b097d038607080e3109506f6351869f0529025e198832d10c9002e159877f037a0ad418c8a07056e103c1ee800b057a0d4c1b589e713d226e429689a513b2025c4bb452d92fe264c3c489a713b6262429688488f1326844c7899f1366270c4e489d287bb0f744d789b91381103e4dc840f1386275400589e88eff044451842b3948a290c3bf8a33056628d23bfc3191406121c24c8421822228ba18cc4210efe10244ea8319081e27123bfc9e5081227244e84409863226e44e04323857226aa18cc2b907ba26c215cc4090efe1e2418c83230ef20ae23c4c2b112f91dfe390898c8ef321244a584d112991d6657a800715ed1d46597800516611d2659e88530c762cfa39cc84917f61cdc5fe472d90a61cb442b8c5f0f723172396cc5d0826317a299c53319121184643453390ae14cc644845d190d14ce299885a8af732a41578caa882b32c40048cb2881f0f744d984150e420d4c4c843dd881e15ec15883dc8af71c844c742b192ee019c4bc4111944a044451282b110a215ec51341119096289c0888858838f071c42741ef955607bc5564721930e01c44c4415396de2e0c5c28b7516ee2da445b8b60829f017402a4053909a053c02981528e370a8414b428384b20a0c11847158c1e19b2346c71d0e36219a344c6890d190fae62083eb18851a3634682988e27215c3ae88e30ebd1c362e385c50a0d1b2636488548b8f171c2e584b480e7213c03986fb80da0a5a375cbc71792164437a88548dd3216c3f188ef0fd50e0e16c838283a30744427445d88ba1b8623088568893112442d45978b2e212a08bc1170af62142230c7fd08c2216a36cc17d02fe0a4a368c7f90e7a1fb2363c88303711afe4258109109603640ad81388d57075406c81ba8d4b05fc02a469190ae10441cf83d88d1f0ec41d782928ceb102c20b88648cdf215436788e30da108fe4248539047e14d2330c6cb10a9197622c839d089d196e3ac88568cb307540e74073838e0734039865183ae0a5a325c065014d191e6208799188518c637886f7053118be0da887f0371104e20988588a2f11fc28b44a7894e0ff2316c4a70b71079e55581e7155918ae2d1859f10cd138e35b84e28c3721442bb85b50bbd186631e82948c1b323c2428c908a67321c644853310022152269c46d05ed10be42684d3085e180e44981548c03298453b45f59556076c55645f18e5e1c2a29fc8d10a7d099e3698854847308e413382948bc321641d485d9885216e20fcc1f910a1175e3c488e50f19170e2bb85bb8abe155a1fdc85907f623041ff45b987f6216211dc23b048a14ea2d3cc71055631ca2c9c8a503f116465e38335179116366208c430f421e8c14c45898fce23743f645098a1221622c3cb99175d161660382a9181115ce64985728b07185442b45818e5e15f616d835c8aeb0e7422245138a2632722b9c5131935151e2a388548ae31e4c3c888668adf204c40688668adb1134451844283f721440fd88a103ed156622f861510a90f9642683e507be0552124c2490ab115ae41388130bf620ca2acc61910ad15562b282988aa7117c2a8c181089115261ce88568a8f0bec45882fc87d331041f48c428a67321c2378c888a2f) (ReplayFast.packedGroup 6 0xb74044846e9253034c0818838924f213c0eb806d0395249642a84f510162482491c8571016185439d492190aa1854157491f853212d430f867a923b215c3b0875f0c22159c14c491b8e7e1d0414a49198c121d6a36fc6df10a5242639f89088d4b0234352491788fe12143f1416582ca05ac26a4915840a02340bd820092270a4c36c80ce92231e543cb829889df13f4277490f909a241426e490d88721182301c21d0436178a0e8c84f039e22140e844cb909a180c265490b88be118623085e69213182c302490787fa226c20246f3873e1bca325c20d0c95241610c821f10c9240e42a88e9119601842a34107805a022c08380289203097411845538aa6216a47fc85b08fe110c47ec197032a0a4a47dc23d046123ce10e821b092523ae2fc85e90bc523a60ad815f09a9085e10382170bc5238e0748838919b04c444a81329197056c0af82969193019417b46a58436081c082820088df01bc02c86a488c311842378856918f213c07281e30395217628d85dc870f0e1c38f8854908f0a241458292908b1d143a382948e331d14311c6230eb5185e38c88528bef185c42944c197aa2f5c2c88bbb173a2e9a157c8550e221982057c717055e17dc26040a9815e22040544843984630ca24ecc1717e6127241fcbcd17bd126e24d8bbc907b2e8c5de483b97462eda416cb7b17211f1e1a78b648ef32d445b2475996a22daa3a4c7590e911d465588ac68e5b2ac4566442388462a6a38aca851535170e5428aa08833106453b41118222294a2d3ca3914a515ee0888a4c8a0b28e4526449b893621745d2449b8866211c5c9443387a21f1c5be43d1869e1d445b3434f869e0f44219849b16310d3e1a78b5287a3123c1e8884515bd123e244884315911226244883f15651226211883d1539108e211883b150d108e20c877914f1106616a848914c50b560888423149d0aee14e801305aa0aea088c419022228ea043c11510a2042408d87151095015614e808700b6064402a448d853e1d1c2da85c286eb20b428242c1891e0b02127c48d049d0ae615c89cd06ea1cb44f04419857210642bd89ce8a67169c299485f90be14ca431c5a710c522fe42f8862917730fc62748b5987a313a458cc3f189922be61e8c4c915b307461748ab983a30b2454cbeb094122965e28bda91472f0c5ed48a1978a2f6244ccbc317b122465cc8bb0911f2e6c5d7487f96e22e1a43dcb73170d21de5b98b8890eb125c5ae430f95a60c3a439cad5061d21c65538abc90df2aa455f486d94fe2a42005c00b14dd21ae0058a6c857321ac15c89ac90d726a44df44159942105224ccc9f0829121e6508ca48843327c65243198632295a1e2c31914a9002e18c800b14b10c8e1e28a3c863321ac2108499090e0c8c18c8a0490d70f145204869878a28fa20acca30829144e64a85128a6732142994863990614ca407cc81101d218663f880e8b4f316c2d3485f98b2169a3a1cc570e851ce662a87428e43314c39044a197f2128224fcbf7093d16165fa85850e7230022c2c585181921765c7884796f21f1e5b18751869e2d3a24bcb1f092d125658e8494886b2c6c21a4749962e10ca1a7c49b0e921d4458a834f16491d463a88b328e931d245a0430f95ca0c3a20dcae308350fde57083f68eb32b741e8449b908a126c3ac8adb0f8e2baa3acc75915f121165628843955e20fe54c883d950620ee53a877994be12265258423822228da20cc9df06e9044639681110912108c4fe89dd083104460888a288e5b272c2bdc9a913750ac649e82b0894724ec1584415894610542bd8cae882b105465b44a389461cb42bd8cac8e5b105465a45a78b4e31bc3968c648b4f169c63c47438e8631b43968c628e87169c63b47218e4231ac3968c608e43169c63a44a189421ce460244a18b0a304224fc49f0e72300a24fc585181d127624e873917fd12762c28c0a892f125c24e834f165912763a88b3a892f1d245a44495892a125c1a78b2a892f1d4459c44958e922d1a21ac435092a0d3c59444958ea22cda21ac749168910ce2198435069e2c9a21ac751166910ce3a48b42861f0c3c21987c715e510ce3ac8b008837128420d87c715e1106e3ac8afe87ef127c1fb87c715dd0fde3ac8afc87a312741e887c715d90f463ac8afa878b0f1424b8323140210d21e2c11114590dd61ba84950866106c4ff4375822228aa158c3f70e420ac41e88375078a1de21d1c3a30e86215a3dacc670f8a31a239bc737109114b622d847108da14b2067c29f022603a406746eb978e2f2437587b48c0b000432086250c090dae428810d06d51b4e1b986d289e70dcc42a87f90da513be14e84f309dd207e14e805900a90a0e00082828d8f075406c86c70d5516ee14f85ba8f970a7403780548d4b0a7435246d18da2216a32cc84f01ca19622c0c29d00b60b2402a456b8e6e1602270c39709c10026004856a85cb216c17284a886ef00141bb436f90b61fec3a287e483fb14a42d5836e826f21440fc889903f904d64258135111604da11dc23b1091143e2878850810b0a84042444b8896216a221c44310b51136226885a8bff001c2ff459b8b36212a17bc2f710a91d6e000860485570aac3e5473b8eb6215a156c2ad103d18ce002863289230abc24845e38bc621422efc5df10a1146615085188d9b1b3442a42318002))) (q (ReplayFast.packedGroup 6 0x287e07f80fb143e214246ac8d510ad288642b87f90e7a235250fc5ed1262177a50ec5ad0ffe1fba46ac73b11aa1d8250dc003067e0a5a50cc0030531285e3fd87ee942b1d145074a1381a6284610681b2941f18f448c452190ae0a544228520941b1cf4505c8170fdd28265b08b7f17021eec5a6877884e719b41148273053105e6161808d071e270a0baca5b14ba05d40bc829680eb06cc03a81b68b0301bc2c04a078f6e214a2bac85b08b215d2502c63710a5280e4e482b893ef116c4d949d5894a25ca4c8c51f0af2133c49742f590aa264417a49b190aa01944fb846d132322e417b498f88be0bda0aac84d01ce056c0aa4965854e0a623dac9650f6a26c24b2c8570f6a30ec45d89ed12c925ae3da898f13aa2e145cb8b7f12d50c8e4c88a49109a212c51a81630646294453248a98f6a259242fc7b510bd21a64c788a8893b27544c7849c8e431ed43904585931e16123a4c99110d10d3e4c68748856326444c682b1069e2daa21ac98d086912264c882b109122b3224ac98d092921d64c68874878b26441e24a0193220c8a088c2b11322044218cc99106310f464c8898d05620f423e3c2b1132226343e3442393220ac42114433856226444c68433172115ee15889910af5123e4c882b1091d27fe158899109122b1a20cc9910562106216ac99105620b5215cc99105620ae2436c00b10d9126e4c8898d0562126a45fc7b5117d14ce3da853290c71ed443147438f6a1d0a39cc7b50e7122b64ea88ac91572754455449f931e127a250c98f17da12824fec9d5183117de4ea8c1a849317dc124885481db03b441c402f826600bc09c41cf81de073a4fdc11d023e0a4a2e6c5f5157117262e685c9053102b63e285b8815702b443c80aa91bf18944c946cf8d9a237c36749b58d4e1aa414a489b8ff226d22cdc0c5052d165e425859b11aa165a0a8c151113605624fcc855058613542a3434190b210b408c85b883db2aac0f68aac86730ce41a0886493ef2154032846d05e915b61b9856c826f214410281368aa3216c23f855093eb21541b98546935321545cf8591135127ce488873d0bad27c639e89110ebd27be4288115043607fa4f6c647189127ae309829893d30ac44c88a49083123161fe88c507fd279e32189e58e521c2a4f1c06500ce19820ebc05f03ae06ea4f0c0ef02ad266e236899a93bf2da45a58b54935f1ed461d89af1176218c39c89dd8a2621842b989d293a318d431c829490d7023410281368a1b14341b0400b932221ac4ee8a4713ae274400549dd878a002a4ebc1631465275642c8c13074630524c8c9f901c227ea4c6c98d10aa2644429498f931e214a4e9cca7082927461918318939f212c0168411139b037c09947ad811a25ca020c85509ee1bdc364402b808200ac01447ab8f5a1eac14c49cb87160da24e3c9a3128a0a5a4e2c72f1091270e1b983688a43182432d451d8a3a148414a4989805a00a248ec55d0b2907c629d81f10a6909d642b88530532247430882750cd900fe015803f00511ee61c78737096a262448f44138f72104c42b49c18e6a0e04393862b09cd11462398451089d26fe2a1854110cd26f620883fc93770a144dbc38f0efd01e603c8296919f214c25a88ce92d72e545d68bbf12d526d639e87e68cd719ac33649b388fa113a02bc06900ad25e6428821b12f126c661d88bb12ca26be6248c4b07d230c461a499b80ca266a0b8ca5b02e229724d6ca490a0926ae233849093532e9c4d3cbbb17a10ae64dc82b8894702e411242b1894600ec15849a596aa2da22ceca5b0b3a2972013c0ab004e029a4d1c85500c20ccc2a3416394b6058c52e4345978e0d145e449a190960a5c46580331119267e6128c34849b21542fb88410499267621084989337037c0d9499988b6113a318cbc70c622f224cbc0df07b5265613382470cc1264e303875a8323063c0c88292830b06140c3829293232c441248b12931f2fbc1c38bf0931b2c442fb8b128557141c155498b8c2a1d8a4c4c73709761334424496b914a13044548be71156127c4b548cf85321b7c307866b919e19aa4c3c5670f2e1d5a4c2c4f5052902de4ed89d9016e02f414b49838aae0a5230ec2990956187436e4981822e212a4bfcbbf17a9015e02b883692fb2f545f3497b853a0a4a4bcc11503ed25de02281068447088c0f0853692eb12d414c861d0cf525ce1b9835e92e3158414a496f8b2a089c2cc496d8f6e12c24b5c8af183625944b4cc2912cf30e46244965917e1ce42898861084215cc24c4963844208b429b496195122a7a483c90710b1257e23f884e92bb13dc36a495b8cb609b43b049598c2a08a633282290cd9103e208840e8dc314042ee447188e21b824abc85509ee24824aac857122224724a9c44308fe213a4a8c08901160a4a4a7c7c507fd25363e2842d0ce107360e588930399252e0cb8195108d25264828156928f064c352446188b21182446c84b106a223409d494590aa090419782fe8bb304242ec494390b611fc1a948d9818202fc432445d8ff2216c22e81810891178e24988d90bc525060c6818b108d24fe42781d501ca074249ec907109924ee0858292927301c429a49378bf217ec2b84935847e132411689109267086c10049318af215dc14a492f898a038a496c02d0c9524ae14986d9125103ae075883888df) (q (ReplayFast.packedGroup 6 0x2bce42b87950ec124ee087893a8d8f1b1c57942c98ea20d3a02ac06f05920152579c651052e018c0dd4af190ae1e5446a4329865222141954aef9556078c5564aed950217d45448a3a95d3037c5744aeb873a116c4cb4ae9841a075a573c0e10e752b964ed89d90a9e15344334ae38f0e0ffa570c0d7019d280e0478a028b332a2c54f859895bf27f45b6457588b20e742ba88a70899265e42b8411132d270623f82c70aa50c86149806f0641230e1ce82db133116ae46184488b5316a42d5829491cf0e744e0478d90aa1c4413341f78a2207dc427478b8f16239c3c64add81c2037c32d4adb82260464256436186da0d824b2c33f0de2259256cc3f7156a2b2a56bc077052d164e0e68c24883726a40e641ff82f607fa01bc037052d0fde54d83f6861f2a6c4378aa5061e2ae443a8acf10fe106c2c389fd11322db451f8b83115e2e5c2c988a8869f2a6c1a74ad59536106a439ca9b10e52b4e54d830e87a32a6c1e847c795361f1a219ca9b086525964b28296959b0b14129c25304612b26618858518721ed445d8c25115230843238c4883ef214410d81f6815300cc0544ac788221002562c0ef07cd00de1958037064124ce10189329587216c3ff86990fcd2afe1428969885a0fea447cb5516de054c43b8b97111e2eac44c8bbf147e2f544578a4d12d222a226cc85b0d42136255ec85b10561ab43f149d3974e2f044528a3f115e22fc28989d30ae6218439c8c49187228a45268bd509822aee3738bb2956711fc4274ab1848e1b143618272955f11b40d9496f88e21fec0d943a387462162443c85113de221c4bc45a594b6169452e469396ea1a4c5bb45998bea2ad2137c96f04de166247ac45709211e1e20988528f0b1e1447a8786933b2a6c61885c3156a2b2c1fb8b5516d22dfc5ca8ba717762f440e68585187222ec38a8751069e1de4416883b093a309c61a8c4b0e7214cc289899d0ae6203c3908c45188e191c61088429213310462187a312112aa63fc8a0c8b771d1c2dd45b383b2074c43245b18b6216cc14a4aa785be1f8a550c84d0436045426e4a9d83a207540394a9b95b2084c56b4319863229245284a99971a0b7c5c54909988224246214983908a260a548c2cf12e52a1e42b85690c2a1d5e3ab88f50cb52a1623887f905f5152e2a2854b053110de23884370fd503b60be83ad01d92a0e032820d036629e644f81b094ef212c01d820d0275026e04c809b05f9291e38886171446031417b42d78526254416b425584aa08c23adc8570e7623843af41618a36147c14a404982c2057443240318092011c01880848b272eac6248bbf18722f545268a2889d728d42d3884b14ca299c0b18a470a09081e428808d040e21442c984ea8c0f181c0de875a926705ec4994a75839a29be5e88bd30dce2ecc41d4a6b80ca06ca4f5c851040a02340fc488390ae1fe448889f1144215944f5416f82ce05bc26a41eb955607ac55642ff90aa0bf444182fe94d311ac24849c190b6116c225498d900a0ab2437c86f152e2a8a4a4c8570ff6196a49bc7110d421c2a49ac08d0a4a177a48ec98910960a6c014829500762472456c849126e24d2455c84d06620cb4474894890d313344e045f790d217da250c4a10bed10d625088aa87ef0fdc21a43c5878a29a218cc31914d517de2fb88ac8b0b17dc61544978b0a2f345f24495892a263424b8b5e948712545ad49fd892a2d622c2c58513f9127e5f4849e8a4f149c42445258a4a212250ec199148527c64f888569433081404681151265254e3508a1c9193215423688c891bf18d446f489b9136216a2ecc5d910b124f649e88588b5f16b442d85af12a523ae47588508e331ac438c485d8b5613d442e47e590b61fe439e87e487370e6c12e88fa8ffb1ff442942bb801a0aea50ac6b5142924261f88a1885070e7c162823d050503ae1d680ea8d9f1b3c42a415182a221322f1c5e310a115762d4855d0aee155a420c5ab09fa13c442e469f8d3e24221cac0670729092e12488410495169e3a485a694db205c3f64a6387560eb41494a618b5a179a52fc85b0d1e111250ec82b14392966347823094af1fe442d46d58c2a202c36a4a55821a212a529c61510a5293e42d8699102e226a526cbe7093d290e5218856949701140144a458d32216a521c9110ace1cea520c5610aad0e961d283a7052528fe43488aa947b0b5420c860102c6291a018c031006a06da4f6cbd1039b27f45f18584809b07344274047808e01340db4049807201240db426f84de0a624bec857183e309461d88bb117e144c4e9857310c227b439c48bd92fa127a45bc7bb10a520fe5ba88b716ed127641f849c8c3318fc30c444b90b6111445e844a8a6b212439785348c7718ec429403d836600f40dc4a3b953e2ad2048c091108d25a62fb896883cf00cc0af813c83bf079c0ef88648ca307543284a39859e28de22f844e925b0dcc045892c9463215c2b2865a945f215c3fd89f08cbb0b1c23f865c92030eac48045c9955617245564a0b896e282a50cc3ef052e1e8450c4a2d8c0a0a52515cbd518922f9c61c849f145317dc61445ef8bde1ecc4174a278a5614a414a4a2590aa090417c42af80ca019c15740eb822603aa511c6170e220bea50fc8510a56287a459c0e10ead220619388b306490926124885285f3215417f888105f1) (ReplayFast.packedGroup 6 0x7be3ac87bb16f507a62948ace83972aac55681ef03d1033606681ca8c0f18f40b6860690e721440c489ea892b21cc24a4ad395a6125243ac87310e9144e5698874890f144c24344218a261082448cb1111212b465888bac94fb2c445d543c5878a29f218cc31914f929ee5688ad494cf299c53d4b05890a213a565cacb109d206e1b9881a960718dc5c64a9d953a213a0fbc18303ed26764ce885495ef2cf442d4697966e2152305c6970c152bae581885a9383270442d4acd88262c1255fc18115ed160e42987870822160c28a4a1d957e216250cc19d143924360bd8a18876b0e8c48643a787460ed206ac3a701a929c65758856932308d4566439b8c722642162c2c5073520c6418884e8ea329c44d445998b32213a1a7c751069d2b3e38889e495972a5c2e68599159e2b2c56a8b5a972b117c54141e593b627640f280b68f3b1e74621444588b61112499c105126527fe4ff834e96732ce46204b3f947e2f5459f43a585d212b41d280d490632a5c2cc46138956244430982988913144441843f789120fda0ffc851040607fa5c0c899177e28fc5ea8b71949a2cee6188857183e191c59d4967915e259a5a8c6010b8528ae5ea8a2a8ea3108c2fa87508c4329345a846138c42184c31949a7934e127a584ca9316121baa419c13910f220ca191c32314f513ae2758a7a96272e0458949dd93b627645b880b688ab107422a837b042a12424e9c9db13b215342a7856e8f93274c1a7471b9882310c2c683f107de1c6a0f2c0050a9504ee446813b0207038432d40d5820603520f1caab155a17240f281e30f9126be61c89af11763094610864713b92e4e2c28c3893a72d243a8459393a62e9c2608c4118862eec52683f10f4628a450d8593135d29fe5ba8b770d2629fa5b2cc39093e28a2504ca3510962134524816316c920fe589883f14112e465b48b7a8183276c06089d8892714940468492971f213c2fa8ab4971b1cbc28e893697172f1c5e4833b86760d0c4324b4596c21eec5a24ac990b611ec56444bf909e086425f4b89959e2b525c3c29d16692dfe2c2897c94cb299453d432187060c825bec453089d2dee5bf8b1296f319445b9c29700be06c25b8c2a70a952dae1c0891096cf01941804b658a0a180240dc06510352d8e0c5818d05252d7e10c822496bb0b6c4db4b5b93fa0fdc3064b4f913e072259ccb39188528ae5268bd1169d222e5c18899162228fc5d588af177e28aa0dac1b5111606da5accb3510912d4e3008a8a96a312845a7c1cd14792d263008714901f0b0c37dc4d50df51bde5e38bc9068a1bda2b9c80f0ae525965ab8b688def1bdc4b24b478e2a0b2258ccb7f16262e9a4cec7f9163122f65df88bd13392d165b4896a945728ac4544b43977627b237dc32b064e095c37d4b4195960fda59fca4d115e28a461c89dd98921ce44ee425984b208c259ec47308a6112247ac20f11e9123e247834e967722bc514896792ce22a259cc3ef07e20a5a59bc6150ff22652538cba9177629bc5388bd0966b058414a85c7899e038a06ac19501a912f62e384bc93330b844cc4b33852a2176280885c966313bc14a44338866215a597c37b09212cb63bc882c96571b94367436187160d82530c85b0ffe29822bac85b059e15d2539caab14e62ab2594c93f00e52c9e10d884e89530b6c2544b25920a071a591c6150d91188e3d086328c17182c3114b21829204d258fc5b303752c7639a87270ae127be428817b13dd2c3e1a28297067f2f1c19f8bc89553062c58748318d322aa2399c73310612c6e268815894372f1c5e48345143618c258cc6150cc127c642b8199033a159c4f84b1790ae184c5794b1581a603b2587c0d310712b2616d835295370a8414c4a99961e0a62549cbc706762f223cec79d0f3e219a33bc67711a219ea53fc68b053129c62c88b9c90c321842b9488f85b626ea306ca990c1a223a4e9c60d13a528f63068ac8933b183454c899c811f29c40478a3c861f2a64306830e92fb18344be47b58c1a1ed24d7c60d135d25ae54c860d12d527a6538808f13d122a630688a8905b2a6441642b194e2023c54d82b08913023c538848891232a6444845879532161a088c08f02211f1e0478a710f8d108e0478a71084515ee047857a891f023c538848e93ff023c53889fe8833023c538841885ab023c16a42b9811e0ae2300ca710c0121b6538886c801729c40058a7f1525126e54c8a71011e2a6c24d45138c1a144a2b9c60d0ae52c4e54c8b9494fb29c453e4a7b94e229ea588ca99172d2c3e30f891f11a219da29fc53f0a7525d639884cd12e92c3639888a7899e19c2386c6270f1d12f638684bd0a0d113642d844d114e1112219c0df08b60f621e8ca711532023c1e8882d15fa10ca4eec60d10c62772585c1910d492c26003886492df25bc583c7f900ca21520f4c1e910c91cb639683f6955f216c3fd8a6081af035c5574b0588e20f2c30a876096071fa447b8aa696030f2c1e782f68f1b18543c64aff81be2aba57ec83f16c11836306884e82df2a943df416582ca05bc04b446188b2216c238846111f21fa2539c1e5109d035606a88e294e329c40c18a728b9b213c54b8aa30b99060e0c1884e95f7216c16d847f0b552be639b877e8b57216c2d584428b272f442c94af788fe230a57aca291871190632086430529)))) (q (q (ReplayFast.packedGroup 6 0x2f1c50d86310dd60c140ea88c702020e042f585f90b4217fa0a5c85b0b5a1ffc47c413f899208fc5b540318ca200c414b40379092214c039885b006e301c0398beb10b500de2168bef109e243442780731812303c2f282130b7610b44b1840510b623e43ff846f08e20e3c1e383cd0296214c388885b006e04fc4694963909e11bc5f8405381863014029829300562de2469c8170dd1052e1e683c710a61c44237838f122e04fe216862d12c6292c021813f029608dc328810116e502060be8ae0806f258c5258a1d008604fc0a5807f010208dc3288101006d14de29e88d30a6d2fc65f889b69823017c042409f813e06c2607c07317d6216a606c2930db22b822ddc0731812216c124885714421fe43f2873d0fd61db42dd89b50736214a605c8570f6e157c3a384ec981301cc42d842d10560d042dc8113070626da0b4c169052d20be38e882e817702ec14b4c0787362fa42884b3f96aa054c5b78a7d10ee2efc44888a5167d0bc617682f1047a25441b2482f90461fd441743dd90a618fc1ee4c05849201fc343c8530e221a1a563c109158d2cce156886685c70b8c59945a38232168a343c853054a18dc343866a92c70924216840514961e1c03f89628cd719ac42944078d1e101a601c9ad1803275c532496392c6214a5fecc510e7101ce039884892c70a9431b86870cd906360c6881e9043215c2b287970eb901ce039828516b908e642988210a2908be4b186628063017c018407397fa0ec40418951050a10b41c7822f043a213c0c0847f08de24fc3478119008a00ac0618072845f2ff41ce80830762254414282db071e270c124822f07462fe42918239109d2ffe42987110a4618dc385423985b60e7442b88530f6e1c441d1890d08fe11bc22e868f146209cc14d87070c7a178c32d82390cc12ff611782db1286213a5fdc0c50ca111de23b886497f3215c42987b711da10262af84090aa2213a476c85311da1a8c0de861907b9111e0c0847f088d2dae3c8879316d52fde4058ba297eb213c23e80ef038d073e427847d039d16a62f685a90bbd2fce5448a3b94762d025f8c081149526b62d389ad14cd030e04c80c3054914a60ea852897df045c2dc4a4b885a0d042dc85a382260a4a117c22f10a514a606e862e845f08bc42742af871e0da2117c22f050a2fac1248181157e215c3fc87b7055e14a41d18083087e0ec421c84ed12a203842b481b3071e11bc1b4868f014604645254529957e215c3db87f9045e1c441428beb049228843cb8bab0c6e09ca117c28516b908ae2d1862b045608bc2b1852897db16b42f685e497d71a8416f89b697d31d2c46f48f98fd223e42f345e58bbe234c2f24ab5956a29ea5ccc9fd17312f9e5b6862197661882243cbbb16ae121a5f2c36d07160d8a5b8c46d10352cee60f8bb3177e22945b8496b90ae191c60f8c3112d62cec5d98a4d0dce2f525f1c01b003200744d04be1970622425efcb9d10752cde3dd8b4c8c43214c5a587bb16aa2e0c4488b4483df2ecc4298b4b0c4207bc59b88a294a7212c2088a5297b3307c4298b4b03de2f6c5688751177e229426086008c43214c5a581ef17b62b443a88bbf09821882529c84b04062f62140ca530cc90966140825897b72d843dd8b2c917b2d843dd887f16da2e0c4488899147e22f25ecc0df02712c265e483431611273610689cc965f0a241cf83fc890f2da458c446988d22cba20ac48708292f3e268894c979b212c5588857073a10442194b65886a2eec4578b64979718ec1fe4ab190b221345e58859109a213c4298ab108561f145de48bd94fa22f25e5c84b07e60fe41d883af02122544590868f08de213a5dec84b03022ef408481ff0c2a11fc16d8abf089611bc1a9844f108e1cf42298457120e1dfc3d78acd0f0e1cdc1c5879315ba212433a80490012001c53b868d0b052f1631a863917452f0e314807106492cae4058b2a87ef2a5c1fb4b2b89ee2caa139c99504e6099a558c859109a2ac442783af076225441f983f910960424590846f0d1d2c86425802d164226222f8c5230be1247e25a891f099a12ea558c85310b2213431b884b02121c4430a884f03022ef423f82db08de2eac22583530a2e211c4ce82670e7a2ac41fe449f97a2127a3d7c7af0f221d820ffc851043607fa5dec0d3019d2ee6428810d040d2ede39b8936976b290c5b64bb1806604d24aec6e512b92ebe428810d10e5283e48d8a0f0529180621a8600975b1e1c20887610cb609b41394b15800e219a558c787159a1e5c558410b82162c525d5c45f058e145a5d2c58714fa2e025d1c2951236158432d444b88e21fe4225470d8ea218820bacac102e9126640b870c8843108424c4b71947e13045b84601893e2cea0baca3514020c645408a8d15122a943df8b8913fa2db4005886f10ea21fc2c3884b12d60c3c5b48345067e2d540ba86009743213c2fa8a3514020c645408a8d152e2a8c55c8a5114f62bb4533850513920ae22a5c9db0a9627625cdc2b90a092e665b68b97970629f25c7c21d038d18065a0860116212e3622f8065036d23664ed88d913b12d964548bd116ca3122349cb7b16261a4c3bc85c905912d6e36a8071066a220259ecb4b03dd2cde5688bbe94eb20f453a4b1195022a242e18b8e8917114c2454ad597822f52294c68d055105de52d817714b9) (q (ReplayFast.packedGroup 6 0x2c920b3c6eb10ae00f4425884d10b2042441588dd104e208c111897702ce293a111c6990dd6215c01e884b109a2164084882b11ba209c41182230fb21f4c2f08627045e1a6446f88570c2a1ebc425884d0212104c32d8761162e212413686270d321cc411380ad0f0a13e413184cd099e05842de8294845f241c4a7843f075e0ec43c28499049e1dfc13584f30e6e12ac27c84cd1091088e527885682cf212442c842d0b720e8c42b861507fe104c3b0865b04da1a640b3868f087e0ebc220895113aa093c3bf87af0e3e13cc36587370ac612ac03385f9106e01c4111822e8b7b13bc14c422784da038434c8615087e0ebc1d884410872093c38f837309e6160c34b86610956158c5b58067044e17e42ff85bd14211cce4e8860a80d3213c36c865100d11b7e32d876104da1b7a389cb6114862f9a383c85907561762380c2690e751bae42c884b109a04242348411165e18bc42746878c762f2c1d0824e8c5f11bc30d4621952e27fa24dc79d1881080e39884ff0db907be419884a83db0e8c1ce87e6807b213441587cd18f600f43fc88570ffe11c4101403d9582212c426885902121fe442b8411165e183450e8163146a28045248a5114ca1ffc628803d16822c445018a08807b1ffc5a587f91842215c2388b550936310462183ef07e21eec5b08b4b146a280418c884b109a058c5248a5114ca2a3c5408a89154a1efc5c489fd16da2e0c5b48b7b15a2002c437887510fe224406f810917ba26e41068469016e2684501834503da00f450488a10db228fc54a8715059227240f7449b8f762d845a58a3514020c64425884d02c629245288a65151e1ffc5408a89154a1efc5c489fd16da2e0c5aa8b6916f62b44005886f10ea21fc4488c310ff230845ee86210dce228451f88af1152312461c8a29149a2f545e08ba909362f6a20ecbb31689080e42588590212294c1018411165e11a404681850682080402c81470839126e5018a09077907be5b08b6916f62b443e3882d17522f045a581ef09361b9c515461b8de63032306c859072e10a4201460796962f6a2f9c86310c210822f5c8550d4624920b8c625123105a652d8a5d109a05c40b445bb92a20dcc161835e8b43216c40b8abc830f21440c381368abf060c09b4555864e1cdc33844d9939a212a234c84b041a273a021c15f0086132a223c6270e6219c220ec6f31021103620e89aa87bb0b3c55343cd882221621e0c5fd16650ef6540884f152e17d45a3402b850a00aa051c0a310ad0ee642987b705010ede4988bec874f144448b40378c6e2b3a015c02b109e00dc237839f0b46230421683fe84b30e6c14a402b909e00ac12c846f14950d96206821108d10d0606f8a10860711bc2d142eb85d61a8422342f18e9a155a12cc2d904b10bb62c3889885831a3c4a142bf90ae157c3a0865a82cf004c00b8166854b206439941678762292a034c069009900de4248037054a059c15f870117fd0afe01b852310a61c44397870a82cf215c42987b70e2218541ee86a10d46246c0b342a590ae00dc5ae89b710b60b7c3fc82a50746179c4298c0710910a964db82d905ba292a128c5f3105d093e4a8835e8473215c2b287970e25059e42d82eb10ae214c30a8bf8813f23b413940379092214c0b3824f013e216c41588dd104e208c01b8a1d074204641c14045940626b201bc3a310b60b7c6288bdd18f6215c60f87f9149e191c44d87b70c2a00dc5d9880d109e2a5c27688210f5e235454082c3160a03843cc876f0bea24344368b9d186221c45608045009e01441e689c905721d2418c8a8d15462ae45c4849504722bb45a08a430c1a2d2a11cc74918062924528404581260b742d1838f050a25441c18045005200ec11c424f82ce0a1421683410b72044c1c1424d93b615344ec4167813e216c4158285136d027e16d8167073a215c04f87b710a5027e0b383b1075e25441ce88570746027c38286fd0e0e20ac142838f1386214c30a882104e611c42a8884e849725644294167813e0a1421685b915b60d04415802b04b223fc42740c381c2244a051c80b006d027e16d89ba80e7215c488875f162e1552015c28500562122029c85b0b5a20ac26c403790ae1edc543402b806e093c1e083bd0742092c1c7884f0bea2a5c04183a300e631ec42d8249085a2434237895115821bcc2d1885316960a6c0228107005600a40618a330ca2280418c800b10e2144c051814b150218bc546818315461ba455c881717122ecc4fe809f140626b45768b4102ce148c34385e30c52087430380530426186c5814167885a0e3c0618b4b0742020c4a883c318420ee4620839718620f045ee82f106ca2e74126825118a20b0459f8853178e2a4c37b8b0f06061a140728101054a059c15f40a38d421aa435382df12620d945f6809f8146027a127c0730496093c42d88570ff223e46038852849f01cc5f5885a8497213c01b80830496287423785a2849701cc42d88dd10ae293c5d9824914421e443cc87930f2e191c3fc882b1046213c01b83a3121a2fac4db889b140e2c143b789d30cb62a5c42785f510ae15a4540886d10e2038461882ed173a2b0460f885b18a220ac5ee88271046020c63d8b4b0496144c12783b7074e013c0be89c905721d2418c8a8d15462ae45c489fd079a18345a08aed180626e408843cd909e) (ReplayFast.packedGroup 6 0x15a409c45ff8ff617ce3568a0c8803104c20045d7909a042421680428b7b08742f1441d885a10722ccc85701be1a4227dc637126d0bae35082eb10b510361c2840c89e7215c1d1868f0cb60a6c4b844c380c20dfc05a80a4887b1d244268a4914a2300a20ec02b158e212a1d9c84b0822037c465810903dd0e5638f885286eb0384109803b0b1604ca19dca030e922944532883085df0eb41d5895084db1e1c276885284771ce42f9422f90b204242088b2e807b1bac42b873d007a280c504403d807a1f6c63d869910b220ac02786eb18a2213c1428b610f762d2c51a8a010632002c425884d02c629245288a65151e21bc5458aa50f7e21d443f828905162c2c5608b8910ae307c5ee864710622d043898c3103bf11bc0858846807b213c41588dd007a1bac02781df045e2e743f38859050a1eec5a58b6105120a2c42b8615183e212c4268bdd18a228d450083190016058c5248a5114ca2a3c4378b0b1582144c43f8587047620ac02788dd007a1bac0ef822f173a216414287bb16c22d2c144884d0516212c5858ac102c628d45008a4914a2299418c8a8f0b9a2e244fe8b6d170629f454b8413001621bc289887f0b0e31ec60f810917ba31444e482b9141216645a08b5516d22dec5d38bc1114a28fc4b5842910220eb4237884684771d841138a0314122a2c55287bf171227f45b68a970b322d045aa823a845f1f9c63d8859050a1eec5a58b6105120a2c60f885717ba314451a8a010632002c425884d02c629245288a65151e21bc4e482b914122a2c55287bf10ea21fc11789c9057228243f388570c2a307c427826d10b20a145b087bb169628d450083190016212c4268163149229445328a8f10de2a2c55287bf10ea21fc144828b16162b045c489fd16da2e0c44880e105862c1408484130e9e07bc62188e9152e16645a08b5505de30c42148a4f10220eb41f1884700de0c92177c859050a31ec6288a4f083909b61368760845f1d6c1138647149e213c54b8b0b0b322b04117426d844e21641428b610f762d2c51a8a010632002c425884d02c629245288a65151e21bc4e482b914122a2c55287bf10ea21fc144828b16162b045c489fd16da2e0c4488c51152e16645a08b550475098e23780ed108d08ee63d8647149e1072113c76f1861088e425815f006604ea0efc8591056013c37588570c2a00f4111841307ea196c42c80e1109a0a2414581de84472164426884b02120a24145885704460b6c1d884410d1e2544427806f103d088e40887c50856213c5de885883bf213c237891282eb1c7c1b9827282cf216421483a91021024e42b81990f2e1c044f9404f8dd6307c42b803d1056216446e88271046213442581671766013c04987d90fa61f6c11d841706f6085448384390921024e41588dd007a1bac42b8c1f02ce2ecc02787bb16c22f746288a3514020c64005884b109a058c5248a5114ca2a3c4378c7b012617646188b4b0c8e05d416187ad13922b0415c8513141221fc54b85cd0b3208ba0bac6eb10ae213442580930bb2241c2098615007a1cf43b087930f5e191c42c81090b7210ac5a58c31082e102c63d882b183e059c5d98bdd18a2209c51a8a010632002c0b18a4914a22994547886f173a05d438f868d0a1a001c0468a0317162b045048513159505d65ce86eb109a024c483841310ae185401e884b0bb21cf43b0865b04da191c5a58c3118f620ac46e8c1f02ce2ecc02787bb16c22f74628885902c628d45008a4914a229944278175109a00f437581671056237442b8c1f1766013c049884f10b2212c4838583082618542ec873d0cb6038432381090b7210ac5a58c31082e102c63d87bb16c22f746288a3514020c640b18a4914a22994547800b0716077c4e482b914122a2c4868a771582057411141758efe0b7c46f866104e618e41138a030a0a17d448681748477212c16d877f0e6e216408485e111be215c30a823b04c60b6c3bf83911096216408488570116022434780ad177a213a131c9730a1a1c7c36589950466104c1ff8907129e10f4177873b0bae0384134826303de1ee44e88149053a041c34742ef90921e5c4888b6b096a133429b8bc30ce508ce42488570c2a196c3b0851512222dac26684c30a6e089c119839509f60dd41d9426789e6212211dc84b060a0b6c3bf884907221cdc42b861510b204243d7833b0da61434292808b01121a3c48385b908262f343b082ef0f26099c367868d0bf208ec279c91116d61334264433b8dde0cec37a8b1486872c245e3430590b20424212840b07fd08be5c48b410e25024e1d1882b11ba00f43758857183e059c5d9804f0c2a212c42688590212024c2148707075a0ffc20987610ede1da43b887e705be1dfc39b84f909a2041c149846f109d024e3758857007a20ac46e8c1f02ce2ecc027885918a230c442b864718f61eec5b08c1f109621345ee8a3514020c640058163149229445328a8f10de213c54b85cd13920ae4504859914f6125443f80930e25089e2b0898484472e2c187409396822434560404f9096213442c810917ba314451a8a010632002c0b18a4914a22994547886f085a25dc5f58b5d137616e41ff8c7b0586024c1c18b4b0746102c20b8b9d075a014402787e71862213c2e68b050c8e2c2c43a8ac113920ae45048acb178e2f2454983050686))) (q (q (ReplayFast.packedGroup 6 0x90c1a646018f96213a2b5ca1b11790da641a83ff0292213215ac43f08820ec41d7895100b21f2c4274175856a0ec41d78951073a215c21c8441087e0e8c0ba884b06d60da41c38373133a019c41b83b980de213a0bac8570c2a1fe405187b71462196c0ba805901c206cc102836910a10ad61d883af12a2110421f83b907620ebc149829b12a20e7442b86150ff210e4220843f07461aa435089b517d61a9c2868be50afa302c1c3837b0e6e0e44425893b1312134425d856b0cae196c27982b5057a102c2d9884e8ad7302c425858307fe2c8442643b98c020ec41d78293070e25441ce88570c2a0ee41b98387073a215c30a87f9132a167c1ce8857070e0dcc30a87f9132a0ec41d783a3109615ac42643b987721994425841312760ffc590884c8c030da442889fb040a07e21b4c35f06d2148c424459f90ae1edc26388828ad724ec1498951131213441c388570c2a0a1c424856b0452195c25d436986be0da44158bb6878b0f1452d8319140228d4519889d14b908a611486de813f027c42a422b8b3e08aa2f9cbc510ad01a600a80688bcb2e8c42b41e98d3607a220cc18113ed0cee20c833a8b7b10643a7441d883a21622c4c85b059e110a0bfc6370c760d7209cc17f0271018e03188548a6f20b442b426d882209b2178c5b505e1010e021884c890b1a4442641718e7e05c221ecbed10a100de34a8036881b1ebc42b43f9930e215a1decb2b10a90ed65978858874f1e3442a435790b61fac47885e686a3162442d4215842a1032128c7bd04a102061d08080869b14dc4244287850e25da18ac5e510a107de3538be883a31a6c42e41ab94da216a0d3c01d003205a20c8c023003e05a20a7c859109a0d6c144828b02a60a2c144835703220a2c14486d9029d064642d88ff08de1a3a0a9c851032225e20a7c28b051221340a78013035620ac0a981a70b5a17fa0d3c14f10a6054c356884d0c760d6c1ab834d1456069c42581a910aa03a4325820d125200cc48c83a3102e16220d5c61b10ad06a623887fb160e284a0d3c6ad053e213449b8a271056215408980e9121a01940d381f7073621220d3c5e30be6087447b8a85122e0c540e3415382a61fec2d6814f053e21344298937144e18ec1ab8351051628ac42a811301d220ac1a681ab034e0e6c42441a7909624a41d183f907622abc3f586ff090a069c10e88f3109206fc49c8a4a834f215442680250d22074426a81a703520bea0d5c5ad053e004c41584e312922eac47c41539766053c14f884d050a214c49b8a270c760d6c144828b14562e7c42a80e9002620ac3dd8b4b16c22a0430d886d074e01c4442884913920ae43a4843d06322a3c2e6886f10ea21fc2c381ab13920ae421e8849109a03a45a5885314920e6c4258a09125224cc0858b1117420ec45608b4113fa314463d83bd16aa054c5ec41ab852a138c28885dd00ce24341da884b0b7a20ac429863b029e0a7c2718a270a220a542ee80670be20d6c1ab8351109a28ac42a811301d20d34300802507f210942158027019e082410881ab0dd5180614f8a2710aa03a414a84e30a221774033893f153a135404d832a874f214c49b8a53150221b40a78013109a0a24145861b17660a1442989370c760d6c51588550b222e7c14f87bb16962d84524847f090631ec39e8849074e0e6c4258a3502c624cc50083c5158229445468c5114ca21bc2e68513171221fc4fe858716da22645c18a7d177e18045bd8b6916aa2d0454b8aec94a721240a7829f144e18ec1ab8351109a214c515885501d220ac52584e30a2224340328a5310960ed649483b51425294e5c785e294970c9c426811301d2214c1cd884b1252034c47483f503dd0e9e41584e3074d28ae41586a10e2217c442449378c4a28520a7c85306b618ec423884900de20ac3978523126e053c42a4a1f89aa0ca209cc06f029d00be1ed802f0271285e2fe87e8941b1a545674a07977e2dec30049ff90b216e444b8404919b233442549f38ab61d6a4e7c8570e7a1fec4aa49cd967a214a4d6c8f910b526ae39e8a6c8c03307c30049a18b4617824c2c803100e219a48cc91910a925c636c884e8c032ecc26089a90c0125ae0ab802515ad258e47c885a92b318ec3e9494987461a3c42d85b10bcd249631b88529233117c0c088ed90aa019417b82fb00ea0314018459990ae11b442b823d0b31234e4238a90881f0e7420748c78de6103a189c41714d1072618983150391139e34284e68b37092417b412b83aa056c080412781be11b453c8afe8157042442540798b5a1fec3f5402f805e01e2053c12b024e029a025c85506e6016c44a80ab05f6012c2cd489590aa0dcc02d82f684ab08d412a44d990aa117c16782f6897f213c0c084be837306042d981b88597092417e402582ae009416541319096083406f84d9112a04c2031c06310670ccc17d45a990a220ac2d68a1f0b5120c62d687fb0fcd20be52c8292905b15a43fd875e9043312461c8a29149a20662c88bd48fb704241ff47d988e2117c3f547d38f0e0ff23e6c4710ff611323e3c6290c4e0c923cec307178d0bc62bb82f08f0b1cf442b474f86762d0239ccbd303991c7e2d68a168e032ec414b46f5841a29aa377c5691291181625b829509c61812375c09714451a460ad80e502ad19ce12582988cc3016c055463981c2) (ReplayFast.packedGroup 6 0x2154161894480eb12dc03a409d8d321a7404e4237846e094a134c2690f15167e4ff89810b71132622c89c689631e643ad44af90aa018441943b791c2199a116c23f099208b414c43858ad211121b1c6b50d6e214449885a880972da45bd804b16ed000e539800286270edc42842a9872e204213cc67104f219e2137c3850625096e39b872f06c5084e23d84ae830b2d8c1d7835282a72c1440b85aa823f216442987b70e7a1fec2b486150ec6047c1be86a706e609bc3648515098a131c2d8891104c221342e082130bda27bc427411f8d42047c2f68851011a14341458289109a054c427411f909a096c0c2884f10a2047c10d891484df214c30a87b709ee1aec48884c70a29061612d86a110a20454046850d051206144f5425b90a61edc39e87fb0ad218543b1879501461a8435382df0d5224c412d826f12220424136822f0d0e12c212dc73d0d4e1aa449885ed0b5a213c424884d121a0c543e882df0ad217b43fd85ad09ee17042e2825b0b9609844a988530f6e18541288763055215a43db84ed109e2afc42c42a98dd2209c28387910ae21a3433582a90c762be22b5c85b0e7a2aba001c5c9109e000c57782968abf11c4236845b10aa1a844b1452d8056221a28cc4f70a3101f605f807d16360d32287c84d02ae21f40ac44fd8b3a2a6c0b444fb831221aa073c96b01ce0a5a279c76111aa1e1c3ed884a89e321541b989f889d71e1c3e2840288ef12dc2d04441858e179a21fc8470a190f7631d85e081fb1edc07e43cd8a4a0dcc286435b882218321acc42508562192100c685097507ee31b8852838f1da461841bf90a61c4414041ab859e1f320d4c9d1132504c65d38bc1114a28fc45788211151009e013885282432d3c0e340fd8dde215a03ac8170356236c3f1404b96f61a4c3458b74808f16445e84027804e21443218859008e1c2403a8849099e24bc52a804a80eb009c42888590242012e428808d10a207ec593884c808f1ab439480470c8603fc07e870b0a3a2122023c859004e0a6c0238289109a21440468153109d011e426802710a2023437e86430c4e1ca440b86ad022a157c42484cf129a18b443987e2804f190c415852b141a012c0138857109203fc07d80fd07362cd4425803b079a04c442640278352190c415852b141a215435689e70e7a205c38f806501fe03ec42c804b0c2e189c394829b01fa0834023818309e6213c07080d3094a009c42a81830402019407f80fb01fa13643e782490cb6197c5ac4027835611c427582f7004e0d6c4a8884901062cd426789ff0caa1f1433e40478a56279c1068643141a215403286170c4e1ca414d890b0fc60f745238a23008e1f8c0c0884e808f01d40238297004e0d6c04488490d1e2134267894d13fd06a6425839b109104be11e861a8097215441586ad0a56279c30b86430c4e1ca440b829b01fe03ec49881bf109a212c42c8109129a012c42c88170d5a0d6c04483590c5a0fec2dc88570d1e1f8c0d5818308e206a458384770525012e0978855074613c41d188550e3e0194325820d0066012c1d1871f041a060c42784eb0fda10fc48c404b92161f8c1ee868f088201d402544f190ae0e7427887e2825f204420888570e7a1c7c325820d025e13cc4b8828913fd13ce03281b312de117c3f644f1830616b410044eb841a215423881a9094a23b223bc08305ed111642589310b2910e640187930eb50ee642c84290752100a1b5c48306410da642c83ad0b7107ce10981f30a1d00263e1800886bb1cbc27d42bd8a462f9215ac85b07522b220aac4d102a9002639a800884cf213421489e084670e4420f4201841a266a0dcc47308ed036e42580db02b607ba0bac85b136a2982050c4f109fa177204ec44510b5023e0cf819d0a96212203bc45b0a5a216a027c3b108820ebc21f8951009e023c423404f80ee05d431b804e811f0ee440f404f80ee0ec41d78951073a215c3fc8441087e2a4412786cb00ce013c3e5884e809f01dc1d883af12a22a441ce88570c2a1fe421f824f070e26541ae873707460a4c02789bb011e212c49d802d1312134404987610e76104c15b40938ed61d9427c408f90ae185404e404f80ee0ec41d7895115220e7442b86150ff210fc1278387132a02741d1839d10ae1fe430a83a900ee0ec41d78951152210fc1278387132a024c0fb829306ba1cdc36586d3011e1034220884b06d624ec016851113121fbc26880a11046209c42486e30956158c1c0804f0bf2174c26440a190ae1fe43f78823104e07dc30a884d009e08cc10985d30b9e104c466826715cd02763db859f0a29023e047829b0d1e0ec41d78951088210fc3e5884e811f0a6c02c868e80ef0ec41d78951088210fc03b829b0d1e0164300407787620ebc4a8839d136a302c42582b50526211c49d802d131219941ce89b5181628d4500831900160ec41d78951056a211c4e482b909d62a3c43786990d4215f41c88a91173a14341bd884b052624ec4c4802d087e26ec1d488570d4e1aa42208c5116962f945ee8bb30c2a1fe460f84390746027405089b913b2023c5458aa50f7e21d41b4840b082609b4279813b01c20af45408b1100ee21340dc81cb14f6051454a89fd04022b042ad856a8ccb199435386a9073a215c30a87f9087211041d1841304da13cc0708a108ccb08341b4465784be)) (q (ReplayFast.packedGroup 6 0xe4420b8acd15ba114c3c987530196001c34641f990b22ebc071418981c6213c0c489b5109221645dc839b10a50626427885318162afc42c40e39096038c42c885318162afc42740e381c6214a08ec47316f9038e4da884b0d521a9c4e884c5031226d442c811d01c506264288931166a212208ec11d1096213c2378abf108e215c30a875681c726d435489d101c602541028189012207e2071c84b098a1aa4353884d01c624c427d40e381c6133c424455781c21b4a2a7c60710a513964ed854f13b113863e2842909c912661cb84e104d709ac24c451f8a0e219c3e0867a897f1f14305884c88af214c27c890703c21e1c28a42bd809e214a132c0ad0b462132048c8591092148c2928853012205840fb88550ada1d54548409181222124291852510a60b6c28d851f096e0a7c2bb826510961bc44b98855009e09b449e40919092148c292885305b60af4426851b0aae03c43bb816d053e2acc427877510aa013c25f8abf08de145c22b84530122211c1ac89ff10951dde42485230a4a214c0b081f710aa15b43aa8a908eeb0b6c548894b00b51d56145885506e60b6c4a0845f00ca0bec1858309031a1a3c51c45579092148c29288530eaa149414f86f1109216d429285230a36147c25b884d05b60af4427855701c205b4429857d12e614341c8885506fa0dec3a9475582c207dc42a856d152207dc42a837305b61bc44a0845f00ca0ec451c830905f51d4e02782db157e145c048845310960124084873f94ee160c0f746f185b6211c4a08789103d1b2e42a832f1449071e61881c70ee219ea017c3d9005d1b0641e8a6e8ba7174c01e454988e21fe42a4844e87b3031c1ec45e3843a086c2f145718d420b92147c28f0ae11ae64058b228cd3185442946618a4620ac1ae465f871e15b2309cbb31351182e20881091021134e2fa82c8808f2e7c42a883d008d11ee42b87fb0e7a273c14c88e11431106e4a8866084e31cfc305827111bd0f9632f867087c3058c4264379907e2dea139c95b04e50b7631b86b502e10aa621482a8830f005c007801310b61a3c365413996f62c4c57e877881230e6c605829480b70a24423895100b61f2a035c4eb0ec101a640b883080bb2ecc250841b14790016426806900260174002884880bb21440488186800b0174002863b050a214c25a81390eea1ebc42684bb099a247c14c88e50c1e18cc16e863b119e1ae4360835108f62504461405d80d2004c1458855094a001431d828510a612d43d784bb1092133448f829911ca01741b988550a8e0cd4319824900d50d2e02d89f485bb212c084880080d7215402e84d280d3211c427800501022132002c63b050a214c25a884d0eea12ec144828b00d20b7431d828510a612d425d87af0eea01a40358627000a19ea16eca630b460b7442984eb06f20a64266884885bb247c42441398ef61e0433d400589a200142668848800b0b74429875b08e2215c42684b50532184c002837910aa1edc425810909d60f94465884f00c60d2c09c406b80d2215c31d828510a612d43ba87af109a12ec26882dd1092133448f829911ca00141bc86690f6e212c08484eb07c60f841f2806b119519a630886330de20cd442a40698c760a1442984b5097601a4266884880d30a6442b88530cd212d4145884d0852214c31d82850eea215c3088af308262bc442581090806298c00284bb09a20f94465815f07c20a2c034406b80d60c92334c63b050a214c25a87af09761d543a986690cda07841be82990c3e18cc360885500ca1ddc42a83a9128217ea3bbc85b066a0b0c54247758eee1dd433d47b590b204241dc47af8ee21da433d44918f2e27ca1b8cc1f184a1ed2107c46b041e0dc424847a9821225a23d3c8570ff210320acc84d02b22f3c0ab478d896e216a162c2890589199e42b8561124503fe42580ff01f61edc262844483b7076c42745fb858e199a152c7c30bf620a4152478b89f62142253c109094e104439e88568ecb17345c440cb8cea219420180cb03dd1d5e35082df011a0d7c429837d098a1edc28a42038dca080a151c4d1054613e23a7c42914c609741f3450f8a1e213239ac85715e61844429471f8e7a1c7a396c373049d1c2643b887b15fa2db2282ca030a091bf64fe887f16da161c44543b790ae18443ca860086570edc3fe40c5908e1dfa04cc099018a0caa377ca5114c9180630088568dd7060442746e38e7a1682097c855025e232236fc7fb0e7a1992369c75710ad02a604b84d5041602e405446cb90b623f425446bb95462ae234ec7a70f52219a34dcb610f762e42349c8570bd61792348c2df058e2baa27ec5a509f91a2e49889828d0f1a3c5d5467d8586287a247ca810bea123a2e4c853169627f42e4453b8bf214ea335cb9f1766214c5a587bb16aa2e0c5b48a7d140d172660f8b610f762db443f85c8851f0a3c2a08b6a827f04fc424466788f628da332cb0508fe1faa287c0e502b6143a074c0e911c6048c0ab42018952216a0e7c38b0651039e2668200806b213c0778025039e2fd401a80e68cbf088433d442790b2109c14285b88cab193c222464381d224a2316ca33025a28d2300c76111ae1d722eec3a30b41172e21185f50e5917265c18ba489af075426b45b1871e203a21bcb05086d16ae3e284028427116410945a988b20b1c23f844e84a7) (ReplayFast.packedGroup 6 0x152a094c187075e2382092c855059e1344427865d08fe1f3c09288f911862eac42a412590aa212c4548589074609d2091c28510421ee415740cf86e616e44088289024a048c09480cf05ad230e1d783b111c11ed609482d689b3104c1dc40cd90b21364066884b109e11f446180a2819b21641d4842909a21ed44ff81090816105c144884f08fa03bc16d814f1366132c09180eb12a2211c5f2806f019a243a26cc85510b20ea42fd427590aa0dcc42587b70ad2196c03284d88497202c30a895b0e221a54125895d04e923e614581069003272415c459d909628cc2ce880091ef216c40b8ac291e721640558a1c8e832174389466790ae1d04333405d96aa2f545b48a4d16f60172478c85b0e7a142c03448ef86e6254414282ae89c304e45d3415194a21c8a078c4d101e20542135c60b097e12dc13584e08cf71f14216867a833b06640ce895491db16b442d485d952e217442748e78e92275c5a948e581a6033a13fc4730e3e238c0b18a330e9209fa37ec71f09f62e2437e45ff8b5a20ac2ff48e396a609fa470c9510b021a3a207c285081d237e54f883e91b7104c20888cf04e2215a410c2851041235e5bd87a8919f215c30a8bf68b371804238859a90e72ed443947fd96aa1ff2466c4cf05c521765a9885c91932d4c5a848bd812e27d23fec7770ff9015616180549153215c3db885506e615a43fd80650da6136612484d8914f216412783a1120d1a96560883e831f21641ce85a9111501563d686a500aa063c42348a5858a168a44ec84707f516a64a585a8912f21545a98749034e06444ec846d00712246354814a826321545cf8130911721641ce89bc910b0b7c385882b05b6216a441c5670eb501e642d873d00f121162b98c510e411fa642d80790fd21adc422487d98fa024463d46358c6a1c6243dc84b052624ec23447bd8f7a216a1b3c2db06cd1fbe37480cb0fdd21de4278a970bea1f22439c9df0f5d21ae2fa8bf290bb2a7c41fc5f515b1011e02381cc906f0464426483387461682418c6e717662eea416c065131d036e425841101b5208642c842d13fd207e22c844c83cf083406f84110212079a264c84b10aa104406d84c88f971f2c42a47758a4a0d7a3acc00f11fa033a000c00110ae2afc427400180021d2c312814d019606a4429400180022152360cb570eb10006360884f17560ec400089510ee901ae25f806a8d83189450a88528867104421940478d82011a40cc02b050e212a407c42915891c6630487188237046c426480197362d223fecb970f5e1fb657e8b688fc70e7423f8998864f11fc16d83268327064c32e47dd90b2211c2f047db90b6060413745a78b4e299c52485048fa329245cd47cf88e21fec22446418f2e244425584f70c81184642b861115e11f36164816916911f2e1b988c88e4729944eb82b88cfb16144d7897c84af0e3c00e82570cf91c56391870f0e1507fe5a489d70e29041608281fe8d9b11b454145b182be056c2d8433d8f6e262a19bc8cb066e0cf402444c5974e1312320c85510161b3207dc0fb0c82229a1c2c84b0f6e0e123dfc73d07462b22399c73d056a216238fc7530b99131660f8b9f10aa2e5c59688a1008e28fc5e08819039a29345bf4385898a0e12336c6150e2219b2357c7290d5e1b721efca9516910a363e983df15c500e642a82c313f2251401c829684ff213c54b85f5153e2ad213ec733052909ee413827f04fa09ec146856f0e3d1ef65b1826e85d71a8442d845b05d50ae615c8a6714922e6a3dcc0890d1d0f863a48b5307c228ca23cc86d08f113ee3a7875310de173427d411188e604423d7cb8514f91ea65c28ad08f132e14448477997062b42384ca430e111dde5218b6e8ecb27f43844757956e2d021e2c3c515191d561e28a8e80170f14005431986322a323a9c319151d1d3e18c800a8b8727a42e1471593d21c523a4c9e91515169e50185a68ccb280c3a442b98572169a074c0e91099172e3db866480b70b0c02d433b802a1d3a01ac035109901f619d85ca80f701ec03e44998746126220dc015083501d603a885a88ef11dc42d41a982da06a20c2c18510b50fde19d83f683d318dc0f446b98d722152305c60b10b112463a0849085530aa442c46f18f522162371c9ab10b512a6254885a86570cac42946438dc6216a26bc4d7109d01e603c885a84270b1c10945ef901217ba137c8e710b503f607e88568423084413744398872215a20cc83110b50e661cc84188a7f14fc42442a38f8a0a8a0bec17d0c8507ce29281f282e318d40b846658ad2244430a880b0ec5181e31b89e4870b212c2f6838488f321bc23c44fb97122b4a23cc76515a511ce15c874884db213c54b85f50d7508161e28a8100162a3443741f988e2116c1a8418988f216ca055c02b0155038e39e86648197212410289b503f2062407187dd0d4223bc35486a705be2164136884d0212214c02783fd1282032c42742bd809207ba136c4cf10b2225c13684170f0e104442989d1109a215c429861512b610343b080e110b20af44298859009e2504065884e857b1e4c027800901221dfc056873707160e443dc823f0bf2213c34687528197190c0654205909e0a7c0fc818901c61f7435088ef0d521a9c16f884d0197216455f8857021200242378669108e0af40628853081a0ff43e985170716))))) (q (q (q (ReplayFast.packedGroup 6 0x28744108ae310a62d2c028882110b60a14253842d0b5a20ac02985dd0dbe21542d884ca80a32f744db838305b20b0c4e4805106d22c2c42a8b9d0a5a2b045278a350e6a27c40ce84fb152e152c16a827f10ba1d943fe8b550b0e2cec4e68a49069d00160b184d1109e2124000885b0ff631ec4dc86650e9e2d8426684cf14922944130875300fa2f7400282df009630c4323873d10b231440508855173e0dcc2c8805513922b040548c1f10a62d2c3dd8155146a1edc053861113e217d410888e906620cb42a584cb085e0d642bd88e704320c3c0788389176505565cf86650e9e1d4c4378b4b0a262d8442987bb10fe161c60f885b0e7a191c61887fb18f614145a9816f1712172456f8bb3172e23c4098856109222dec3ad8b690f2a2d542a585bc8153213c42c84d111f208bc31740a190b61cf4332874f14922944130875310de058c3fd85ad023e293c3348a350a0a2d4c0b780a110b223e4117862e8143286431888530f76307c0b18b531766314442c864718622f745b08c7b152e238c54f849510fe17243898b9d00aa1a92025c00110b6001416f807d17ba1994268884f109229245288261099e13345b081630ff616b463d873d0012216462882d70852137455089c910a62d2c0aa84cb043a2b043dd815f161e012c42c885b0d4e1aa446781df0519012e42a837311d2012c41180a7146a028436d88f10d661ac42b0875b0f221e4c3b98911130626fc2ed853e809726e4332874f14922944130875310de2d2c28988530f7621fc5cf858710b61cf40b187fb18f601e454b871f0ede2e243ad8adf0ace15a40f28a350b7a108c1a78b5500961312053c85500ca0b2c07e40a1983e19943a7875310de144c43f8b9f0b0e2ecc44c8a3f0a0a2d4c0b78b8915be2e5c5df8bd5149a28a41b881cd0c262dec5b4885d16a9001603e89b90cca134442788491492294413084cd16c2058c000885b0b5a31ec42c88f9014e209c41180a909a2000442c88f910922344267885b0ff616b416b88530e7a05c420c876f0eb6159c2b0829502c20a740508a63000a1762054c73d08321c7c40b880d033e191c42c81a110a602a405141a1902e19945248a5104c21c7c6188c5110b22f743a7875310de058c51a850511c612544298b4b007a1d942ea8ac110ba1c4c60f822f0c5d067e42a805513922b0427d8b89033e2174282857b146a276c047824d13a617b4297853112221f043d885390afe0aac429419f90b221545cf8c5117ba1c245da8587028e09ec117862e828f2e5c59b87fc815308bc31740a7800215aa03ec4d1109e212446884cf099a000442d87fb0b5a20ac0a785230fd20e1435086b50d6e138c42a829f0ac20dcc03e800110b620ac1c286a110aa0dcc2688107109e16b442c842909ba132c10e82170e0e1ed4462407d90b201f42f685e300ca24c42468935014d01f642d85ad109220ac0a783850e061f5435088550cca292452882610e3e2a5c25c89c90b221ab43a7875310de2d840b18c7b146a1414471849500fa1f1405481a1033e247c42940a98e0620ac42c842b137219945248a5104c2058c51a850516a62a7c0a785ad10921a8442a830518a2204c4e48591173e1ab45d986f905be041c2918b6110a62d2c0f0876515be161c44c80a910a6087410d8147042e23ac35285070cd60cac44640a9903a02a423d834b0cd501f66288b9f1766058c63d885b13720fec5718a2f1696023c3b28adf00fa161c44c866a8697023c03e40a990aa08bc10a8951052602a41a5432b80760caa1c2c85b0ff616b44d640a7814e03c2172cb010c190b5e42c8429072e182a000c0010302213a13dcc1f176616445c04271824a153a130cc010b4d08862dc8ae307f60e8c1db41f58cda214a0f1c54f1075078638b85ee82a708840f0866280972d2c4e6804b05922d840f18431008500060008852825306440f241258a0a2d2426940cf83ea07842cb40cd905610f2000c00110b102763b3875a8003000426688488003213c09280cd09a204a44478001024a213c04e80cd024a213c094888f09a223e406781290212049442788490cba0b3c13886151016133c0e888cd0bca0a7c0a983af00b61cb20a9c05b0fa5033e16b839d074a054c25f88490c4e185426781d112361e3c32080cb05c9027642580a3073a027432e80a2813b02740e88848813b212c2b485ed01fe028c48d85cb013a0ef2000cbb31092133c1eb8a49109223e400082db019e0ebc1d8805b0e59033e32e80a311f2042425480cb1562033c2654001800203543f14001973a19943a78a5102c629943a9886f128e2b040848bdd0c2a202c0518a350a0a2d4c0b78b89092a00041d1804f143231f43188c510b91000616d8615101612a42d780cb01221cf400087a704f601ac27b84ef0d2e1b3c14a871d04c21bb42b0838487af212c55f80a2870b17a42e0406b9432244425a895500d6256454c42d7909209c431386151016133c0e888cd123617942b084910cce10343d984390956244427b84ff0d92192432986770f8626fc34685c50a3104a6427812510161a7c09485eb05ae049415e884e85af212c1c280a312360e742e5857112ad0af623f84d110920b6c47c8661088611bc347412989a21974051884b08fe212447c86610252162213ac3d7057906762d38a65146a04443db8611033a) (q (ReplayFast.packedGroup 6 0x1cbc31b850700ba12ea021c84b0822042406d8855085a05cc02182970df61b2c1c9838d08c6119c13a41e790b2010442488531096215c14e810901b6079c42a806509e1033e42a884b0212036c1b982c31346175c06740fb90aa212c2088109058e1164365837301f6240c43c8134853b148c415835c85032c04154425f9696214c5b087bb1731076e4ed89d9016e02f40ed424390320e0c4dd42218586109c1c7828505de270a0fec72f01cd07d642b80ef00220cec3df84b082f32d845aa8b69173a1d943fe858702f22dec45b4041909e214c02081f5109e216c23f8859073a13a20fac0a3138221520f0cbb30d36077438641c790b6252c57d404190b20ad402041558c9a194c30040fb909604245f184c88083010414e885480df20940f0404185a6215c4058647183e30c451a8a0110b2212c0848c7d10b62b044298b4b0c2a01045ee888f05b62d843dd884f08fe061c02880fb0c761dfc62883050722272415c835307460ebc50c824f0b760dec5ce806f17661bf45e381c70616013207dc18710b611fc44782db10ae214c30a880b01f6061c237884681f71dfc39b84bb06a60e8c1d78a19049e16ec25a838709ee195c35c406f8dd6216a020c2d310ae214c30a880b1092216442581090e22213c0fe872f0c6e0104037814f109d01be07d83a3081a2864037822081f7214c38886370a461cbc442885b08fe0d4a037c4f7104a20a438885230e0a1b54376825f048614ea020c8530e2207f431b88490a461cbc44282d310ae213c30a880b10b2212c084885b030e053c07d83a3075e28644a8822103ea1f141f98041020e00b40a48134808321641d7863708fe1c4442b861510161a3c47e806f0b020af4020815483eb21641d188570d3e214c388872f0a4618dc38586a3029e078430a880b15c613cc0fa82810bca1a040d688ac81f7215c34f87110e5e148c31b870b0d46053c442885b08fe185440588590212113422189070fa602b42c183f90da6179448f8561053603ec0d684f711fa18a4118865705e61ae2110c85304421f1448f41fd90b6213c23f88530e220b4c42b8615101621644258109085a0c3c31d863d0c7e2b8c467869309ea1a8c0fe82c716b50c3e42d884f10a61c44169884b05b60e3c42c842d10ae214c30a880b021220641428821024608843478373008201bc193422190ae214c30a880b15c608841fc867285a72164425841110b60e74117890705161ef2165c2b913721d220ceca3f033a22dc5bd42618cca2944130857b11ce237a155c2c3071e175c28786fa853b270442741dd9766077213fc38f050e0c8213dc71511d6219a12bc3d303dd077626081dd177d08465d988a311322efc2c88b9d0ff907763bc87ed0f51076e1208b70838f2e2c0ee8a1a83431bdc37e419f963a04fa0cecc3117662e9c2608bbb149a28a451e8967039a31046218bd10f460fc450d419997662e9c2608b6482f32ecc5df88a3147e2e742c98854828f2d845da814682e701b4199888082b70dcc16185b102be056c21b84af019d05c616d82df029505563e3855482370b4c22040f196ae2da41bc40cf84ae0a5a043caad03b62aaa03ec173033229fa02ec00110b616b4028807d05be2164089811b0212045442585ed023e021c02e8849062a1f5c42980a710aa02a618680a8814f21541b9806513ea029a054c56d0112031202ec00110b601f402888590212212c08f8855010e0dcc5ee89b90cca1d3c51985a70ea621bc5cf811515820b7c63d8bb30b2226ec5b08849139223445248c510a0a214c3dd8b4b0a2621fc2c38899109e191c02e86470212046c42585ed0ad21edc2ca87bb022a31442d683150fae2d8408f88550b222e7c51985a715821fec33280a1183e1d6c07e86fd0c9e19140e3405d98622a5c38f86fd1712017460f40a190aa11bc45240878212046c425885b022a0334424407d8002014c000805100fa2f7442c81090236212c2f680cf137228cc2d38115158204640898c5110b631ec3328bb3070626ec5b080870002216402881090236212c2f680cf0ad2216c3fd85ad1092133c39e84190ede1e0c429817100aa1d6c4c18855053a2292043c73d0832213c54b871f09f621245c484cf1492141442987bb00aa21fc42a8b9f06e616442c389c911322d2c2e4805d95be225c5cb8a9f177e20fc02e407d90b2216c3fd85ad1056021c2f3836f0e8e289a034c3c3077e2252029c85b0e7a01a2028c00110b60014425885900a60e3c015828510aa05e416189c3137614941b1805080a70004002884b10b226e451985a709a2213c424885b099a133c5248c5100a60b7c08f885506e616444e480a117ba01f439e80a910a61edc4e780a705420cbc486816915820552054c85500ca0dcc16f8b01076a229c145862e80fb047c42a806506e60b7c2f688490b5a137421482e5043e132c429807d0e8a1f5c3a381610c05028642d88490a4624341b14053909221642b4885b0ff616b4028805310b616b444d805510a5014e39e841900a6215403282c306e62c041da88a7051618ba029c8530f6e05c44e780530eb501f642a8065014e03f40b2824908d60bd202ac73d0ad21fec2d681f70b960cf4029c8410eda1a2a028c85b10560e12002c4d1109e2124000885b0ff616b463d89b90cca058c002828710b20a1421684a718a2) (ReplayFast.packedGroup 6 0x2e2412f8bbf17aa10d4001804310aa16445d98b9f10a601443dd8b6115822d2c00280410b5a2124524800b109e27242398a510e461d54437851310fe161c44c8c210b9a2e2412f8bbf152e2164475885706e600246288c31015e0d8c397863708c226e438a82530936024c55f8856812731ec4d681990fe61a6c28f8b550c3e2774130400397ba29345148c391176015463d8003019e28ca047c85506e60b0c23780811362211c11e872c80ab21541b982c3073a116432e85a9032a0d9c2dd88fb047a0c1c17c4051808621544248041000a216421680550e7a014202ac8590086215402a885680a301441618373050a26ec15780cd10560d8c04580890b3e1a3c557405585060b0c50e811311dd01462918172808700144298849008221643ff802b04a20e6c0218c210ad21cf408f833d0f221e4c02e805110a6001442c884f157e028a028c41900aa024c263868510d1010e42c884f10a600140518043157e31ea021c8490082214c0028859005619845ee8043173a2d843dd8ac1169629244e4847314a21c8c42780a318a2014406a8b9b011d035651980cf845e1044084846f0102083406f862f108e00b447c83fb017b052409e408f811e069c42e408f8146280404785a50a0a2172047cc3117661c6c0d0405180162d2c3aa85cd10de2e2443a808e80870014020884910b2213c429866101460b0c1b980431466104411788a7051618ba021c5911766214c002885900561eec5b08ac1008221244278661139211cc5248a510e4613ec43f8b4b0e3e2e2456f8be111320dcc1618bdd152e028c6288b9b0086001442c884f10a62afc051404398f6010c42e846f010211b40d38191108e093c11e881a80872d845a58adf10a6028c6188b550e2607846208c430a9e0fbc1f887a30f42079427e89b9069d00e60fb80a306262afc4484005808621640028855058626ec4e48a3517662b044278c51017a191c02882b914022d2c6188c1f17ba16445cf8b6110a61eec37e803918f503065ee88550b222e7c16189bb16a605bc5c485c918f600e62378bab075e0ec44a888d2800b00e442980410ba6214c02080bd00a21cf43fd80391046209c42c884b0212212401e85e90b9e00140cf85bf0eb5014642c884b109e08bc02840bd90b2212c4278857045e0142047cb6116962d545b488530f7621fc2c38bb304be08445df819c80a3212c08484690c5d00e6618808f0c8e00e460f804317ba014442a859117662e7c5608b4b146a28043a783230ea621bc2898853017a1eec5b0887f0b0e226451f88af1392212c0b1871f1712097c5df8bd5149a28a461c8c49018221745aa869b135207346128c35188a1d0c29984150ae6314439040c194922e6a05fc3b10eb102f6021885900a2215416189ba8073010c42c805110aa0dcc4e48591173e023c5608b4b146a28043a783230ea621bc2898bdd109604240b188531862213c5d980db019e05e45b08c7b116e21fc38f8c510b0e2e2444c825f177e2f5452684a10cfa07344d4869b16aa21744dc82d513b6276406080bf017a00e41df846308ce0d643054051811e191c5608b4b146a28043a783230ea621bc289804317ba212c0b18c310e3e2e243b280d5183e048c028887d18a229240ad40518082214c091808f0c2a1cf406a87a7183e2b045a58a3514021d3c2d6884906461d4c43785130e3e2e243b287fb0fde204c40680430c8e2f7442c884b0212058c61888eb0d1a17bc28388670e4e31440288c7b0e262174524850480a31854020873d10b2013c0288093097625643004123808605c44dd885881ab21644298043031e03540f38c510f762b045a58a3514021d3c191875310de144c38f8b890eca2d8456f8be118f62f74425816318622ecc524812310ba2d54108869b03ba2934250867d039a1d442a78bd117762e9c5ce89c903b5079e1a2833f0765076e42c884b0212036c54b884f02c628d456089b903b60d3a0c7c859109e0a1440c841d073e18ba091ca350a09023e5608b4b146a28043a783230ea621bc289804317ba2164618884f1766215c610812310aa2e7c2c882c306e6268c4e488b7019e2d8443f8587113228fc0bc8c7b18a22a5c38f8b8904be2efc5ea8a4d145230e445d80039696214c6188ac1176619f411d81cd189226a46208c4312121a6c1f787a1011e2d5400182cb147505e642a884b0212063a0b9c5250cbd056e282874082472b0451a8a010646214c02188570246035438f8b8918a231ec4258c2116961d3c3a9886f0a262f740b18c311492056c42b88591096042442784690b3218ba0adc1790a0a217206ac17110b2212c2088109109e010423f80cb009e035422a888b0c1608bc4a5842b179a2544228844f17ca012412b412390b2213c42b8285103210741cf862e80872164425810910a6212402085ad1056148c47581e700de010c004872f0c6e056c0f388531096010c091415b81ce01043fd805109761a0433f86830a0e12f4456847b0ade195c156412390b210b402087fb0b5a1cf441588490a460a7442a811b109e038c037810902b6048c2b580790dfe204c15584cb043a086410f84d1042e24e409f88810eb60cb419886750c71048e1b9828702462162021c04103ce1fec2d6873d1056216442488530a4623ac14e88550236213c071806f01f601e425c88130086))) (q (ReplayFast.packedGroup 6 0x2124028862700aa1f14000810915c621541b983a3075e0ec416780cd0e5a01bc40a80430c020924416405b90b631ec02985ff05be2f743d6835f15820bbc5c48c3110ba097c5aa869b02610146020800310aa0004427805d007b2124398863b10a6039c31383a300aa12ec13c87c30d0219fc02888530c7612ec340884901ce0a24145837307460ec44a5868f12a20aec038834d007a029c424403d814200f42a2841a80a3216c2d687fb102e11ec1ab84ff0cae208c1a684bd051e26344df404190aa0dcc000884f00060104028839d073e0e842ba805312a217fc16f835e80a3010442580010006214c02e804b90920e6c3db85690c4e0e8c02a804b1092189c3db856910aa0dcc1d183af07620b3c066872d00de2054021806500a1012e42d88f10a6e1d9c178404390921cc43cb80431159010642a80010516010437982d100d10106000884f0006017442588530f6e212439885690c7617b41d184bb008221541d8894b00b5010642d805301fa1c643598654800321244278853008201e441086150006074440581090e62189c0008699102e1cf4067820300d6039c4ac85f28003000c313810910b6012c0008055015a0a2c14484ad11fd01e602088210082042442988490006189c06a80030c4e030439e88170ff616b40208853109218ec38c80790006212439888530c76189c06087fb10aa0104084884f000202444a58055129a12ec30584eb0b5619fc4f8822d043a03a402d407980f2208c06780db02c2176c02e85611482027402a40db800621243988627102e017442480e700121cf43fd84bb04f21a0425e803d115a08fc32b85f907810356056805d00a9033e0018627097e017402a40c18182208402040cd8a461dd2060c85b109e0104000810910a62124001862700aa02b44a58200814f153420d40558e6213e2020c8531092000c42585ed0ad203fc020880b03a200ac398891b0c4e0cf413e855d00ba1d9c27c404190a6212c2f6856901fe1edc424884f000621541b980a700821fec39e80650182215442780a70082000c2ff8054818323c4029814102da15dc26d82df088a017458089070c760a1422387670efa1d8c32780c0814f2154429884b0bda15a407f8003014e21541b98853109615a43db884f03560b3c36982491059029e42d88f100a61cf42ff829f05be02a405340c18e6219e2034c0690de5028640288090a3d024e5aa869b174d01462cd875e809706544724043909209dc34484ff0699010642d82cf103d00f642b8911110612d201cc7870805000e42c8003109e086c08a8914806b212c0ae820b0275001610f82328007214c021803d0ad2010439e87fb0006213c01c8041006a20ac01e80430ad21fec427800309062164002804b014207d4181404b90b201044278003008600f401a882b000a0dcc16180650ad21cf43fd848305ca03f40fa824905ea068c0d780eb04c61cb201cc8550146047c19e876f08320b6c1cc40058ad21cf43fd80a3023e0cf40028050806b00f402088490bda010c2b4804b01fe1edc39e87fb10b2000c214884f0b5a10f408b857700722154032811b06e6029c197828101fa1d6c29082490ede146c17a80790bc610ec01a40518ede1062025c043007a1edc2b480410e7a1fec42c80030852213c08488490096209c411835b014603f43ad8855049218243b9806505860dcc17e848d065a23a4198816104ce132c10e8219043e134409f867504b60bbc408404b821216b402580910772178c096826680971cf403c876f05ae14da01ec03d10aa0b0c0258859008220ac4258003109e01441d683ab03be1cb2028c84b10b2000c42781df0bb1012e424803d10aa0dcc16188591096042402180030442214c025805110b2000c425884f03be1762028c3a905de01e412d87810ef613e2025c8590212012c001403d80a2212c020809310a600f442c80410006010c424842910a6208c415866902121cf43fd85e90ba2017406683ad048607dc060873b0c02199c27987870c76211c1ba8b86819b0424214881110421e1c30080c18ee21da458e84f88127212c42c80430cd2014408480410e7a1fec4278003090610a42d687ef0ede1e043bd873b0c0215843c388491022059c1d683ab07c605d413f829b099e0dac39b84f910a5014642582d70005010e001885910ae0e5c42780ef090610a4049811302320e0c021840500a218ba049c42907f60a24145862e80a30cec1e389008087216408c8857109e0a243174005858a0dcc16183970b52084c0ca824e8007214c00280030f6e01042b487fb10920e6c0218855109e2164161837300a2148c28d83cd051611bc0978847053e1482028c04310aa000c16180410e7a214c00280a7065e212419a800b13ba213c4e484730e9e0ccc0b485690ff600246288b4b158221645d98a4914a21c8c3aa886f0a2601440218855109e0014020800305861cf41b9806510b22c04047882b06c6053c49e839d155d01463ad87910f2601442d6882b015e0d8c31b827a80a303044dc857a8017187c33f83768007010c424884f10b2215c0018523011d000e02088570086213c42c80031056023a001c04310aa16445d98b9f10a601443dd8b6115822d2c524800b109e27242398a510e461d54437851310fe161c44c885706e60b0c4d18c2118a230c442c8a970b9a) (q (ReplayFast.packedGroup 6 0x2d0a110c859121a213a07ecad5106203f210fc2b912c1085e2bd80be825327245198b9b0b3a02fe4e48849169204a405f420f973a085a0d1cb61176a068a0b8c7fd035628fc45780ab082a029c0e8820f15e904865268b190241044607f821f022230c41f4817082432eec4f684a1043d04460888120843f2e4c45a80ab0842029c0e881e5042a267a090c0ab03a2048210dca4d04332bd40e8421792fe036c0918486842b191c6104201919220fc1ef875682f320f40b6817881c725fc0b686e70401014e42780e509ae014c0c180e2841f29344bf80db0246083a06aca97109e17d406a41a396c2068c0d48213966e26920d7c6c109c106860d08abb035d03c65b080f084230fa4618899e841f1b042708bba833b067459b819e84172c6459b84e084032e7c58c41ff8b2206820facc4503c1079e1fb862116ae0ac2001c665000621320a8c84d08e60542054cc4b0151028662580a083cb312c5fe41e198961d0a0eecc490151076e62480a083a331245fe41cd984e30d20e3cb570eed028e62880a28157314405541b598a2217a074cbe101d106be3c480e88357161c07441a997c222620d1c789113106863c488a0827304e43d4419f82722ea20cecb7b175106661d183fc832f0f9431d8456830f061c42b413f827e216a05fc1ff1099010e00b80be80830104524857b07c2010c426411f892a047a0cacb8908f2047a021cb5113ae010a0c9c63504b10106020884c831f2ecc2c8897e830f18543fc84f282f3164424f412b81ca04aa0bbc85b102e1cf43fc869906a105d6040889c82e72ecc2c889a682e3191c42b416f930a1b220b6c59115a904ae06c812a82cf06d417d8bfb05ed056e5408865039605dc3e44155805628d20a6c019109e008449388931651052e1a28168800b10ac0024141899a139a09fc39d0899021e0438ad880c72154161846d00c6094c14b412f977622dc58c412d8de20a1442c412395020d1419f80870f99045642c885b04de250444540f181e22e9a07dc647020902be5ce825e811f09044d84075861a0bea034caf516aa29345b48b1915a901561c08298800704b42d3400180d2000c02a86950002216c415814a8003000442b8859157e213a034c0550002215c001807510b201a41ce88ec80eb01d4425885500aa000442b80030e52189c42c81090822023c42482a5015e20ac35685ad0be220444298215084a10ac33d870f0d06045407d8858822b258c2fe8065000e0b0c45e40af8002215c42a88590aea213a047c63710a501d642c8075109217b404785ad00aa20ac08a8001143a215a03ac003011e205c02a88490a4616b4356882b10aa000442b83730c4e009c42780af11d6064c03a85010d5e0b0c09140af8006000402a808f10a6212429186ad1056181c38780af0c6e009c313872b10aa0dcc00488170b5a215c28f82910fe604bc50582cf0a02048c357412f8d5a02bc38a8503142d04b64eb86ee80fb2eec03e8b1880830ae44eb8040811f000442b885510b215d442740558002215c00188591092023c0e8812d10960b5c208812f0b5a205c34c87ff03da23cc483860b10a618ec3e28627161a0154101826b12e904be42c812d109604240008857109e216c0e3888a825b2124001808f03a2216400088570c4e04bc0a085ad025a214c25b81f711ee2b6c09f4141825e0b6c42d413f87360b9c17488590e6217b40e882e312620a7c256884712a20fec28482a3123904be0018859011e21240e8884f0002215c09785ad025a12dc55f88f6825f000c42c808f0056189c2f6884903a2213c000885710b60e7422688530402061c0e381970efe241c18d8787079208c4417824f04ca25442d1839500aa13440978028826308f4180412f8076137c498891c811f000442c884f011e215a096c39b10a5048e03283350a8d04860538420822f22d408283e9186103fe61280fe822b045408b8314823f2d8443f8b370ec9024e4298b4b0125046e5e884968227210c62341118b0a22c2082ca29116103fe5148c3a81fb2f045eb40e9977e228a06dcbbf17ad03563a78870819f21b443840cd8e9e21ba060c86d10dd02ae63d88be815331ec43140a798f62182051cc7d117d028663e8862813b31f44304091917202a203cc9a110b10016240800480df208442c406b8866215a034c39d10650176416885480b705340d440538242213a028c10510a1010e02185c28097105c10740438b4e1d22000c00110b101060888a64807b161c45040018006010402580030002010402183a3007a19a44058285085a02ac4298ae30cb6158442481d1111e1864125404b90b616b45274043873a216c2d68a4e807b0104001803d10b616b4527403d8006212402081d10002213c02e86270086042402583a3101619a450c862710921cc431d803d0ce212ec42987c30d0a1a0425a84ab09ee13fc35c834d0e3a0a3c0aa404b90a601544a788db053611bc34740438082212c05188528083000c0218041050a012c00083af07622154167804311de0102025c85b00a617fc16f89b6808721541b98001109e000c1ce83bb073e15d402985ff05be01a414588a6808301744e484730e9e01040b1800310a629245288a650ea621bc3dd8051183e2d84323885506e62e7c000804b18a228d45cd8b4b16a605bc43a887f0b0e016c42980410006) (ReplayFast.packedGroup 6 0x241a038c6c700e2026c0e74071800a000410681090376214c0e9839b01d101be01b802106e6000400a884f00ca083402186ab09aa0bfc0b3802708de049c42b873d009600140a7882b04ae10dc0868297046a0264149838b01a60c1458f406b86620bea033c15f041a102c33a8057920a16cc2514053803a006c0524043802a0084415884f0002009c424872f006e0834032812710ae1cf40258373000a053c08481830db2214c31b8043109e000444f81830a460834032812710ae20ac08488e906620cb426a80d901ca06c42388057084a0d64482822500a601c403d405781ca03641968331021222ac24280f70bc603a2021c2ff05f62a1413b8249010601fc232843706520c941c581c3038a01240ac87d30ed61d8201bc8490cc2214a018c20d02121afc38040279092214c330892d10a9008616d885b05862154424866110a5005642788530042215c00080df0d9a215400a818110b620ac0c1803703d214ac23b4021802a06040c18642802b053c01080310212009c2f080150086015c000804b06e601940108031060a08340bb80bb059e2e3422f8553036e0624016808b016203244e14057800208341b982cf1232015c044808b0d0d015e01983730c95010e06f80e10c4e008401887290212215433480bb035211c440381b7020e0a1c26888490a46214c15188150b722b8c34088ad04b500560108031000208340358b9510aa02ec0338001041a0084018806b0086042402b86270e52215434a8015004200c442a86690d2a019c000810900ae189c39483a304221b940378109020e214c31b871105462eb41ff406f836e21240a988530c6e1c440738bad122212ac4a782690eb50056492806f015a1f4c33881bf10a6090c26881ad002a246c083897a804f189c42d86430d5a009c2da85b7141e214a0d4c8550cd21a5406f80e10c4e1ca408486d30f0e2b8c3e9894f085a0e8c39d8797042212ac1f2863710a502ee34f882b004e1222033c0010212008401880570c4e1ca4106847112de06cc37a81b700ce215414d8107050e1a543348803100e13444248523054a214c31b871105462054073866f0b722b8c34088ad0a0e12ac1d1875d0bf2156c29a8501141d01ae42d896f0381015e366888b03dd00c6106810910ae01ac06f8411119604f4483802d03510086000820d0212006400f802103ae2ba401880e101a6215c23880bb0382117c42a86690da61e1c13a828b00ae211a13ac94f0fa6215c334862705421ca41d1873b122228141f24211874e214a0a9c471038211c4291872b085a0a1c1428109081e117c42a86950cd20844429804315c61c4412384ad07fe27fc1d1868f159a02240c6891100e2054c159853c8383216c41581c0842310b4142810901c22b8c36940bb88e210b414382850002083408481d715d2038406980570526084405d878703821b4c2ac885284230a4c05d84070381015e044805705a212b40f7c17710a9070613a885a836f0004106885b036e297c3478210836f216c02c82e9011206340db81c1089101ae42b806b035220dc145839f074225444c4841101be0834016813d07fe0524426406b90a62ee4035885b10ae07bc415855f0b6e16d430c846d10aa0bac38885f1109107be42b841101be0f644cb41a990ae11bc37940e9909601240f740db831e036a057c8530f762d845a58bb315be06a40748591015d09e6605839b1369091e238845f1242091c1d3414d829a2132068c85508ca06dc06882fa829b053442c4277840e216c42a82570d220bea047c08f10a909d635686e284e7155c41c420790aa117c16382fa829b2434427410d960a053200ac011002a216c3478017095a257c1a940bb8176005c42d8011002a1a3c1708943109d02ee4158851021a081c42740a586fe130c05d80a483df19d40f74137909a149c2918136842f272410b426584ca2162135c45308ea113c027844884cf215c3db87110c2a01cc04f870313290996132884c81d70ee43ee8787116603aa132c90d109d098639f884a813f214c42b87b70da60afc2b2809e84b70e8c3ae4213972e1ebc57e8212832b17340ca4259909e2434426425788da1e143ec42538f260152127c2c3137504861be837302422152126c855047a1f2a125c2950a3a171a121c8550e220482119c739045a2f7a0f1c2891201048642b88530c2a09ca08ccb61024100fe1458119007d04865a5887f024105e612684e515ca1a743d2854a810f2d2c5b08bb3173a097c0d58a3f115e02ac21080a703a22bd452680870465048e42b884b0b3221ea063cbb313da1ce409181e280bb21541b9805c80d729c4063806a800305e40008850842305f4256413f88b604fa0facaf503e907960e8821103c904e64b28138848321cc57e8b9682732d2c09c41f583b6267c0fa423b83b607d60fa823a847f063c11941b5972607444cf81b5188a2114210423b813a1082119c9a501b508860bc8851000221320d7c1af169501f603e8a4c840325b44294121934a214c3dd82ed04be25fc090417984422132097c855173e2c640bc4055937e015206dcbb3173a036c09740b38c8e074203ecb9d0ffa26945ce885512fe036c03e8630810b2e6c100402f90ae104406f802f132d01866208c4307d624241f68061066608cc04280b310c908ce0308347016a0212116cbb30b22)))) (q (q (ReplayFast.packedGroup 6 0x2ee0038a5e8163288442d40ad800e1542052c0071285027e00383528137142c42d40998e96216a04ac7f110b5023e3fa885a80f716dc42d40798e7a216a039c82310b501c6413885a80df237442d406b8e9a216a033c5b510b5018e332826d109a0c640008a8080bb2164027c84f121a2132025c525012a2142003c00710b100e647d823d060e0c02011c8530f6e008a003c007109d008e2638514800f213401180071096013c02e803910a611bc01fc7f90e7a18543db890705160a2430d81031225008e426803f000e28cc500800115020c6406682651582272415c85cd1712214402e884b0056047c01188490bea2d840318b9d00962f7401c864718621e543cb854b152e258456c8147176a214c5a587bb134a26e40d08b1905aa02fc07e82c9149a2f6c250883d115e019c0da8abf183d00fe429805d00721cf4566803e80cf27b437380c6800f013c003817d1099001e0338853109a012c16d877f07220e2c13288511092002401c805d0cd2013c3fc80cb0e7a0424483888b082e060428b811d0f4e0004106810913fe0c1448387d306b216cc5668add000e1e4c0dd868d13c5019e2378846809f0174027885280c7012c167805b08de1a1a02dc00f0022016a02ec855059e012c2378bab0d0e0ebc1d8805b85161cb2025c015109900be425820d005d00e655f88568047213402582db08de078c2d183dd08de168c03c8853075206042fd8855157e215c30a846f08fa0b6c2a48429007203ac065802304ca214414581df108e098c02d884b053e0384100884909da1eac1cd81610fbe2cc2025c015030211f41d485fb10aa0b6c2a48abf10ae11bc065824901de10a4429804b04ba168c01c83dd04e61ccc42389510242143202dc0ef085211f41d483e70da60974061404b90ae11f41d4880f0f32215c39987f914421d84425810909b1008e3a2862500b50056424884f121a214402b80150cc2214a00ac02303060004427846f10aa0dcc161801508da093430d85290066018a00ac85700ae008c427890d10a20054425804b00ae0b74429404b8a220e6c429402380ae213c48688510046212433088528047213c02b802310aa0b0c000806506e62434428882b002a212c02585e3000a11bc1b2808f13ea157c12689a306620cb40b2861b0b4600cc14b865101ba03940ab81b104120d62011c8570e7a0174000884f121a21442d08bb310aa16445cf8057002a28cc5008a81063209b40668ac1171212542fa8a9700d6008c0c8804512c22b6438482ed0bea2b0454080151466212c022896115b2215c3238851183e16845d988550b2201941b98b9f009621244e4885300ce1eec52483351372049400581c713ba09040f3818f163210d40b98bbb020a02ac21080a703a203fc08d883b07a22d2a035c001109e243442880151096307c02e85a1176621542c8806506e62e7c025805714662804540831904da03345608b89092a17d454b884913920ae4524896115b21c24176806706660cbc4dc88b702d202dc24781e7038e235c06d84351766000454081e7163205cc5dd8111023620ec1e88b4a80cf215c42a82c310a220ac17f82fb04ee2a14124890b11aa1c0c35a86b70eda24c424685df0496163c2c5865a80bb015c427890d10a220ac237804b002a212c23f818100ba178c32c8067109e2434428805710921984429406790aa0dcc0328687040e00cc26a405d909e015c48688510fc216dc3ef85b510920174330885280bb0b6c237885500ba1a1c124829b1459015e429805710b61e2c00a884b00ce01ac02b885b027e213a035c85710920e6c03588550d4618540de891b081101ae4e0884e80cf216c0338181109d019e00a884b10b61e2c033802b0c6e015c13788570f6e213c23f89430aa2117442483a3048e07f4039406790aa2704427405785b6216a029c51110b5012e427804b0a462122025c85102f604dc424403f809e0b6c28b403785b208da00ac0151772213a00ac015109900d606f86cc804f11bc1604021821e022c4c44015802a053c4274015802a11bc4274015802a216c01083b1031604245548027006e112c4298711007e050c2dc4021802a008442d8053006a1a3c4a1884e807f00fc01380370cd200544928109022a241c3e9809f0da6160c0708a76806b214c1a48889007e009c01b801510b600840168287020e21244e2817f01ce00d42388551109d00d602b885306da0dec1a486170cd2083408483a3073a099c033878708160fcc0258761006a08a40a2879903720a8420f83370092213c0ec848a80cf214c1068267026a04cc0a48ae315b9015e4a1884e80a700fc01380370cd2005442d8021041a04244248043109e250c00287db030211fc1d183af0d1e2bdc22e8951005a0a1c4e589c510a607ec02480e7009604f409a850915b9012e3c382670275010e20b88f4807f00544e0884e806f215400a89c1109d00ce045803e804f0054084811510ad005600a8855109219844294015804201941b98037002a11940354015802a00cc0af884f041a01940258005029e014c0338027084a015c1ac402782120ffa00ac037002a00844278001004e21241068065024e215c39e804b06e6010c35580d109aa0bfc124806f0b6a16dc302807106e60004032820d0d56135417f824902ce11c40a7846f01a62b7414987870106) (q (ReplayFast.packedGroup 6 0xbe42788570002212c075802e80d700545ee4031973e2c64097806a803b272410f40198032007401840d7812608b2008c011002e0a244ea4015802a213205cc9510926060c06b4015802a2162019c0330c5d02b6104816b017202b200dc20b038e090402f4007800e006a079c00701e503f600380f281f7001c25940c7800e031a01fc007007e216a07cc007021903de0038118810f001c04340f5800e05c2074c0070221039e00380e881cb001c0c3885a81c7001c0bb40e1800e039a069c00701a50026003800881bb001c1a840cb800e032a064c007019102fe00380be8163001c05840bb800e226a059c0070fc902ae00386d08137001c04d4053800e014a03dc00700f5028e0038a4480f3001c03c409d800e295a04ac0070fcd023e00387ea80e7001c0394071800e01c2037c00700dd019e0038066810b02ec05240478a9e011a013cb6110a62d2c3dd89a5004d00c642588cb006101de4268155057101ae023806981fe03ec05980a280bf03f40b68854807b29240a8884b146a00f2027c84f0bea2a5c16489b9042d001e0038858807b213452481630109007e5248002800f001c426401b90a6016402f806502ee215c52284b310b20e8c1d0839f11821bcc1a8887b0b460a6c0478095018e211c01980530dd201c44a780e310b200ac313885302ee2914259884901ea2724239800115020c6406682a7096621540158627148a21241018a7f009e2b0442b8b61003e006c59c8c210dce2e740f58853169603842898a4917ba21fc0a885cd1712097c01e8a3f00d60e5c61888af0156108454b809d12c2074456c806880d7308442488550056214c0708bdd054e12cc3138a45040629fc5b0804f15822724239800115020c640668b4b0a2621fc3738b9d149205442e68b8904be00f451f84b50736032c42b8077001203740f5819101ca214c06384b30c4e2914424820300121cc4035878d02c20472072c351012a01542558299109e2a5c30781d501ca2584311863302022b641ed879b134a18b45728b1915aa26e452683d114ea044207ac20300aa1fda079c4b3148a05dc42b81f910b22134040846f108e0662075c05f01850366610885701fe045c0f280a281a32ecc587897e8187037c1068a79068103060d58abb007900be4258109005d02865d9854f033a2eec119409f92fe015e60f8a4d086a30c442b8c1f0c8e003a01dcbb316c2051c11f81ab0075009e46b802680872e7c42a8591007900a64278a9710d500364b0800c80272154166824c801b2b640a68ac0800f00341458007109d0036014884b060a015c014884b001a0b6c3bf8b4b04ca2b040008a81146a280418c80c10a26272415c85cd17121d94021810910a61eec5ee80c301e603e407a815d11b2072c06c888f000e30c45b08a9515be258456c89a511ae004c3dd8b4b04ca2b045408a3514020c6415c85cd17122d8456f884b0086072c4b08ad9134a235c46c80c10a261d941b9838710aa2e7413089b903422c6406f82d501fa215c60f815b149a10d4323854f020a03aa009c35f01121a3c4dc809f05aa0c74184831702b62ecc057823f178e153c526819f0bee2eec4f68b93116a028424e883b173a004c396812311f6191c07b40c38052212c02b800d05b61dfc0218391071606e443280d1018503de60f81028143073407b80a1042a044c0f040eb94ea040a056c1d316bd010e1bd8042814b2d845a580af047e00ee51f80a8801f22bc08a400d969609945608001150200a451a8a010632030428989c9057217345c487651096042442987bb00ae2f74006800f050e022c2348107005a2d844698857183e2b7c42a8b9d0c8e18545cb82db01b215f41b0850d18620e441bd803b152a2584052840b03962b644d281a1163228fc07e88af149a2bd40e880ea814b212c1068109005a20d40a483fe8077212c084820d030202b4052826b08e20e8c0248135082604ea014c05705b600a43bf828b000e213a014c0290516001c427402990a60b6c000811b013e0e7442b87b70c8e307c1d783b112a20e8c4e488490e6e03646188057111e2f741328ac10f1614342dd838710aa2e7411c861500461454318803b02422ecc313831f09560634005868f0b460a6401484ff09a20d3427c85410a8609143e187c102dd04863dd8b6116962a0423983190182144c43f82ed147e22bc2e68b8904be25fc5268af503a203aa08dc47f109d02a645780a8822b086405140bb91ae084c4d28b9f00562d82054c21b0145004e00982cf08be062c05d40a1822a028405440eb822a03ac0ee40a3822a028c05540318062212a071c39d0932216a010c28b0041026616c81e2804f038c0c7400785b6001c01340558e62189c0cd84cd098e046c27c81410f82015203bc4b30056189c522884904060024398847100ee07e40f68073013201ac429816107361e3408ec5010dc2187436e81f10d8a1b0c2fc81970f82158a08dc22b0e4a18aa08ac09d0841043e524884d00020812053ca49109a000454083c4813b029c003809c821b09e442d4057800e015a081c00703e903de003823a8143001c05040a3800e028a075c00703b503a60c9885a81cf1e9c42d40e18cc2216a06cc0070569034e0f9885a8013002442d40d1800e0612065c25110b503265f5885a818f07dc42d40c3800e2bda05fca8510b5) (ReplayFast.packedGroup 6 0x5c07d8627000600445ce8ac1014630840038a3314020c64066885301962124004820313920384569870910e6030451f809300be29340078c41188616343d1879f00a9001e427800b0156042442b841101fa213c055800b0442215c2088081018601640038847120d005e4278221001602ac42b884b08220424079802f000e030a001c077158200a45248002802701dc560802914660112008c8590022213c42b80811099004642b846d00ca0dcc008884f002a0dcc237843e802302240458951108e129437988fb047a0c44180400b80220054427885908de002c42a83730a1a211c040884c802301dc00089c908e60c64136801715822e245cf825f109a29240a880290126017c0008077013e0054035884f10b211bc00588550022168c54b80cf139211cc18c826d002e2b045c4811f173e097c02183730a1a211c161805b0db215b403d805700260c7418f80ed034a013200bc25910b1004e00a800b10aa01941b982c300ea15b2005c07701562154032837310b2023456089c90016005c1778031109a2924009842901f6215c03c8047109628cc2bb8579006a2e6c04d80dd017e006c43b81a70322135200dc00100ee0144035884d0026215c60f808d15822724239831901fe06545cf85cd171200944398043147e006a023c84f10b2005c42680ef05de022c044810b1256211c383401b80a20004035896501e2006c526804700d100d61aa8bee8063272407f808d15820094028806b000201dc4e48b9f011a2b042398319032a21542c88bb305da21340098c1f147e215c2e68b8910e6063c5268069045a024a012c0770051005e035807700a200040468ac1139203fc00b8b9f08e60c642e68b8910e6213400981950086015c02f8092802f01dc014400b80ee014400089c908e60c640468ac1173e2134524826d02a22e240ca802910e6010c009804b109e014403b800100d6023456089c908e60c640058a4902a206545cf826d171200a44398043109a004c60f8a3f10ae087442c80ef0852214c5a587bb134a005c0d38025021228cc5cd88770a9e00c200bc84f006a215400b82cd10b20a24177884d085203bc009885700ca0dcc033884f10aa005c166885905120bbc12a865100162134077821d0391019e17f80bf049201fc241807907ce1e64279404b80a201ac0008b9f10e6015c02f8092806b01440008077109a004c0468ac1139211cc18c8a4902a206545cf826d171200a443980430171005e028806b00ee00044268013011a2b044e48473063229240a88195173e09b45c4802910e6010c4dc801700ae017c0494017909e01dc04f8051000201ac42c884d12a2023456089c908e60c645248151032a2e7c1368b89005221cc0218013183e28fc42b8a97002d004e427808b0112004c42c400b909e022c0448859109a00d44dc884f00ee027c028800100d6022c42c884d0112002c30d8c1f011a2b044e48473063229240a88195173e17345c4802910e6010c51f8a9712a2005c427805100d601dc000808d15822724239831910b229240a88195173e17345c4802910e6010c005808b109a022430d805700be024a01ac8570027004c30d4017821604a44298b4b05921eec4d2854f0061002e0558035109a01bc03880730016000403b8013011a2b044e48473063229240a885cd171206545cf88551766164417680290171002e00a801310aa0b3442c8289002e2124025806506e6024417f80bf01f601e442982490106025420689070db61b5c3c3853f00161d844ad8252806b000403b808d139211cc18c80cd10922b045cf885500ce215c1368b89023e00d45d9859105da02e40148a4902a102e6028806b0002307c51f8857173e2154439818f149a01a406b407b80ee213c0358001183e2e7c2398319019a09b408f88550b222ecc1768a3f10ae216412f818f149a015c034810b045a03d40494067844202ac069885500ca004c05c40358156124c055806700f604041108a49109a215401a8163183e02ac028806b000201dc42789c908e60c64066826d011a2b045c4811f173e05440148873008628fc54b806700f6214c5a587bb01ce269451a82710061040642580e710a503d603b884f14660ae40148ac1121a2132054c07700a208840358b9d10aa2a5c01480f510e62d3406087bb147e083c05440e180ee11cc18c85cd1712053456040d58852168c064c175109d02ae426884f10a205ec4438858813f17d4427407784422a02028c00116c100ae0358857027225940ff80570206063a000c84d10b2213c00a800110962434428802b049e2152000c859109e01ac082828702022154000805101c2038c5d9807908de00ac429890d146a280406a85f515020c6454b86bb15822e2424a8669013a04242168285173a083446380c915c6039405582230f321dbc4e4812b169601dc587876500520bb404f40e1909e01ac0808855020a0004028828701c62ecc03c800508de00ac429890d146a280406a85f515020c6454b86bb15822e2424a8669013a04242168285173a08340398071025a0c1457180e513fe0ffc5a580e104461e6453184170eca0d0c4e4812b05da01dc02b80290ffa034204fc7fd013d041609688568203040442c410380be038c5cf81ae820300541274035806a213a07fca4902a1026642780ef0906097404c83c707cd))) (q (q (ReplayFast.packedGroup 5 0x1af454185bb132209842328016803f213c009884b02fa11bc42389fe803702ac007806b0006213c005800100a201dc009884b02fa042451a87bb16962434560866506320334289887f000e038c03c8bb301ba018c2378b89108e2b7c057801b00ae00843cc87970256286c4bf88d7003e2692010c00b0006003c42780070026212c084807902fa11bc42386150fa61d8200fc8010051006e0058003001e01e430a800708521dbc20087608027000c00580ab001e1854003884901f2004403c80b10ede0372008c84f0016000c03b805101560004035864701c630c43dd8b4b121a2b043328319019a144c43f8007183e007c2e6802917122ed4042400780220e7c42680068023213c008846f109a02044238037000d0046426884f002a11bc00382d90102211c3bf8003109e002c003846f05b20e7c04088470026001c12e8c31060e1e7403f8010802708c442983d5079e00fc4278221109603ac1d940118156002c4278077013e000c000806b152e033c486806315822e2424a80e317660b641cf846f0102211c117890710a6004c1e587bb01ee2e741b98b66800f213c00a80ab00ee000c005800100d602044a8803308de21ec423890d1582001c28685bb014e043c61888531696007c1ca8b9d01c61eec30a85130b9a00a40118bb317121bdc07b400f80060274005400d80ee027c0064003909a053442b88590036000c03b8a3314020c6456085cd1711000e00180071861000e03b805100d6000400188530f7605345608b4b003628cc5008319019a144c43f80111842008400a884f10ae2164007808108de211c2dd4021973a004c01d400f909e01dc028801510a61eec0a68ac11696006c5198a0106320334289887f08de216442b8081108e0e7c01b82d9000e03145248c31139205440708b9b001e0dcc032846d0071003e035800100ee00446108003015e28fc0078a4d029a2b045d98b9d010e097c464814b12fd006e42788590212215c20880df041a11bc064822f0c5e008401680bc802f213c0ae88cb009201b419c80b518210046005805100d6027c42b805d1582000c6208c4307e21e8c50d885307de02dc5a587bb10b22ecc610884d014e043c008884f10ae310462183ef07e20fac1b28005002e213c00282c310ae11b4032837306ca02b401980970261005e14b8651054201b403040118a262e7443f82ed0b9a28fc5c4801115b201dc4dc89c900810046005800100d601445ce80031882215c62183f10f46286c5a58bb301262eec4f6807d01b1000e02e8859109a215c0018c31000f213c040846f108e10a41cb80d501321012001c07701560144035800b0002) (ReplayFast.packedGroup 4 0x2bc53180571862169c00a40099092027c028884f0016003c0358001000601dc055884b021218543dd80e30c8e2a5c067890d1582018c5c4811f000a0e8c0038c1f0012004c0398a49064600345da8b4b015e269451f88d7014a036c6188a4d0852077c14680e901ca256c050879302f2013a009c84f0002027c001800b00ee02ac028884b02c628d40718bb30c8e2a5c067890d1582018c5c4811f000a001c60f801305de272461882b9149200f45cd8bb5015221dc015401580a201dc000806b16962b7c5d98a970052258401380868027213c04f80ab0006003c00a800b000201ac03b80b305be00141d1808f146a185432380e3152e033c4868ac100c62e2408f8007183e004c3c383f50ec225cc113801d010d004e04f80ab0016000c007884f00d6014403b8001000a0e8c04780e3109604240b1820d146a2ecc54b80cf121a2b040318b89023e001c00c82b70d7e1d6c587876f13920ae40148bb50346015c06881390fa221da002c853109e004c425817d021211bc42387d300ee0144007800300d600044278221002a002c00f84250852004c00d8079109605f4051846f108e001416f8109041a1eec5a5890d1582199418c80cd0a2621fc30a800704461d8456e879902560ff43bf89c9082e0e2c07085b3015e015c068825f173a)) (q (ReplayFast.packedGroup 2 0x2e2408f8005000e307c063800900a60a6c5318c31001a28d405780570b4e0052006c00b0156031c004805307362122004c077013e213c000806b0016000c05580e308de191c54b80cf121a2b040318b89023e00140038c1f001202ac00580030c2a001c0588849002203e43b780ba8013212c51a8009005a) (ReplayFast.packedGroup 1 0x42c884d10a601dc04f8003109e002c055800100d6038c2378647152e033c4868ac100c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000008000004040001000000004000000088010000020000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000008000004040001000000004000000088010000020000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000008000004040001000000004000000088010000020000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 76, 87, 91, 122, 156, 174, 182, 207, 231, 234] 0x48000008000004040001000000004000000088010000020000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
