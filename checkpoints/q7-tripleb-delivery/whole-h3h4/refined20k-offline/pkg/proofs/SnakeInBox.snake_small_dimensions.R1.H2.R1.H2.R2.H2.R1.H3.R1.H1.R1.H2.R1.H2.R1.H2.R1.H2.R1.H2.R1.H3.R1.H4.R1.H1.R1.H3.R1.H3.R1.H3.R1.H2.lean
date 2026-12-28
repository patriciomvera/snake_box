import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ea1d439865) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x17e2dc4f897)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x11562326a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x640a813024043084)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xff5f73ec)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc658523e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x133e6027c)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb5d64234)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a8c4)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b22644b889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd55a3246)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13de744e6)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe9dcc252)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11c63126e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1318b2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xcdd94242)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1386694d0)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x5)) (.fork (leaf 0x19a2744680d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf95eb25a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11d88a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12be50278)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110619430)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdc5b1360)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1438d6)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe65c5388)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17e2ec578ab)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11862926c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1025fd3f8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xc9d8c240)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13666527e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1962ac45883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf55e3258)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb9d6c236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b8c6)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10de14266)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd8daa248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xeddd4254)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb1d5c2b6)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x139842)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x108e0a264)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13b66f280)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x6704e)) (.fork (leaf 0x15e27c4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfcdf225c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12fe5827a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1358ba)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x146685286)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da394568a5)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x116e2626c)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12620c09803)) (.fork (leaf 0x1a625c49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x130830)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc7d8830e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134e6227c)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1922a444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12c8a8)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb7d68236)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x125e44274)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22844c889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x124818)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13f6774ec)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 40 7 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14785e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12a824)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc6d8d3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11e635270)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x106605262)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x122814)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13a66d280)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x4e01c)) (.fork (leaf 0x15e27c4788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12de54278)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11161b434)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12681c)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x145683286)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xe7dc838e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394668c5)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11a62d26e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1035ff3fc)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xcbd9031e)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1376674cc)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x19a2b44688b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf75e725a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbcd722e2)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x129e4c276)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x134838)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12589a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x14267d284)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14624c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12b826)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x11a804)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12263d272)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e27c4b817) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x109e0c416)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x123816)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x141852)) (leaf 0x3bc3f8700df1b43586705e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x79072)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfe5f525e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xc4581300)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13e84c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be33c4f88f)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11462126a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12781e)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x147e88288)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 3 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ea1d439835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x14227c4e89b)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13683c)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xffdf83ee)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc758723e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13466127c)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb6d66234)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x125643274)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xba15426845)) (.fork (leaf 0x1722644a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1338b6)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd5da4346)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13ee76282)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x106a0b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xeadce252)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1388c0)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2644b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x105e04262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xced96242)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1408d0)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7)) (.fork (leaf 0x19e27c4888f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfadee25c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbfd782ee)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12ce52278)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xde1ac33863)) (.fork (leaf 0x1b627c4d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x110e1a432)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdd5b324a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x144e82286)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe75c738c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63cc5d8b3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13783e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x102dfe3fa)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xcad8e240)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x136e664ca)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15a2744688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12d82a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xbbd702de)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x128e4a276)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd9dac248)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x141e7c284)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee5d53a8)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb2d5e2ba)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12163b272)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x10960b414)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd259d338)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13be70280)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x72064)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12f82e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xc357f2fc)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x130e5a27a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3345688d)) (.fork (leaf 0x1422744d895) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x113e2026a)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe05b9370)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x144858)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 25 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0xea1942a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe5dc4250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1622bc568ab)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11762744c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x101dfc260)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x120810)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13f84e)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13623445883) (leaf 0x14a864))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf45e1258)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb8d6a236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe619431843) (leaf 0x126e46274)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10d613266)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd7da8248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1428d4)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43685d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xecdd2254)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb0d5a2b2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f637270)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea15429845) (leaf 0x107607262)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd0d9a244)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13ae6e280)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfbdf03de)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x11e80c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13d8ca)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023f44087d)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x111e1c436)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdedb624c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84286)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0x105145) (leaf 0x1298a2)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c678c7)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11b62f26e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2744c895) (leaf 0x150870))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x103e003fe)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x121892)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x137e684ce)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2744888d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf85e925a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbdd742e6)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13c848)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x20238440861)) (.fork (leaf 0x1762744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10fe18268)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x142e7e284)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 23 7 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4d62234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422644b889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10a60d418)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xd45a1246)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13d673282)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfedf63ea)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11f80e)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x13365f27c)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x17a2d44e895)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x114e2226a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe2dbe24e)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x148689510)) (leaf 0x1f63dc798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 40 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c4f897)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x115623444)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a228448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc214427811) (leaf 0xffdf825e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc6d8623e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133e604be)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1161f7)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb6565234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x124e42274)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x20230440841)) (.fork (leaf 0x1422644a889) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x133836)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd5da4246)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13e675282)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea5cd252)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6a8d3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x138840)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744a815) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x105603262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xce595242)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x140850)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x85)) (.fork (leaf 0x15e27c4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12e8ac)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbf57723a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12c651278)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x110e1a268)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdcdb2362)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x14c691520))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe6dc6250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee3cc5b8b3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x118e2a26c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x15222414809)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x102dfe260)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xca58d240)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x136e6627e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf5de4258)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xba56d236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x128649276)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10de14426)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd95ab248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14167b4f4)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee5d5254)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb255d2b8)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1398c2)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152874))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x10960b264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xd1d9c336)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x6a054)) (.fork (leaf 0x19e27c4780f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfcdf23e2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xc357f23c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13065927a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe05b924c)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685508)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x1458da))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1288a0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2dc578a7)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11762726c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x14620c11803)) (.fork (leaf 0x1a626c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1308b0)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc8589310)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x134e624c2)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x11e23445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf3de0258)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb8569236)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x126645274)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x15587a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x124898)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x142854)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 6 7 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x104a07) (leaf 0x1478de))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12a8a4)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728e3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11ee36270)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x106e06262)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x122894)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a66d4d8)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x5702e)) (.fork (leaf 0x19e27c4788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfbdf025c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xc157b2f4)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13d84a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12689c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x145683504)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x103145) (leaf 0x129822)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3946a8c5)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11ae2e26e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xea1541a815)) (.fork (leaf 0x16a2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x103e00260)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x137e6827e)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744888d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf7de825a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbd5732e4)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a64d276)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23542c855)) (.fork (leaf 0x1b62744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1348b8)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdb5af24a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14267d4f8)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb4561234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x122e3e272)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xea1cc1a833)) (.fork (leaf 0x13225c4a889) (leaf 0x153876))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x10a60d264)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x123896)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1418d2)) (leaf 0x1101df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2102202402803004)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfedf625e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xc4d82302)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x132e5e27c)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de33c5788f)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x114621440)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe25bd24e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x148689288)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe45c124e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2ec4e89b)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1368bc)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11620c05803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1005f93f0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc758730c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1346614c0)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19226444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c828)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11b806)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x125643484)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xea1942a845)) (.fork (leaf 0x1b22644a889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10c611266)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd65a5348)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13f677282)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xeb5cf252)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x10615d) (leaf 0x11de34270)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2644b893) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x105e04406)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcf597242)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x139e6c280)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x87)) (.fork (leaf 0x19e2bc4888f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc05792f0)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d653278)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xee1cc33863)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11161b268)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdd5b3364)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x144e82502)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe7dc8250)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba354668c5)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1378be)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2744a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1035ff260)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xcb58f240)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13766727e)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x110a1f)) (.fork (leaf 0x19a2744688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12d8aa)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbc5712e0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12964b276)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbe16c2b853)) (.fork (leaf 0x13e2744d81b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10e615428)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12581a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xeedd63aa)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb355f2bc)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x121e3c272)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x109e0c264)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd2d9e33a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13be704de)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7506a)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12f8ae)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xc3d802fe)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13165b27a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x17e2bc4f88f)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x113e2043e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1448d8)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d432855) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe65c5250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17a2ec568ab)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x117e2826c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12222408809)) (.fork (leaf 0x13a2644a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1025fd260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x120890)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13f8ce)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15623445883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf4de2258)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb956b236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13b846)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2744d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd85a9248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x140e7a284)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xed5d3254)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb155b2b4)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11fe38270)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1328b4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd159b244)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x5d03a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x11e88c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12f65727a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13583a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdf5b736c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145e84506)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe95cb252)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1a233c668cb)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11be3026e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x131832)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xcd593242)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x13866927e)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf8dea25a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11d80a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13c8c8)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd219c32863)) (.fork (leaf 0x1b62744d88b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110619268)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x142e7e4fa)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb5563234)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a844)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1722d41c835)) (.fork (leaf 0x1722644b889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10ae0e264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd4da2246)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13de74282)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xff5f725e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11f88e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13365f4bc)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3544e895)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x114e22442)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x148e8a288)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 40 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 22 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160e0a683f68aef1b3448f86ca8aeb330c1f28cc48ae711bc2b645718bde17b41a6454b8e4e152a2b7c51f120a14822b6c66509a6147a2b5c83d110915a62f585e9069914fe29f88688acf21a432684d30a15159646b83108aa3136c285454b8e4a0d322a4c86d0c0e244c30045478b5e24342d845418dee1be4442453f8a162414284453d906e20ec44242cd859a0d9a29dc32306cd147643886eb123e1ba228ac8690c9a145228dc691104e1f3a25cc4b910e514661c288c9070d10a6395834c85fb0f9417e84288a2b21a43c984e10a15144e438836709e21a64378450f90d602bc1e9811a8a0b0f4c1ea85ae8a0321b441f85fe89ff02bc1bf44fb905a205227cc2e905ca0d3a08fc11f10d513ce43c881b1252205a278c6fb0dea0d9a265c34107ed13262878868898f0d44262c41907d90aa63b384c4854f0a9c154833c897312e43a184c58ed60d9a261c51310d113063888715069912fe1f682a385460a8419e44bd90da06c445381ac89771bbc43844b990e61cfc166874288830a5c149833c84f30934220427784ee09e41a744a999ca33d2216c42d1679129e2168b3a894b10b459c44a3885a2cda24fc42d166907fe0ff8a52892707fc528449183fe293a247c1ff1499122e0ff8a4a816702cc52244898166290a243c0b3148112160598a3e890702cc51e4407880e289a240c407144911fe2038a2288fb101c510447b880e287a23cc44313a511de22189d088eb110c4e7445188862732227c1fd136110f621e89a0889b10f44cf443f887e264a222c43f132110ce4c18445086625d2225c44512e11126433869c807b219401e4447905a12842f84441863e0c4221dc29d067910e643883d1086b08b4138442d96620004599411b823621aa213c9a913560176251805d10e5019e25c806710d9101e50d839d143902ce51c8a3b016302c42b280b310d902c6058886a87fb28a44518a2a83ff291c1dc8a488017002c4fc8a068017111c0ff844313aa10dc4e38441136e10f44d38427080e10b421a843907fa002c6798cf1126d002e005894487fb0ff44a944398872257221ac43512d510b6216897a880f101c4c54427887626620ffc443086e07f421e843f13ca279c4ec89d3138627144dd89b31342264c2248433084e25cc4ba896f12c607fc4b04449930614744bf444793d227da222c44512be0dc44b04445884e258a221c9c9076e272a21bc1fd088226d20fec443088a10dc2198427130a261c4bf897312ea25bc4b181fd12c1111621f8994888710f44d14441888210fc21d8996888310f44d2443f931a000c4c7443d93360e4c4ce443b880e10dc4c44407885a101c4bc442d886a10b44b44435887210d44ad4439887210ec6788cef126910ee005894288730ff44a84437880e10cc4bb4407885a101c4b3442d886a10b44ac4435886a10dc6778ced126510de0058940886b0ff44a74433880e109c4b24407885a101c4ab442d885a10cc6768ceb126110ce005893e885b0ff44a64427880e2554213842d19d2339c496442d801624ea213c3fd1291101e203842719d633a44974427801624f2203c94b07fb21944a3400b90c224e2004c00911de002a1f3c00911da002a1f2c00911d6002a1e3c00911d2002a1e2c00911ba002a003c0091186002a002c005112a001a1dcc0051126001a1dbc0051122001a001c005111e001a000c001111a000a1cec0011116000a1c9c0011112000a1b8c001110e000a1b3c86710c622021a7c86510c221fa1a6c86310ce21f219ec86110ca21ea19dc84900150ce6423800a8657211400543238d66001a18ec6b1000d0bee357800685a71ab400342cd8d56001a162c6a7000d0af6352800685631a8c00342af8d42001a156c67b00050a9633c800284db19d4001426b8aee001a133c575000d09962b8800684c715bc00342518ada001a127c56b000d092e2b480068493159c00342458a92000a121c547000509062648006847f131c003423d8986001a11dc4c1000d08e625f8006846f12f400342358976001a119c485000d08c6241800684471204003421588fe001a108c47d000d083623d8006841711e4003420588ee001a101c475000d0806227800283ff113400141fd8896000a0fdc007089200120d4c007088e00120cac007088a00120c9c007088600120b8c007088200120b6c007087e00120a7c003087a0002096c00308760002094c00308720002092c003086e0002080c003086a0002075c42d001103962138008819b0f9400440c9867a0022061c33b0011030619c8008817f090400240bd847e001205dc23b000902e611c8004816f08dc00240b5846a0012053c233000902661188004812f0814000408584060002041c1ff001102060fe800880ef07ec0044075817e0012039c0bd000901c605d800480df0214000406d81020002035c077000901a603a800480a301cc002404f80e20012026c06f0009012e0368004809301ac002404780d20012022c0510001010e0258000808301240004031808e0012017c045000900a60218004804f0104002402580520002011c027000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x180c43645b58b6a21aa2dbc5b710d50b1e16388728cff000433f43c7878e1fea374c7d110e90f961f2884a885f1ba443843e787ce10ba285c50b10d1142628488689003143443444cd876e13323a0c74110e5081e00082068de71bcc43846ed8dda21c21b4c36910e91fe61ce808685930b2443942cb859621ca167c2cf10e51f5e1c9805280570dc40154121824221aa1b5c36b10e90db61b68874823b047443543af875e21da1d4c3a910ed0eb61d6887687570eac43b454d873a15320d5c1ab10d906b60d6886c835f06bc43643b1876221da3e9c7d310e91f563ea88748f9f1f5c43a47cd87ce216a139c27310e109c613888708f7f205c43c47bd903621e23ddc81310f11ee63e688748f6f207443c47ab903221e22a4c81510f10fbe1f78878891b0e4c2464431801210c223fc86d0c1a152221fc47f10d210fc5098a090a6a282a21fc9f9087d19d65fa867517ed1e8612a825d067907fe20f80af03fd1e7e434864b094213222dfca890b7e2a2a28dc51b10e91e361a5833c8eff00242184777875e21da3b1c763130110fe21f8a00880b101465c4773880a32da213c427135915162a289bc8b6316c4435476d80f6054c39f47478d221d1a13dcba304f62e9239fc393052e1cfa309cad90c262b6a3b5c87707760f5419f83ae8ed32fd43b68bf68c2f2b6430b8ada8ecb1b4c23088688e53172c0a18367000a0d3a35acb1703ea2c52336cae715d22b6456d8acd11822b122ffcba30dfa2e9228bc779110914062ff886c89eb00041458730871308b41c444c5815e0e1a240c4f10e520d9a091c12310d50e9e1d788cb074d11de262887888a721b40d981ae889f03540f181dc888721b425b8500886f0f6c06583b283eb07d4336886c880f05a40b3833c86670ccc1fec4b70a3d0fd61fa887885f303540eb428785f21db443941ff87ba1ad2042c37108a501be0378085067907f617382e3110502ce5d182871749002e1fe848103fe02cc21e8a37080e11dc227800b03fa10dc2218a17143227a428b89d9141626ac27a88688a2f26c44e2876513b2282c28b89ba8ecb274c4e089d113c627cc4fc8a02889f113c4ef89e913e111de4f4847713e628140058a188903036c53043fd94e629c424083fd14c5120621e8a330912124c23ac0db14bd10f62408475087e281421e847713e911d650a843f13f2280221fc43d13d227c221ec433089e2782219c4750eca1da421e843f0ec610ca3b4c427135d1d962a289be8ec71d8c4be847312fd1d8e438876312fe11c44be476390d625fc01d897c800f2c8c0038b248eb32d740028b5e8ea72dac3a98b6b04b62db23a9c8710d7a2db23a8cc29066e30aa207c40f10ea322c3f88c88881f32241de8c8a880b103c65a84051965103e43a840f196a1004659440f881e21e23a7ccd507ce335a23cccdd0012337a23bc44f13c611e42a284371385113e23b874f084e113a3a7c5451381109e213886881b7295452b80db10ed1d165a8822f169d069e0d3886c8e870294093812283872b640e18ada8a8b26e403389ba8a87282450585450a860d9a39fc05900a51cf622f87930aed1ce61a4820f06dd1cde3c9845f0d7e1b32398c22704aa081a394c68b0da91c46307860d09e11c3624d85f08e0f134422a84528d3f1ef434f44cf899e13441a6439598da0e54637423390d616cc125823306cd1c0e43a87d312361f5211dc23b04821482378c73d10e5092e43585af049616ca377c86b0cd6158c2d746eb90d619ac2d7856f0ac212ac1b346e780c60d3a370cbf517ee18a43bf88728dbf21e44098925103510ee14c843a836306c4436440188021b6e202887487e30fc443c46c789d6199428f40b585aa02d416d46b5845a0dfa124c86b049209442d844059056101443c46b38a4608dc358c52f06cd1abe0a4814b06791ab643b83c101a20ea2288c51110d11aae44d81868d53025409381088d4f06d404a8188871f02b40d3438d871a0e3c1a746a586ba0d6c19e46a3876a0efc44146a18e0e1c341b342378a4608dc28f469d8e7e21ca34ac7cf10e91a060db834e8cfb1df43c08366877b0ef443b45af8b5e21aa33dc877075e23341d445838836160a33cc4970a1510a639684288cef1afc1a6440f996632d4207882f10e519661e886588ceb1ddc3b983668ce72294090467189e21b3a334ca8f1549199e56c81bb15b5198e3d6878a8cb308b413a417f91f214a203bc077010205fa32bc87706a2190e1e886348c831d1c439463f90ee0d4431ec3d30c6915ae41c856a8c770f4c43b46398c7221da313c7030c4d18e61d388e10755173643b83d10b9918d61d388768c6732741e38c9e8c6322f40eb462997ea0bac5fb46278a661efa312c817122a2072311c31311a60c3a30ccbc717b9185661a83c5186d179e65f85e68c131a4443a46078f5a180614d830e8bf30d441f645f791aa0fca2f9c7210e520c3a2bac5751991179e2ba8cc6866f1edc19b887087eb0fd445d83ec8b9f076445c81d48b531a444394217842e16a22e6c33f074d16a634a8874859b08fc16683668b4f1edc237856e8b47133c24643118f3a1e4c188459f880605341f842cd859a0bec365459d868e21d22cac40307e10b3611f82cc8b1f0d9c27886b70d021b421c8cc6d072231ba207ccb3081e32d22c6c7f7074d162e37988fb0de1) (ReplayFast.packedGroup 6 0x253629684ad0a49252e20183ee92930eec21b494790e61a4441a869c9143228443b494588be1fbc3664943896612324a0c8690f2e117c49fc8690942194c285493d90ee038431a48a181c20f6c31a46db8c9a2282208c4110db508c61188215100106660cb81990235229632489110c8906b60d588a5035924ee1a6892d0109058e0b2816311a524e620b84210f751d76117875d05a924de32488a18af61912082c1051142042a167c87304260b94167463d819618f249ac3d507a210ba2cfc8790836167a200c82710f210040a683f09267056c0ac88d2926312ac296852a925f115c04240a390da06d405181b0925b161c2c2834c916322c443589298b120ea2491c0d10679247e033851e8d071a0c34b867e923707c40ef42b1885e1bb41588232922316042bf834c88b31164042490f811e243605587f8920f21b40db8063035523ee27588690c9614b424d8793099123de43a88350d221ba2477c8730d22216a476c869093a14b426448eb90ea1f3c3ea868d0ab20d9a169c7d505a61a5209ac6870cfd04c6098813509f123a60ae80868ce70d5c19f835110ea20a42a4405d80ba21a20d8c86d035e22740d8411f90d619cc08f48b1875222c41d8478d86921e32470c22b040d167e2cf887891bf198443648dd90f2106c1f6816502c60cf246bc20f040d049e093812b069d2356271848c91a7097c130833c919b23cc43448cb8f821f0c1a648c78f821a6c33f485d980630143148be917962f5242dc8730f1e1a7242ccc5118c1128e6228c210945215e5fd8c0c90972f445f5484997a22f92423cba9177d21165be8b928e8b2df45cc449f893e1d12417cadf15e920ae56f8afa8eb311ec564475395662b223a7cab3159d11162228aa481b7036c540472994ce2a0235ac0db14f518ce5338a7a8c4f121442e8bfc890b121442d8be6890b121442c8bd2890b113442b8bc0889b001c3ac8baa800f001c3a98b94800f189c2268485000e2d1a313c6b516fd11362d1844d10962c322d1c48b10922bda245c483108e2b82241c47b108a2b2a23dc47b105e2ad223dc44510562a9a222c40f09162a42207c0db090629f206dc40f01b629a21e2c795078a189a215c5c502761ca2212c727092a0e4c2ef84b30b450876212821c807f10ac01f4433886627f4222874f1421103e219847b0c6627fa202c40f08092196207886490bf217c43248c598d631ea461cc6918f522fe6358c78917731a463c48b798963172457cc4b18b5229e60c84a691472fcc604489997e2302244bcbf3180d22565f88c0691272f1c5ef4891973e2ed2447cba1176922365cf8bb691172e845db488989222e22216cb010859221e581842c91032b5c575487f95aa2baa43ecad715d921ee5568abe8017002c54e486f80162a6a219c86f08662772437c9db13dd11e666684788927332c23c4489999a334223acccb19a110f621e8a84889710f4541400b887a002c543443f889629aa21ec86f08ea124c244843f087a28d2437c44b14dd219e2258a6c88f3333c23c4575998215d2202ccb10809219665784048ee732b43b9486399561dca207cc87081d217e642840e8ec7320c3b1475199021d8a2a2cc7f0a89129e61384a6894b30942524615984618543a88c2e8c2b185461d485d97c6216e5e78859977a215e5d3875997221d4e35a8b7a89232d34248448f9696123a243cb49090d1d165a284848d6b001c35a875316861d145a947538eb22d8235ac75316dd10b6589842c88fb2c4423e4451961e114224fcb0b0899001e425849f000e2c2435a8b18800f001c593484b95e6212656e8847958e2116558882f954620ae546848b94f2120e06d8a6488f7283c22240db8e9e036c2458483145a283423d40db81b629623a7c9fb0c67276c4f6442792de109a254c96d084d11e625484790e9e336a23cc47919c512a625486330e9e3362319c47919c1103e3198c9b081e3242319c63319491d8e3b18c99081e323a3b1c633194515162a28c97081e32322a2c6331941129e25387511865129e30a8c3e894b12943a88c30894b185461e44a389461d4461644a38c2a30e2248c49109461d145ad44a38eb22da2248c75316ed123e24784910e8a2d62248c75916cd123e3a98b74890f121c247874516ad123e3ac8b64890f1d4c5b94485890a121c3a28b54890f1d645b144858ea62dc2216c42d090a1ad45904485800e2cba23ec4a708fa1ad458f447d800e2cb2228c4a508a21ad458e4451800e2caa226c4a3089a1ad458d444d800e2ca2225c44b092210fc51884868897036c52e4445888a123c242847d145d111606d8a5a884f11442a28427089a11142258762903b324c1ea8c94897f1f0c2aa85dd0a9902a643c8417097d021e1ce80df0152021a40dc1e30136061a28bcbf517ee1b8428b4389882e0e22398c0010e611aae1ce83450122021a353c1b5012a1aac353470786e21c1a029c39300ca014a06ec39d01ba02ac043467990d2136433c4607866e181a40cc3930b45205643c88290f822052263c4c710f1205e5058a090a6a21a21d3c3a710ed204e16d88c905b91436434850d11fe130a403c1d7115e076a3fdc105113e041a004c66f00121fd43da885e87e70fcc43c458b8b1621c203cc3b700f116ce2d9886a8b7316e443547d187e621e21f6c3ed10f11816302886c8c07))) (q (ReplayFast.packedGroup 6 0x136c24a85d30c3d034e06780d30679096e12d86bd10e102f605e834e809f06040278186870f21b45618613159a2b8a1c2c3d3070a23241c34a4180f6234a3a1c87710d603841e988cb10ea0d5c1dd87768d031d0c43541b5836a1a0251fc295147b100c1fb472390ea155c34a45b790d616ec2b085b68c3f1c8c25a848c8c2f2b6456d86170c3e2212336cae90cda2b0c5664a3b86a623822bec46d0afa115404247079336261c1b34397872e220a1c7c57d0e0d0506436841f071d04f609e8141110528e65108c56946f0f6c08d4a35893a0d9a1bfc3d306fd0e1e1e98386921b037c4864a33813a1ee2518c6610a0124264848874945f192c250850a945b1fa4001834e92131ba448487ce9457000c178834e86db1fe41bc836c8d1321cc34488270c8128a63e086bf0269271643a834d1196271228ac86908be14524f1c0a101a21fe217dc6d5042a0bec1b349798f2e1e744398289062d04ee5448a8b0276050c1a746b18a5a1ac2480c5231202149a49bc46f0a45022e04580a10ff111ce3328936807700ec23988708ad715ac436496593f210ca22cc4e70b0211ac22c491d87720d9a3cdc8cb02691e563ca879b110923fe43887f30df224723a0c87311fe1d02254c4a918ce23144fd89648c2312a44f1897917662f145d6861092f712a44bd4a2789522592453c9e3114d128e4bc89e30945151625485448c2b278c30a4867903a219a24fc969093d121e4b4848689172074213848b15f5123e4b4848e911325a4444444b903a112a21fc81d087d036e213881d01b510f640e843c800f20744b48427000d1d6640e84270eb1120e40e8427090512162138969103a1212226c427103a25a42268bbe8d6b109c40e86b48b47207421385a2944b109c40e848b15e9111640e84270889103e40e8427081d10ce40e8427086511ee40e842708f62b3a43dc00b10f5217e254885e880b12a42024865895221923b1c4a90ec51d462548750916f25e445b48af92f222ba252c9e30949129e4f18c1b094d288e4bc8c46944325e462446938f361f3210bc693042e21ca50fc0ad0ff1287619e843b04560b5250dc103005e04220d7c0af035d286606a8876942f21cc1a68a0d0d0a1a7250ac0e701d20cf2509c66715cd28460c984630d65283e196830e941b1c7438f834c94130f4c055811a940f21dc1ed80e30c690bce56c81c115b50bb617682f31105281643c85e5107e1eea501c939083e179443649d9941614d450449d793ae276426b8868940321cc5e68629133116e643586650b7127fe07089fd83e207724fdcc7718be318a4fbcc6d0fd231ba4fac3c101aa27ce1d488e5075527c63d3878a93df21ac0f889ed815e048a4f3cb791701279635b86bb069915962b2831290df0cb414482d480172074437800b025e29d2005c44b001525e643b8c4106ae310a40eca29013a28aa254c81d10ed109e213886908c212a24b4c96912f221ca4f1cc1f183a27863ce886893bf1394258848c93bb03544edc3d1076527562df8a6293a708b44e8c3d106fd00d643585610b8a16da016c035005a00aa3f4c7e90fce0d9a060c0c301820b6a4e7c4e5096214a24e6c8710976092c27849cb80ce12dc16c49c9866e1ea416f49c790ea15644e2c6870d29270e116832d05bd12be257886c93831494102851e937f21d41b388eb0d1a0c7436a49bd907e108416f49bb90d214bc22e895311fb23f4400495d90da12ac4ae49b98a6214cc442495392a621a24dbc52d095614a247fc8ff0c8126d61b384650d6526ce29684ab0a4900ce0168033005526c61e983b290331b4c36a8461077a040a3f8c4b110310ef63f883bd10e9083e10789ac935f1184069802a935b08a410349ab88ca151e25b856e8a73151c43545378a7214dc44249a990ee03544d3c3bb0751269643585bb0ac216e24b5c4f112d60d9a4d1c37f070e089403a834e8c232f0c5ed8bed0c21268627883670d1a1b5247ac8f50da9267e140834e933b10641fb496f83e225ba290c5bb06cd08d611e82350a41266e56c861b15b5102620483e693332f544cbcbe917fd10ce4f48432932b2e045cb499398da1fa4637412f951204bc545499197ea0bdc5fb498f9512172c545498d955e2ada23fc47f10d9262e04d818093130ffc1fb498795b2187456d4383816208bc1c1467d97ea19f45fb424f8c06093c280423f8c8208fc34e498584560dfa23fc56108fd0f86342867e87170f84435438388260e2c1c1498384b2094c19e498182ba057c19e497f82a2054c19e491d90e21bb448e84ba92fb2a242e28a8a92f7317c1c888bb18ca31d44b24979967e085c5a04969967e1a4c5a04843907e12dc221824f0c051846451885d114e305445784a512d1182e30586108d3f1a7c42148f591ea1b4a4bbc54d06991846308888492eb2fb46014973832605b4105823292e321dc12b88a092df03840ea496d87a20ec24b5c68d0da125a645d8c4912ca315c4b3cc6518e90a1e143834e92cb217c3a8857510c611d42f3849292c7183c1b3496183ee220a48bc6cf122e1b424afc87707a624f24aec60f0c0512be30784af0c05256e3d884b708de147a4acc495091922ae34a82650f9d076e0ea88ab03b5255e43685610c1a18124aac5291206148a10ac6cd042a1b524a9c45d0a5e14424a8c87701aa253e43b83bb0cf5) (q (ReplayFast.packedGroup 6 0x1d4a594c86b0076231a1bfc41f06fd2c9e2aa8a08964b11bc11b82b096472a7c4eb86b5025e19a20dec1bd110520ae4158450964302c42d74b1f84560b6258ec7ad126d0cd619a8430919f2e344678b8e963732ec2108cbc95432b4c336413389e21a8443883d104ae08b41968272826304c409981fc8c8b24b433286448987132447984c28383019c29441bf838206fc1a74a9f953e055c5504a1390da2b145688a1291c721e414d841b10f2238c1f64af38f2e2bca58cc41d08612c5e20d8afa8d8b28e463246c38d861b141a6492381b2248a58ac6a703112c4e4228b11905e127a2bec4df0d8a15f2587c78d142a0ea2586c84910ad06260da834f00b6062244ec2dd113a0b7a585c3bd07552c264eb89f913b2103a4b2c9d712c92c1e55c8acd15192c162e48b9a960721cc3cb84a10de12c0619e806505a92bee1a3829b1311238e47183f0862721cc189830f0f320a7c3204af790ee0d1c4a84af590e61e3c3204af388ae1b4a577c3c107552bb604e809b0d2924760f1815505f11df6178877d12392bae23684df125d1e2e27787930f5a1e2a574c45115c62be2570c28b06792346039834e85af0b5446882d695bf28040d64add828e077256bc04b069d2b561758748959f02b435545c7916e171c40e8969084e189c6094451916e114224fc8b7093d11f645b847c910f22dc443442d916e10b2003c8b7000d113645b844c959720844dc479189aa1e42564c4d50f261e2a48ec91d069d087e145821f040d2b1e0f881d4957f21a426b895a8e37158c25f429185221c6c43949c9866e272402580bc875b21dc19f804587760eb2020c041008a0b52025c2df00960b5255ac41708421ef2559c039135d246e0f1891a956321a43cb845f0a152a9e43c882d0e261efa552c25707b618e227dc8790e2e13ea551c09b03c625fc02c81808f7721e442a87210f752a76269864b0c892636573866d0c26263254dc3ff082e0a6c0aa83f6953310444148180952f0e641cd834e86af0d5c43b45b588d229ea233c86b08ce16d2548c877078203541d44a8f90d611bc332824a8e032e8c3808ba4951b199c5714a87989a314a516c39b1459256e335895a885f1b14236842e933f2e8c5d280b3133d139e43b84e7115a195a2dec4670b7a16ca25cc4b910e52a160028366945b0e645164a2383d207d40ee44b9946a12e22efc8730ece288a2bcc101025215e42a9856314f10dfe057837e837306e40d988828bbb17742ef834c95072e8c3508ba4950321ac0f880e10a1d23c64348a2111e223b245bcb0703d22c1221ec8b7087a22d453f443d887a2a5a45aca89151629dc45a8a7494fb2eec14f8bb894f713744974a79919625da4e0c4d310d125b60a48355143d233636888cd0da9237e0fa81df0b9e051c46f47d5896e270227fc41909fd139e1a8896c89c721d437489190fa9014627184e70699013624b848c808f0d3c0da805b009a0144023807894e703840ef4a7194c61ca45498a95025e29d431946318c620762537c1e312fe075a48dc147123529b633084d30a4929760fa81f10c052946269864494532ffc600876917c22122344c26d10e61a2441382bd146a1a7232dc65b0a6214a2511c68f0e8125163438944944321a424e852d0a2128461a983550a2d226e3d885469103061c44d8188826f1c5c4404133826604dc27c48c195b206fc56d4881904e244a418c83107c921f6440887d15b22b6c5688ac511822b0a504c87510521a524fac78f0e2e1e2a11ec801047a142a00bc15503bd004600880170876089c19682d4922721e42a489130f6d243e04980dc85330a6450748af97461c2c5d247f7818e1db44698151121d00be43a836b0212040c017838c894f129c3fb4487894e22ba228c451090d112e2258a96916f10f454c47f7944222da3cdca2118b112462e38bfb1825123e247896909222e2a30ac48f170d17262478b848b8f185451144a5982e129228bc07b14a10f7e31488730cfa17242e3851687170f7c43887f70715094e096879a841f094c149820e93c71e5c52e40898112278a4d6c171142123564fa8876918f037c5044843908621b23aec4210eb918f631e8876916322c443b45d98e4a231a24cc5d909322352062c0c5121d24361a1822b11ad131620c84c484ab09544d6438f88d20e3a1cbc72b14510e566368c6f072a0e5a430c355121902fe0af807b053a014a053c0a7017e0e0210cc21710c20862394c8670e5129ae144832d045a0b72534c2891385299e41f87aa94cb0d4c1aa833c94c3176c2a4420d841a0d9a52ec4a114b9297e22e86d294bb1a4441a874894b7138432f85e50db526b61a989ac94b330542524a5788de16ba52ac0390055294e435865f0561294603e833c8b6b16f42da4a4f83ea076a4cec1611339293603d87d694971a444a248a7914e22ba238c40f088a19a40978a74807700ec238886a808f011c02481848fbf2ffc0d6ca231822185209cc7df18dd01ae5448139151501a60d6886c80a301440358184809b01340348184949321a426488f10a2114862de8520948f178c2f0834c948b276443449fb93f61d4246cc5ff10e1233e5d188cf1749215e42b84a28cef1b0433b47d190f20fbc46c87d0948721c43d6846f0dd9256643580e1146d23263d6851e8f231eb43c8878a8d7b174c25a89588c3f) (ReplayFast.packedGroup 6 0x10b444444898aea122223ac57508e9224e59c889295572ce45ed4aa996722f62225c44b155510f621e8aaa88fb2bfc23e4a95952a2aa2524ca4910d10c4e3118312961f2c3c43b49c98f522722344c2ad0d111e2e35c878a960f05245b84aeb967a21ca22dc45b10d12a965968872953f2cdc4344a9b8d822baa4a3c14d162d0d061a08a9a8b6b161c2da460987820ef41dd86090aed24365528876826f04dc43c4253824a094a431c33f01960eec4d844c3892a218a1a1c94710e5087e26188688413082410f420f8686083a22cc6bb08b102261aa8088918f231c435428b85162432224c22f0891280654f82da903b2074500482f960e0b6a24fc82f093d28c643684b714612ee6330844c9237031c48d4a25944a127a03cc05b00f12eb6571882a953f2eb4583448b83262a7a228c48b08a128be517886895bb078c56e4bb783c605540ee49038d62240c359498b87fe262a4b3c8bb12cd2ed615489e2972719a43a7442f8f4e10ba462c8c5172520be3ac8667105d2ebe23485468bcf28e46298c6518c631d463887510bcd265e4cb84a494e329c45544b3b975e2cea5d6cb9f15c5001e4358a77025e001a018c03105bd2d661168b5896fb1dcc4e182df16fa0b625d5c4f11485272e33585a691b70b7c4e583370add1dce4a388db13c5179e20285450aea1dcc24485e708f104f609e834e975311ac4384499896212625d3c68b0dea1b4a5d0c9b909852e7e3098ac4972b2e5424f4105820a042c04e869491c7034c0eb416593d221a453189f913b211c2037c8790536238c46e816500dd26664cc81ac951b2a344364b998f3631925cacb63105d2e4e63a8a26920311944804b9198ca129451c420d8a1608342644b8b90d629dc0978482913f298c4358a77025e227a5c4cb9716d52e1e4bf81de970b0b6c3338ae285eb2fd45fb82ef05ea220a373c871171a17fc37348e1873a238428b422390f2105c1114b7f8ac216c2229c28903fa0b7a0f7c86d03de114a5bec06716f7169c43844a998062f5452c8be9094e1f7c2544afd95fa11f254bc15112fe10ec470417f98da2a5c63740bd93661ac40bf4031809600c405e4a9395262aa25bbc98f0e0d033e0678ace960310ec5804b7592fe252a595cb2b093d2dce27c82de96e3023c50f4b6f88562a2a5b6c51703ad2dae5d68b3a913f18cc33445e382b2056c19e45d38ba6277a2dbc7970b6d09062f187f0830b09043a441838306227c0c24b698cd22ae25b3c9f913b211ea5b2c14710352d8e334875284430a2427c8220915f2e8c5d288af0e1222125b0c2db15c619a4179813a8efb2fd45fb89910ef923e625588f896431dcc2f34b139626211a3bec7810ef9063e59081aa831b06340c782d485032e8c1408ba4967b209c59e4b5f958200143834b2b958621b44f4886913f22d744ec8a25105e184c5574af997c22b444c68afd08fa17245668ae3111e2e6c57c8bb108a22ce45c088930dcf2e5c30842db95722b0c1c38acd1655088616f82db04421b9a05acaf908a1014e0328053016a01541a74b5d93d221a44fc89d90eb12d6e02a80610fad00f601d803c8b8f21a432585c696b3012c13b45a38b46127a4b3c967144d16de27885b696af11743674b2d8d22209c11f4a2998da2cb463742a1854228ea2dec5bd10d520765eb8be9145220745ff4b5580a20d3423580848e631cc419e4b31966221d25a9c845108d2d4615e82af0c81298643c882d14c12d3e3d884b70a49109e213848517c21da442b4b4d86461d0222dc45b0a5e14322a6c5e90ac615325a5c6910de101362f1804c936b29d44da886a9693055c2f281d703c512d62e285b0809b12d40264b47866e26ca4dac6b51369251e2508946968b1e5c34886cc968701f44bf4b4193220d3c5fa82f117ed2cfe0ac894a936b19a44ea8470936726cc4da4a2b97ea2fdc4c88a2b0cf91fc624b87f0967b1a4434e45c58b8a172c1b3496d811e25b258dc665089923e60d481950d6214a447c89b295832b640df8ada953f1ac44d684631207240c294494b811e1fe2111c29b07e9081610282230b65245e43c8295129516de48b845d090100d601a85b702112a1e144827894fb10ec1874a0f853e1c5c5074a178f2e285a524ca490a22118408149d783c207ac0ee46f390e212ec47c86f292f711741b3496983c207b40ee48b788d624ba431c5d30fe120763148bca8e630a8c398462790c6179a2e3c4a112822cdc0814207840e010419e44a996361e6c254897b150d11c654f89d708e1128e53e8a9f13ae171a213ca7d13ae2a7c45b84a312d2109c40e862718192ab658d84a88c2329f458d8610944f2c6c513484794fa211a245c9d7153e122a449ca7d1125186653e861881b7275c06d475993ae2a7c3ac448393ae2a7c241448594fa2a7c4eb88b709091ad64eb86b48b47275c54f85a2944b275c54f8a24888b275c54f8444881f275c207443393ae10ca334ca9f0cd111ee54f89d708f521ee54f887a80172a7c0058aad158115d658d85748bcf2c6c2f34b3b94fa2f0a555ca9f15552aa654f8aa8967329f45e24b378f2e118428549478f2e251a59ac17f0a49258e3068962966702443fc4b3181360ffc1b4409f813e1fe2226c4d30f6225344da4007953e29f44eb8007108e233c2264b2f8cce2b0a596ca97076e1fa2595cae5155e)))) (q (q (ReplayFast.packedGroup 6 0x21ac561843d00162de443489650c662a5455e8ad110fa15d444882410f2e2f2c2ff83bb0c1221d46268457104e1a441a18aeb154a1d045578497119628bc35c8c0b028509065f08bcb10ee0f4443885ff171a00bc5788b7914c610fc21e800b14ea29fc4b28633152a2af443e8575112221b45618ad1131a2bf42e4886918fa0354472806d194e0ea4120834304c2097c06a88e506d22904537424184c2097c531843f14ea29fc4f489650c662a5443480d515e20f445c688e510d62b0c4368aaf03c625fc5378ab7061a290456689f902ca302c047808b0a8a276458b8a1b016a2e0c5a082ee842311bc464402f90ee239410888750776026c1b5837901aa26a412f826103c625fc017894b11a6290421d8b5a84230904436887700da23941e8887110d20f54108828908da21e441385e50a7621aa108c69110d21e5c120886d10ee01b447283d110e221e441383d515d62a943a0849704220ef41dd860908ae1174245421188da03541f9879710d6197c438846f151e1bbc45b8211139a1a241a6453b88de1bbc3f888b7040e0d3446582530f7e08bc21086910f2e209c2f2886b0cbe11bc54786ef0fe222dc103821111b60d3417582530d2e28d43a4448b91961a543e782650a750906436886b10ee01b443c882710d218dc48987c104810dbe1dd809b081a0dba1bac34305120ddc1ba8b7c8913232c48944798e0e000c56041438c32317c561886d152a2adc4c68acd15fa15142e480b51736050c5c08bf517ee26445cb8781145a18421b4c87501220dac1b4837902ee1aaa236c24d1521050e5cd8bb115522fb430c8c5f112a229c1778b81016a20bc601866914b22a24545898f1472050c6328a291189118e2448478842321ac32f897308c61bbc2d982110da61a14028893a88032154331406d80da21d41a383bb16610fee2438be91176289a1f9c25b075101b643b83d310ee239403642a186ba0d6c1504241848224b21d1c4b10a3d0c2e0a68a3e85f707d422742f190562e7c228423f96ee1472119c46d14f501b6036830b0536106c200869110ee21a43cb858310b61a7402e823314760a8443583d110e211bc20086910f2e1a7411f83d50cca134c17883370a3a148c4d68b5109fa0d9c30488b1151d0bc618785168543145c48e423391a602fa103c86b08de1adc5e0413d847e0bec32040a182e2122a036c8690f2e21b4435869110ee0f541e88871040e096c12683a304c224cc119841704462bec51f8aa50c821a7424b806d0cbe11bc2da88cb0f1e13c437986d316a225ea036c9330536105c1fb83f907f6097c1cf83a307a221c41e7891d12f2078c5208301157e0df4050806d05be0424178813c8467104441383ef07e62cf4153420790ee0f4443888690f2e21b4435869107aa105c15082230536209c5e189290cbe081c41387970d2203440ac83a9147e182455286410d3a115c5e28a2e840f0bdc23784d3048216d44db88cb0dda0cdc30382070dea08cc36b8b70840f105c1e883d50de608bc103804101b20a8a494c223104e105c1e888710f2e21ac34883d5123a03540aa834109ae01ec33583a9147e23e4151846f0c121a74099878f08ae2f12376c86b0cbe1bb4529813312520eec3c74bc5892e232a5e1c86b0d6e1aec2b48bc308de1fc45e04bc3923a145c1ce87f106992f064f2892d0ddd198e2758662977f2ffc252430b90ee0f4c1854bbd83e22b725ddc81d09492e4632384c892db18545cd42a391ca0ea4151896c96ef1a6c49647318d4a1cc216bc06705ad25de496897696df03444a5430b861621dc1e8887086170c2c4348b6f10ed2dc6129892c96df239435c822310aa1e42517c3bd07820eec3e7869504ca0bea4b6c3bd0da9216e068896c8f1f21ac3c5c561049216c413384e28b07100c146858289df2e3c4388b83165a2e5c5bc827b16d5124e03382dc861721dc4348a2f10ee03543c78691123a2edc0aa849300f601f4185830d03ea1a941f783a913520ef436686d509de055443583d507a221c43c58b1d08de1bd427e86b110b6092414a880b0d2928be35c83d110e11ab620888270fa10a8e1e088e507521ab406c82a314760cf22e8c5d112c617c21f7c411104e0fba249c24d00f601f43528a9088eb11d424949178a2e246a2e1c4970d3908161028366870f0e1c05a45c18b82170c44248e790d21e5c22b8a2e852b245c4738294962f1d4c58882f3162d2db6219863296c32e6c59fcbb1155112a614d84a88b2b0a9c23b4295852a16522a2cb8516c22b8c334800516ed101662a8c6318ee1d4420284750a8a124a4fec0c713f92cf61bd8b3e85df2e6c5d88893112a0bba513ca2717fe2e4463a44a9882e0fb217bc46f0cd6226a177cb9715522dac5f684a8827b0bdc177813c964331546318c770ea2101424484790a8b2c842a28c7118e60e44626885896772de45964b39955e2adc3a78b84966f2fbc601413f951204fc5454b2d8e8a2dac59d85ff171e2112512caaf09062c445978a24835706ac26cc0670ae5013626c804c837b2b6456d81c303792c5e5318b11144a261c57fcb6f151128b66368a2d18dd2a8e54485c515151806196860092f3078c59f8b6c802b00540068aa2921f1e4c4bc48b78d76134445b4579829e17a42bc4887868a0544487448f910e123a216c42d091d222644388888aeb) (q (ReplayFast.packedGroup 6 0x61426442f189060bc233cc86b10ee032c41388750776142233bc877067e221c334c8d312bd142643b833f07a60eba151cb790545114602c87d6881304ac01b811e87870f0c204442392ca219c53f8a930c6619a459c8aaf09061144597882a882b0eec4ee409784ae025a198c8690f2e117c284427590f2209c13a432781c20eaa14ec67715910a0e384832684ef199436d4097812e0cfc4b8427591961522051c331082a1dfa04bc32d053a21e443a882712e20d5c04b86790f6e244c43684230a92055c14183db045a0d541a980af03e2241c43680a3034e09dc032827500720cf233cc97110d20a7443c8283012e0a7c389871f0e3a24442b4886d028e07c4051832d07b608b41aa8353083e2c045ac803904e915a633085e50dd913be2b88548853b0d44450428390ea1fbc34888690f2e117c365864d0cf2134c11e828306a225c2141c879104e01d43e0813312221b5a140c1b5050606e2134c0650ad1037e0f6896081672dac277828101662b0458840978e46025c48680e301be10ea04bc70110f21c8c3b9809706aa0a7421d858307b6095c1d5832d007208b413a835710d21934269826900e91dce391825707b6281c31a80df08751c8e4b882570e0221e442a832d061e284203ac8750d2201d2385c79714951c061a889708dff12dc436450d90f2176c42a84fa863b107419a407590d20c7422f850c806301d401846f38f2e117c2bb448990f2209c24446ed8c9a29422a9c8750fde154c3e1851a8dcf21e42f28a668d871b0c3c846d790ea155c3dc82670b350c7622f879710ea209c3f789090e461b2c18e86b0808b032c022458381c6160a366c15901891a2e0978a92864f1c2c4424139827231b210ec21d064d198e01d851e8c23032c577460782b2056c3d0460390da106405781a6835f21b420c81ae8bcf0f0421b45b38cc20ff2252cbe1103a21740d684a50bcd160e06f833c86330cb418c4569836a01a22afcb8d10e222444468ba3174a1c045cd86ff0b921c1c2a2cae308f906fe30d8a85037d14ee2e48b6089bb2e6c1b444c38abe153c53c44b982e215642e844b590d21174297880086d32f841b4448b90d21374473446d896e180a1eac66113650ede1ea8876805f00bc1e98876873f2484581438b9762224a1bcc9e910d227e45ae89d91622184c5124375944a1d643098b1086d70bdc53b436990e22de42ff8b811762224c37342fd877609060f1824085df0d2c28b42d1877a0f0434886cc85571f1436642a390e22e342ff8b528483026c0844207930e022e1798afe805f022c01782410556105c1fa88e510ed022e436802f0716022c435871f0e3a21dc1e88871040e24b423786ef141a16d44344241848221c41e8887684a7267c1db8a82848321b4017838b011621e4103871f10d61c74496846f0dde2d54506845710d1081e38f820682d71e5c22b8576811721a443b88e5044605ac43a8691011621dc472814307a221c406a8797005e0aac1c5886b10da249438f880f123a078c03d866b09ae23e4237878f0266090412d88e113c9090643b82a31032023c469416b8682022e04588e510ed050e236887681171e5c0458c4d10ea00bc43c871317c21c5c605871d0e3e329c578838b14c610fc53a8a7f10d62b0c436843d001621dc63e83d101aa11b44388b8d16f217fc4fc866b13b211bc2198633152a2af4568887d131a15d457e88910b922e6c5d8889303c6050c0eb84d713d2059447c882f157202d45c08b9716d62aac5f6889910ba229c52c8a39155a314c0d6881d108e211458b8aaf0c2626ec4fb8c5f15f1050e43b887502a6054446983a9152e0ef41b888cb069a146c12286ee8117050c43b88e501aa0eec036816b00f6145c048836b06f2022a0b5c87711ca26a413083bb01aa01b453741438286239443b4143871621ac436887712a226a406a83bb08da21c412d825f04c21e5c34881e314de026c4bf8819021219ac26b85170d561bd447c846f016212d2041c083097100be4348877005e21b443583d105ee21c2045c87701aa0ea412f826116ea234a041c68b0e8101b612f8349075100be43b88e508da2de40a1887707a221c42ff8c7d005e03545788b8d00da21e41ea8a63087e29d453f886b158621b421e800b051221a43cb89650c662a5455e8ad110fa26342ba8afd112217245cd8bb11126022c1de839f0776182451d887508c2117422b88270d22090443b83bb10ea1a4443c882710d20f4443887970c12115c2308289073e28ec43680d5079e278c3b981e301060eec43a866b09ae145c47c839d0986232c4f28a2e8107173c0eb81f502e605dc0b5817506ea042c168808306361a8c20982fc84832abc55b8acd0a8a02d45c08b9705de17ac2f485691692232c4f289c504a61a0c33584d70f9e1b54132824085df21d43488c4d051217fc653887917c221ac62f82ef10ea209c435866b09ae145c47c839d08de1fc446589e50f1e16da177c5cf14de07d401582ef0d72233437a803b03ea21d441384d50fe21eb44d988cb0f1d0bbe605830f0c22169c25589f68117050c43b802f01aa239404583a884831b5c4d9408b84c2097c14480d511ca078c537897f14820c04047808b16de286c1be837b16e5050e43b88e508da21dc1e888710bfe31f40178af1171a01b4653887917c2298c21f8a7514fe) (ReplayFast.packedGroup 6 0x7ee0fd84b88993052c458417b82f621a202dc05b10e50f361dd83cc808b011443b4327864e21da263c4d304ed08ce2c382328953091c2f34295852a21e21f8c4a910f101b6036887687db21e42fb83ec874b21e43de89270a910e863128878850f1cb436d41bf8c3a06fa026c715009909961438bf482fb1d24308402182c2275a00ec01d003204ea00fc021003e04ea029c05310ed05ee2988b9080df13240f48a4880a70994435830d04be09842ae826104be09941818309061a014c130825f0d5e131a029c87911ba01bc20d8163074a0e8435283f100ca1f5c029805d02fa05ec28a8a1a80a701943eb805d10f2106c1f8841110ea21ac2cf817b10e623bc28a86a90e1e014a2aec98112dd131e42d8257061a096c469806510aa21c43d684eb13ea1cfc4394265861a096c43b825704be09844388981098e157442a846f0f5a13ac13289f510e621a4456839d0e7e234a456c8550b6a22b2462c4f91139157643b830d04c2097c06a8a6e897f2a6c1a6855d097d0d7e1af8518898f21dc130825f13020c2426348b180ca1cfa456c429159100a6139802904e122a63218870876321dc31a88ad0761227e58c81fc8c8721dc2a483570c8522361dc8674908f208c56544ef89de21e2422c123004e23423b7c25b0ee10f163b787a307890e362ae854f12ed0dbe1a38948830301640a5818084270cfc1a7838d04260dba185c41906150a1e5fb8991050d149e3588367095a149a417ca1113b5202e2ed88290f7920260708a111361200612b8870882b0cfc12b84148fff26ec1b347b9842e2c9a368c8f30da11ede01d854685970d9c3508b56804f048c013811a823b22a408e405b80b60ba416546e78dce21e23c0c87910aa1c84373c6e7125628123bfc5db10521efa19dc827067510e6438832d08711dd606583aa8ee7051c0f186a68ee30ef41d44749952616fc538472f94320ea2391c8710d722eaa384c7a10cad1c063b8877511091ba6210883f07d91b6e2f589de8d9321a43c989ba8a1f143c091802713451a7622380b4894b22ec252468b980206b213ec27d037119e62ad8a08881321ac06583db081119b635c89f48c23219c4358a7714fe1a2a285cab714262b4c4c644c3807611bc21c448d861e135c43444838cd6135423788c889030404261444792ca219c53f8a93157211ec500842286ff08ac1a9837e879b0ef428d436990ee032c1dd806c867721e442a87170a9109ae22f87ef0b35099603386c684c721b43308842846326e4536418584860d32093c87701960f34030c3b50755015643484d30cf2120c0c286db10aa302c48a8853109e0cec1188265171a21c42ff8a63087e10f4435812f14ee29fc5498abd12ca227c55c8ad30cda002c43e8877049a2de4444889110ea1a44434879704b61b5c4fb825f04c2329c0658c7d18be0f4c1b487bf07ca0ef43f5877706aa234c02a88690f2e21d43488c4d00c20e4c43888690ab2098c2a78aaf16722b6c23e848109ba176441b834d08ae26e4400406189c609ac56d8447155e2ce423e848109ba20fc436891680ab13c41b38765000a1fec0938055087601844bf8a4c84cb0cec0c28679122a21ac2468855122a19e4241818514c621ac53b812f10ee032c4f48965113e1b6c19d823110e217fc5c68ca7087e10f453f8a93157a2ae4569866d10d21e5c43a8691189a002c43e87fd04ca21a43cb88770196117430483d3075509964fb826507a621aa132c6110c6a0eac5bc83bd0c12222434a87cf18be224413286ed06aa0d9c19189e30e922ce427e847d1416142c41f886d122d142e42a8c0b18fa13744fc8422891b1efc1ab863c890320ac3a9891715850f9634a87cf04ca12021b4c87707a61a443cb824d01960d5c3bb83bd02d6232c24b848d0d3a019c3fb423190d21e5c43a869110d621dc06583db04ae184431a83ab06ae0ef43df86950f9e09941b4823107c90da6435887704ae0f6c43486910fd20d9c19184210e820da441f886d015e08b41c043e588ba1b2a1b4ca69065a0a2415c83168677298c4358a77025e21dc0658679090627a44b2889f030a1b6c653843f14fe2a4c55c88690f2e21546058c7d122a214c42788090ffe27e45b384b513b21c2443a88690f2e12d44fb871314c610fc21e886b025e29dc53f8a93157a259444f8ab915a619b434880cb001621f412d8257049a21c45c68b790bfe2224448833b10d21e5c43a869108ae2bcc28588010df213c439789b90fc61ba41f2433b941a2e1423e85c917360cec434879710ea1be4278854f09c6146c3f186c90e010cee36a8765077a1fac19d809d0206078a19dc86913b21e5c4f48c4d09c6317c1b484230f3e0cec22347098e12283c1ed863514211c2643a89f70e26298c21f843d10d604bc53b8a7f15262af44f48965113e2ae4569866d10d21a446268877019631f4005887d10e22e342ff83d30c220eac5bc83bd111205ac62f8891141a2e1423e84dd0d2a155421144dd971a185426e433b867626e2380c9b910011ba613186e88ddb21dc1a9863c8db721a43cb88ed09a621a20c2c8690f2e120c43a86910cf2203436d84d303091b6e4058869090619e44358877019621d434888770c7e0f4c1a8825b04ae09343bb8871077a1a543e782650b6d1b5e37d8a5e890721ac43b80cb077614220c2c869093a))) (q (q (ReplayFast.packedGroup 6 0x31340e98c7d0832050c4388b8d16f215cc237869700e623442ff888900ce08dc3598707181622444fb8aa310b6031456182db14ea11f43ac882b09ba329c14d88dd05aa1044180877111550a960008517015a09b4152809310ea1f04054866510d201ec0e981d1039613b431b885310ee284420c887108de1a5c03985230d66158428283af074e0ef4455861d0df2211a2c5c8690bca19940a08067123e15cc01d843910ed15b61ab83a88a1f24442b444d985122312055ca11083102a6435887714220f4c0e9863510d621dc50883d303a607440e58a41015602a41d740ad815a284443b44c18c9e213c34943ed8d2205aa1a5ca7710d6298c1a5423f8d6208fa192c257121d087620b8a3c835f17e443c40ad83a20fc40d7887110ee02b443581d3043a1634237851c849f0274519892b0fa508760d7887110ee02b4435825b043a11bc49a421d835e02b4435825b0b1621a44388877012621d40e981d1039613b41d783bd04661be437a807b148215cc1ce8073127619941ea84b10a3a148c465834d0fea211c34388aa835f074c20c41238432087419241098e321fc2056c87703a2257c0628a408153048c07787f880e721b420f81411276019c2b6850e80932114039886910ee02a443680ad03a607440e584ed12be0f4c52083af143e0124077862480e721a443580ad108a074c276804990ee1994050841910e22c6c3d8846f03521a6428e851304b61632013c86d015e009c0d786030092236a038c07100e6042211fc64b048102a627681d103a6024c43a8845015a08fc43480a9049e01ec0e58877083221c455f893b0cd221aa127c66110e6240c35685de815321140e984ed07da0744422823f10e61c4c330886900fa02b4049887509da25c4438824f073a02a21f6c86b12b61064438423f89da0744422823f07da130443881cb03a62afc302803b10d6198425b873f02360f4c43b44c1908a074c20c44778d1a187220cc87707a2095c31a423f89da02b4317823f0bc2179443c884503a2024c43a8869049e21c40e9887704ae195a127c4b710e6181405e846b0d1e1d9c26086ad0e8108fe42281d10bca21e420187d0815b21dc11f8871015a21b442281d1039613b403e8abf0c0a00ec235824f148e00044638516849f21b425b866104c6093c43c86e912760a9a11fc1d3108a21dc1e882570c6902b6434892f108a024c43a81d3015a106403d88770f6211bc3328573096611dc4af86350b1a092c1e8823e88ef21dc12d88d30b6a0e741a688cb0a9622c220cc84503a607440e5886b12be21dc31283d3075e01ec46980ef143d02b642281d108ee1064056892e883321ac183895e815b21e420c884503a2072c03e8595157e02b43d884d9034d24be49788768b2b165443c492f90e221140e9825707a218d248cc03b016216ac4ac427793f2246413b8164908b284443b47a38a661e8c292459b8ab6166a380c87910aa1c8433945098eb2199c41544238e022fda1a5c12f08450d2604d8a1a84430cb411041b1908a06c2049c09310ee0d241a5851686bf295c43542418936087a049c92f10d221dc4d481d303a2072c27683070602290412b887112760d7c435866501261fe450f80b110da23e43b583bb0a7216c43bb824106fa0dec025842a86bf21dc06e850907a602ac1af492f90ee26a40e981d1039613b4520825710d221c43d88943125e16ca4a1c92110d924ee01d846f118d24be17b8b2892531c9c4a1420f841e145a487c32d121d0b3e4398289059d249e1968b4710e1027e54f8ab102050236046809e9243024c50f491994ee21ac43489e913b22c8a1e0c351078108165478204922b19942758210921b0d344f28232920b246436748f5879207f2479c33f0eed143e43580af07a60dfc03185830a1d1bc620f8a1c84770cdc3d68314846b08ec11a86f08c0b1ec42d9438987a20d441c444cb882e132a2fcc4170bf108e630282390a0123be27587ad046d239e43b80d50ed5239612d83a88a3302ac28c43d7865a2dea198c8691282194c25089050661028e0f983d70145228643b87a11141238643b87a10c69237620383f6800719d4001826491b72114052834e8eeb1f3c1de877491a31eb435c8ac8919307d432f81d891670ef41db83ae874b0e9443c48b18d3604d21e0c3c111610fb6210883f07d922c612389da913715e41a6484190f21c7413a483390f21c4c13a43a5919620a41d2482f89a621a233cc7ef0cf11f5e3eb88788da72464369481983c62e1a400c3bb0a11180612b86008faf0d4412f8261080e0fc23e6c33d0f1a2cca3ccc8790e2e09d237fc87704ae139a1f0c9e507c1147e0fa81f10dfe147a3a4c1d5158e07d444d886c8cf319e443a407980c601e239fc0b1015e140238ac24313c9005e0f180168e1f1e5c41987ed0c9e1f3236dc87707a60d441d746d1883e2c02357c87706aa18d2336c7ad0cd91aa643c835104451a7624a821e8c4b21ac1e989ec8c3b1b4436a4431865e10c2308c033067917de43c8a0d14c110e640084388bcf1aec497442f885e21c22cfc667130e21b22aec1e90c96075a225c44b151210f421f8a6311662a2a1f2c42110810c9643987990649085610a83e485e30bc4211408390e61e5c041454991ea2062185c3510615111e12b882e888b111422344b9888a1a72059c0b310e1) (ReplayFast.packedGroup 6 0xf614f871700420e7401e803f00fe031c03a880f075221a406383cd013a1e5c304846103c60554227810b021a24f203fc871065a180421b836f07b612a418b807b00fa145c1df8731044e0afc13980c90172048a01fc39d06b6145c48e403d80420e74407886b10ee035401e846f06a22474520803f0b1a1bbc4368161089e07d41af8243079a0ea201ec87700420e7438b8713053e21c4196860104ae01ec03e8517062e1cc411382bf10e2095c19680d5082e10e41e083d1082a026410c8029007900fe12283cd075100f610d803f0079008643b8021141a203c492871f0e3a028c03f80d503ea2eda03fc869010a11ac1a8886d099e26dc4d4807e814721c412b84e680ff0f2c235835113ca063c03f408588d60d4406a886d04b60934434879708ae133c3048a21068201fc1db83ae80ff1e5c22b860910ea1a441f38af30f1e04ca010ca0d06e21c5c03a880d0e261c7c38e829f0836058443b80d50042028c531843f087a27e42198a71157a059455c8aa1001621f45788afd091e01fc62f894710d2133c6058c4d10ea0d4443489d913d203544fc816115e22f842ff89e50f2e115c3488a2105a231f40a1867b07ce181c5bc8ba7171a29d44fb85c9154622445cd84b917622e044498b9716d62aac5f688a3114e12941518a25160e0212051c871065a18040518257062e01ec35283f701aa270c22380e501861a8a042c86909421e5c22b83a90a7e29042ae407f81aa2ef44354075901e1c7404280d7141a091c43b845900fe21a426780750542050a03ac94700e9091e38b8871048e132a06bc0850aa6251c43b4085810a154c1a0408590da203438f871d141a0214506880f0d6601fc43b4085810a21a406b825b0e16093443b40d790ea21dc12d837101aa097c203834710d2143c1c7844f10d6164c2e54085901e1c7c38e80851222035c2c88877079a0a841d44085941a1c740428717101e249414f832d062e1234434845b13c21154478853f127e017439a81e302aa262c43a89090fd20e2443b408590e202144344593822625e2042c46b099e179a03fc5990b2e164c0f4837101aa0f3403f816907d6059c46983a880ff075c03f807b0d4a0ea412d825717520212359c64d10d1132e14f8871065a21dc12b848d062e278443488f108be203c49286b302aa0a7c1ff84ca8d6721d434887ef115604cc36546ad853626722cec4f10da60b6a14bc411104e16741fb405f92461f3202bc05700be0a5c0af8a4c8d1f20d45a5466990f21c4c41f83a089d713ac42a866c8caf0a6c26545cb8776032c3bb423d90d2117c11e426795122a2c00e8a290b9606de097886a80f306dc174807884a309441338702827b22ac09e464f8842105c3df41cb86fe072a319c3d311e5100e201835107ed18be2c28a9c8c3721b433585630885183643c87270dcd139627284b1042102a63d480a88bd717ac3f846078f2e1b5a301c79710d1102e3f7896a87cf21dc06586da83cf102c0f3832107cd17e60e983188bc30cdc3d683168b2b0d442ca45bd8f1a253a145c25f051516d64c08acf067916560aa821c8b1729944e9451191fa1442236c8750aaa23da233c5bd1216119a013c86b10da0f4c01343cb90ee093446a41bb8c3606ec43642ed97ea1de45fb421d851a087208ec11d0235091e43b824709cd05160a282ec80c30f2c030427f84fe09f221ac871065a10d20dfc1bf107e11b2295c3570c79148e36085b485cb19ac291429185221c5c172889c8a03019c21085008a4711bc3d6893089ff21ac53a85bf055d13b62858afc89bb078c47144c5819628da0c3c3c9079e220a038c09500e2061a25ec9b50ea50b96172887287d30d5c21083e9074109de323864f1109009643488750f2e1a4447684b511560d9a011c0250045074e25e81d310ee09dc1e88634897b284443b4265964e21d205bc88d04c9009e43584c509fe02dc013442388462fd21acc3590d991006445888f119e2e6a1fec9650c650ac6438886b08de19ac49882b087e3181c27343a3896e1ec429541fb8c96128441a81fa871b1e4c35c835c85b3183438882d886bb266c4c382db89e20b665ab89a0858b2a3405a40bb8dae1bec22e89048133026405d82de855f29fc549405180a20e8c1a642ad820204a40a785ed0719063e1db83b080d301a40c742a585be0b6419b891e84ef095c43b41eb83d607cc441426d88de1ed43fa851c849f1ae420041cb90b60cf20becad115cd03363ee87e3110902b64388b8d0bfe2e22054c66b07f9008e011827080e721dc039887901520d741ad8516815307441f880738152074c03988771422106443880cd02820edc43b80a900e628440e9841910e203340a083d3125a13b4332846f046e148c43480ad012605f410282b1055e0b143b781cb03a610644388869012621d43e1890c83971f4c121890c8373093c43a414190d2074c0a0863482fb24b40e98a11083221c4332886906be257c0a0ca41073a2432066c8690152074c43b8a11083221c42b9806700f601f402481d1039612c443684bd0282107c5208a1d075218d41978329019a0efc0dc407390ee28444f4896510ce10f44fc886913b2036c0be8abd09da072c0e88093009202b4054807d00f6000428b858b054a09dc55c8aa1098e298c15688750f82280c62f826d001621f433289ad045e)) (q (ReplayFast.packedGroup 6 0x20bc36488fb13ee1e4c325885516f2176c62f812f086231345f0886d15860084309888908e22b342a2836f0d6e13ac1278bcd0e5a1cac30c8645112a29dc63e859316ba14ec5d68bed170216540568ca707f51ade43889708d6721cc38b83428a3321dc3eb863c86c714641b180dc886321dc0708800844b1c5c3c841f990ea21dc1e9817c82c307e4218403d844a0582005c00b007914ee5bc8871171a17fc29d46ad8cc2134c0fd88f90b6d16065c080ac8aff21d43f7857f0b02271234ec41f10e210e4116832d00722c0225dc79d063e1adc4a2423f8dea1a5c25d420d90d2192c250879703f608320cac86909a6065411f44c597c221741db8bec87bf2f8444c889517da18a45e583c0876f0e3c26283b685db1b8417683de8b8304e427f888487f72f845ea885d07f50f7e2e083de838331b46378139132628b44fb87e70fca26e41748465124e0704409468f971a21c44b6868e8d27019c4374519868a1462308c9830c21139e14d829f1225126638f849883772b6c0dd8ad882e305b40b88a828037006400d84e68d1f17fc59f467b919619a233cc71704ae190a306c8790bb618341d2467190ee0f4c19f817c89db232c09e420b96f22cec3a283b6835b13b40d642038416080c365437594c60dd231fc86111a514de3f488ea8a4b14dc292450d86ae1432319c32d04ae188a317c03b016216ac090461597260512219ca7f0865180e12d83110aed08fe0d4823e844f2b14113886c8bc7258c2f1460183e201240ef45eb8bd6184c2a245eb96d210022f3cc6d18de04e43f287948b27095c2c945e38e1a0d9a2ecc64b109e209434945638f3a158a2ebc4e110aa16d21e0cb810781089e5b482268b971ccc3cf43c187120f021a3c877068e269a2e4caf103a5170e3c98429049d148635b85208b6b1c8404244738cca24da238c9f910d227a42de85b509a62764097843316d22adc14886b5155e298c2398a7687c329d443583e10d6a11c22dec3e10a0916e636f8017103d141653a886b13f221a44f489d90d6a14122dac86913d2276406d459b90da2b143338b948007000c6294227959a05163338ae881a32abc21e401390ee004c00780d1044d04ee5448a8b027e051409d45998c961a722cbc021155e142a2c9c87707b60ec22c8c3ff0cae24cc32b80010bc6161e1dd80d913e508fe11f88688ac708f433840858f2602122aec1f50cc207522a9c0df0b9d0dd61ba82a2851f0a3c570454f8cc21f5229fca450541148634385d8814711bc05189368a231e5c57545098776286a282c9f9102e11c227fcc6d0fca31ba276cbe11039139e4cf88d887530e2c26283a8899709b427f8a6287c329d41f043c1967e0f04262c8cf172d0d260f18348895303540f181de88a301941478450894b21cc38f85c2892707d433281d4890303a4016447d867e0f4412b83b088e32da44ea829088cf161438d445b90ee234c31f445590ee234c4d4444b83ba2d0c2e744478a52255424944458dca1b7436a426d84da2a4c54a88b507f9047608e886a887b2e4c57480b5080f199c2034003835a000c5ff443793f2276435a4433825e2a4a142cba110d10a060978b6284fb031c5de422986a608a44e841b584fa0a140da427d84fa0a02216c2e51425101e5618b62826b279409a440190da2b1433383f9959a15121fbca1710e50f9e3e487cb0aed091e1238a93152a22d45b643e1804e29fc54a84ff14c62db21cfc39f10e506de1488b6914c616fc0db439f8d2220d41cf834280d321ec034407585a20b9443e8a1300e90b6630782d881b7009c06d43c197662aa21dbcbb315550ea65d98892871f2ec455543898c2a2e721b7c5c908010d6e572847c816b2b9405a433b88962af2005c44b00150bc621e8aba85cb10f455e42d1887a002a156c4710e9d0a862388752852311c455c426d92ca1ca2128c96510cd091e21987288473111428442338bae18ba069c0d30b69089e2de88768437053c1f042198e1221da102c44505e108062f4848083d7215452d418f8d1e21ca0bec5cb10ed05e626a82e480c3018443b416588ce21aa0b1c4c510d505863908290829318cc43b4143867621e20a0c80b10f1048e0a48920821b19e443a410b825a2102072c77f10f1035e38f85ea8193144443440c384da21c2060c7c3055902e635d8232814708dc102409d8af614842cd40858d7227c203fc7270d7901a643e806880eb2bf4216406989da10b201fc29f049d00f64368ac50cce21fa013c43310cd00864368ac30c2605f200bc03d0e260084402880f10221c5c38f871d053e01d443b8351007e21dc1a8801703ea1984332886b019618f40b18026802f005c43b803b08de2a0200bc39d10ee0d4420b8017073a21dc1bf8916802f21ac2c280d50d5a0584034887706a21ab44358585073a105c1e683bf076a090c1af85050b1a050400b83f911a607ac032832901820c52034c3a9075e234c1db8065017e1bbc0bc8068807f21b4330803f10da198443b835104b6093403f8877049a096c1a883d307ce172c1e683bd10ea090c2a782390b6e21a203fc86b0b0a11bc06a85630dde16e411c876b116609442db886880eb21dc01e8021141a01d42c3820110d60f9c301860880eb22dc434403f8c7a0ec443583b70b0a158c1af403d8dfe21c2010c87700420e7401e8a411239) (ReplayFast.packedGroup 6 0xbe60f182f8828b0514103400f90e22afc185886c801b003400788d3074d1b4e43b887310ea103400a836d90ea026c1dd80d5067e11541d7815106d91b3631485ea840f2b0c566886d15d2081c21e44cb84a2132a360ca59094e12645cc846d18ea128e25184748bc321e439588148b3321e441f8aa68867317c1ca859886770cec509428f867a0a3c58f436b97c218a42f0402793f2009c219836b0bc51af662f8875189e0e442b146bb971a2de458282790d2d11462288763087e11d2356c38704f117e615185f88d2f2e041ef84c50ad5178644a85e08d272fa459b8681977e121c2b145cb96f22f844388279170219cc1d484c508f6172a108c66b042110163d684d513650f8e4618404866b0f8c0fb83348a4b2d4c42543c78fb60f1a28fc4ab0a490a0e14186ce89d31ec4274846b0a3d19ce2ff838e8c9317fc1c54627872231322fcc8490921000e62f8c7518ee31b4637899318c60e6c00145e1914e17822fbc629112e2cdc2e5c4870b95166645d859888c711b423145eb912e2cdc2b542af825e0aba2f1c12f01b514de46185368a2311b42884515914e14ec45d897508da296436285148bc325d42e545d1971a21c42ff88908b9722ec52c859988da164e362846388c6161e63a84a286d70dac4f54581912a15fe4ba856b914e29642b1c8bb0d8a14de236851598ea144623a84a38ea210fa242c4851802128a248cbff092113ee42c8c7289331e6c45f44818f36319a23dcbed11310b46168887e88e30b4443e446d994e217a228cca710c910fe6538626863f0c7c2b140a3814621aa218c53710e90276324809c883b003c5ba4161883a058211fc23f10e10fee065880087f3164c43b43a78b0e21da13fc51110e506d613f81b484671994119421b825a086a12ec25d09010d160a58450855b27cc43b41e785220ab2092c3bf03cd048e1a2812282170494085429184da0a420c7c66109a6063a06dc0db15250e8e45589be84f32de42c0420d96762f52100c8710f6214720fcc79305b5069e43c85db0749063e232852f074501964368ac30c260fe202ac87700ca0154436835306aa245a02ac06510ee0154330886909a60cfc43a855b0c920d4443c85db10520d5c08687ef12821a343438873031e021c508828910e211640d3886909a612542cc852f0ba1069e48889c50402178c49389bb13c20c520c7c8690bb6215428a84951149015643b882f00ca0d4443c833f10ea21a4508818f10ee01941aa835307f621dc0d3806514222a1c434808710e20e9c31b88b706a221e4429833f189a302c3148be10bfe2e34531843f05a227a413682e510fa27644fc829115422de44448891161204bc1aa835304f217ac582838b112a229c0ca864b105e329c43a835718be07e451c8a5918062fb429d8bcd00aa12641068467069a283409a43fb922e21b20c7c87306861c7c4348873094221dc032835110f20cfc43a882906ae065448d848b0f2e063c43683f7041a0c8c23641358d2e04d21d3c06510ee0cfc62681a7181618a45f08a11150e021c43885ff171a298c21f82d113d209b4172887d10d227644fc829115422de44448891161204bc1aa835304f217ac582838b112a229c417835110f2176c43a882906ae1ef41d3887700ca0d4443c833f10ea20a42ed83570f7a19cc434882f06a60d54250848b0d221e5c2e5870f02f617dc2998265122e1fac2b543a7979a14ec5f68c0314b228e41d38ca710f220f462f81f8874f245c436427994c609b41488acd122e2b0a0fcc661032a21c4144886910ea09e414487ed03f109e62ec81f998fa07044b341a7879621dc0328a1116f207e443b806506a221e42ed835710aa13ec439862917c22f34531843f13d209b4172886913b227e41488aa105a221f4584812f105e19cc396864b0e56191453b847b0bd6123c1b78619112a1e0c508833f10ea065436489f7053e20a455a8ca7189a0384309866118be31f413c891b15862d745d681a717020f040fb81ed17da0fec056822d04ae0cb403085f90642114a13cc871087208b4349866283f3246c43641a790ee0194508882f06a221e42ed88550ce61cb4325872b0c8a0a7c1ab84fb10e60cfc43a835307a60384340881909520dc4130803302ea05dc2e18b0b09f21ee416440fb84f209340d3408783a618ca032c87700ca09344af406590ee0f4c04380e10c7a0ebc07d80651482074406e406590ee18f412f8065010e21dc1e980e110d2117c417894110e60ebc07d863d04be098412d859310e207e43f783a71052156c218819508b219843fb897f00ce037459a88d30a5e0e4c205857f138a232c4e3820080cb019443643a790ee1f5c4af41a7863e01ce2f08072810f21dc07083d3074e069c238887706fe074428b808f010d069e238891a80cb02bc20f81f107a603844af83af04c226040d381df00ca03dc47488d288e321dc0fc847110da25c443885ff171a298c21f82d11586184c43f80e107a61adc6058b7918be20bc0978431189a2f8443489e904da0b94010888911222c24330819516d22b342a28b05071631f44af825b0d5a21cc5e686290a7622545f688a71806296451c85950fee329c0338967166a14bc4fb46b7877a0eba28cc5450a7511c623881ff10e21eb4039891a88e3298c21f82d104da0b9443e81f90a3221a4359862910ee))))) (q (q (q (ReplayFast.packedGroup 6 0x21b40618145028e2b743188b83054609e402781f504162f5c62684508a2b302c4f48251155e0bc4265850b15e22bf45c68b79160a01a42e888710bfe0e2c2ca8629156e29d4435886910ea313c1c889f905ee27644368ac50d6a15f462f8667159a2eb45888279054619cc5eb8c7d0bd5005643a840d00290db634887ef0de5005600a836c801b21dc354800d10ed13964f4853e83131eb435c88ac801b0f2c006400f8a8a0bcc0c4400d90d621c4369800f10d200343c986b901aa02ec05c851510d20034438800f10d61394369451590da014c15683bd08de19942e188ef01822682281c3bd055913962f2865f0d721e4c05c885509c22c7447c84e50b86053c20ec0c10c8a140c2ce41898a8a0d6c4c38aff16c5059619f804f02a21b5207dc97514b2129c424885717d21f7c62a848118be020459040c390da199c5628aaf13d214fc5884009907a0022006c00f10e621c414480fb01862f84439862918162f345c68871155e27a42658ab704a20bc4285847114ea21ac4348b790bfe22244488619112a166c439859502ca2b0c42d866714ea27a44fc886913b21ad4007886b0cbe134c438846f136e21cc31480c317c22f341288aaf05e2132c285847116f222245c685ff1122186444a86d30512302c55b81e301aa051c3b98189081a0a2c00a800d01a5062662688a70312134c435865f10e231f45f08c0b0b7e15ec2b48b9310a6213c62f8545038214520c4ca6303ce151429d897514b210743ef8be917aa09e41028a89003a2a8c57f800500ae14440c4459b90da2b142008667159a14ec4ba89f913b21ad42be8bad04f22f545f487df18160c2c63e8c5f042515f65b189d50541144646980ef0559059655789e909962adc5668a7513f221a44ec86b5001e21ac32f84d310e211bc4db88730c52030c5f08bcd04a20bc4285847116f222245c685ff1122186444a86d318fa0a24605851101aa21ac32f84d310e211bc4db8c7d17c2302c2df857b0ad22d8c429884f18be0d6c0e0853b12ea15ac62683bb067e239c1f981648a23298c150835b0a7625d452c84a7094609e45ea8be90fbe0a3c626828b001a25fc02744dd8546022e1bc808b1621128e5578a7510d62eb4045820488c72abc13389f716c60e562cf8b10818721cc438886b10d2030c18582f710d9030e434886b0da6003c06140038fbe000a038c7df00e1030e43880b90a4215c402489c105ee21b40a384a903ea11bc3d889370ade1d843af84b30eae080406188cb0fe6211c3df407180062e6462683910a6d000e62984810102000c288404f81aa078c20683bb00e2013a14acbd50d99003e007887310f2055414a4349828e145c1ca400f8796003a109ca59094e1b04313828e809f03540f1809b0692013c109442391961a0a20ecc7d051e21da1e4c0e7142a145c1a243af890212642314395899213720d2c8570555051610381450c2a27540f3413b90d62c94438400f801e21da040cc5f1185003e0408c4d13d2094455782f10996142c5788afd179a14ec03485d10c321b4c4398871156e29d4435886902761e4c35c80bb034a199c0a389f908de276426a87ad0d6a035422782f913ae07d40f98b1d046e14c44fb8c7d001e11bc17b84fa801f2b145668ae904f22f5427d88710f5a135423786b9179a21cc55785b5001e144c47f884d10a225f462f84230b36225c59b82a3090e212c5df8562851f314c24083ae841315f444d41a590e204ec35c86d310d21e4c05d8081189a2f341288aaf05e2132c2858af115fa14ec03485d10c3221cc435886d09060bdc0bc806717c227dc3b6862908f625d424381a504f22f545f48bbf18fa082403e8c5f0ac60554352821c8413247462f8562834b2abc2658ab715862b344368a7510d621a41038ae907fa0e343f78a628343317c1ca85628277020462689e904a22abc17884cb0a162bc457e8b8d16f22c145e6853b00d2174430c86d310e621c455b8a7510d621a460583c90cce051c4fc846f13b21ad406a8add05f207d409d88690792051c17c80d515ba07cc4eb8873024a078c435887105ee06440d281a303422204047851700fa01ec508828f11ea261209dcac5159a2ba413c8b8117aa11445f083df098a18a45f488a714b21f7c629848110e60a243148be1028e0be426b80d515ba07cc0fa812515e22f345578c5f10b6284420f8c631482145c104841d0456215c15288490276128a27dc28909ae049406a885b1422107c520851704560a9417382e30d46061c1d944a38b360a8a228c4d710d621c43d8800f0142317c4a689f718fa1b3220ecc7718be0c2c46184fb08a10f266058081189a2f344f48251155e0bc4265850b15e22bf429d80690ba218644398871156e29d4435886910da27e417b89d917c21ad4314847b040e25d4453827914b22f545f487df18a6120463e83af98be16544618c6308da31dc25142ab98be0f8a040c08110ed062e3e382aa810303541dd8873081a00540f1887110d201b42258081028e2d94318818b00fa017a040c1e301aa0eec435806d08960494206801510da0cfc1568455075e09840a8841d07920f3c537881b06f60df417b83010102114a25dc52d043d05960b2845f0fde21ac25d846f0cd626944b544bb835221ac23785790cd61bac47c83370512135c26784bb06291b56206801508a9) (q (ReplayFast.packedGroup 6 0x2ec304825b0559000606a81e3045601dc006887110d621a407d800100120bdc06b83cb027a0ab4130825f14de25fc5088a4106020c1c3bb885b0112023c5b7802f06f60df450d809915ad0026000800d00ee08ac00480fb14c603540f18827179621c443588690cd6035c1e587970d2222dc465806904b6098412f8a6f12fe2844520839d011e2dbc1a68a0d0a9202c433f86d906bd01a6435886910e20bdc5f089e9155e132c55b8a7507fa276457889f9028a0f2c13c8bd517d22e3412882f10a162bf44b68b791702131400686910d1e01a42e8861908f6317c63e80d5055a0ef41dd8c4d1156121c33e8bbf0d8a022c435866b01aa078c3188add026e07241af408b9586139404582a3109212441f1885718161e240c2413d8d221e5c41383bd077605ac46583cd048a2794506813c830b05e40fc408b872a022a09bc2f701aa078c3188add10b617ec20f807b00fa068c4e58a1c8003003403b822b01aa078c413887110d221b4318807b026e0f2c3cb8691094a216c5088a410a2e11543b8800102d6232c1a682450d2904de03b886b001a08ac43680d510e22b740fa81e30c6201ec41388690f2e1a4445b84a51196216c5088a410a2e11542c687710002146c0c2835e82472fa434040fb90e221a41e5836c815b315424083df094e0aaa004c877015a21c4435886905ee02b411589e904a22abc17884cb15e201a42858afd0ba201dc5e58619001a2e344388ab714ea21ac4348be102462b0c1248a6307fa081c4b6868f08f611bc4ec866b01ae00244fc83cb16f209e42ff87970d222e045ea84c517d203ec3e187c1119631f462f81a513ca133c0b58af308ae302c0c589b70fda1fac37a86f714b2313430b8aa3094e1b1424282e081f72f8403b8bcb10d62abc4f484cb156e048c5788a7510d221c4006822b015a092453183fd040e0f2c13c8bd517d22e3412882f10a162bf44b68b791702131434887970bfe2b0c4fc84e50cd6276423780690ba21864347847b01aa078c41384e701f6135c50889b70cda0f240458c0b0546296442484a70d1604dc12d8a410176023c2a486f50e0e2a8c2138c55090231f41554137942221a43cb8b7901aa2f2c1618c4d18fa0ab43b882c10c121f3c455801708ba2d341b340fb8d2221a43cb80d5104e2f2c578887105f224740a98151026e234c605830f066e08d463e82ad01160ef41dd8609054622ac22e867d01f50b8621382aa84930f2c1b641a58e2e1b0a091c0ad001a08ac413887110d621a40a3885b01aa0be4227807b00fa284428b8a410346035c378843b1476272c10b81230ee217f42fa816b0349072650881c90b19069646585b881cf039c35740ad90ee21b40a3800d0456209c03b887110d621a442d80d505f2113c52084d7142207d4237858d015a1c4c2ef87b1120615bc12484b30e5e0f2c3b883cd07da232a056c871001a21b40a382f910b629041618c4d00ee2f2c4358aaf14ea27a44fc886913b21ad45788667158a132c55b8acd15d215f45888b83015a2f5422781f309ae03544eb825105e2142c57e868f171a25b403485d10c322f84262847b17d2121c62f8c7d07960ab415183b5077e19b45dd884905ea302c362868b03490b0e50889a8845708ac43b42c197c20f7c42488a70d16314c1d7422b845621d419f80d51352098412f830d14dd08ae03b8bcb18fa27a41288aaf05e2132c57880690a162bf42e88619001a2adc53a886b10d20f2c4fc89d90d6a051462f868f171a25b46058c4f16f209e41158bd50ed2225c59b88a714b221d41a086bc81070aa4041407780ee21da15dcc5309020204236847513f610fa126c4750902161a115cc0b10ea0e4462783410d2d06862fe84f280ef01dc091c24d11a9030e62f856a80ef165431489e904a22abc17884cb15e201a42858afd0ba200345c68871156e29d4435886916f217fc582838b00ee00541b68a6301aa078c1fe89f908de27643d684d5028a0a241058279189a19cc44b80c3083e216c3188add00a60d2418281f5045628ec48f82bb05c1030e5bc89e910d62abc2658ab713f229d44348871001a0db453183fd15e227640a28b8104f231f43cb86b901760944178850b15fa2e34582886d15860bdc0bc84e517c213144fb848701160a8c5dd8c5f0ac5022e53a808b10d501de438886b10d2030c06a81e308de01dc0a38add13ae18c40fa81f309f501de4348871001a048c1058c4d13d2094455782f10996142c5788afd171a2de458280c310d62adc1b689f914ea298c1fe89d9028a2e0413c84c500d217442ff838b0c522f8444a8c0b14b2129c4368ac30cd615f403b84d711f231f414787df17d213745eb407786da21b406b820b189a049406a8691104e0a242ca85cf05f2054c0a888d30aca188c16182c1057e0c6c1978a3b005e29bc585837111962bb403b8c7d03410f264c989f709e202ec22e876f0d95082e1b68164824721d4145820b0792048c1a4420b94ea27a44fc886913b21ad41288aaf05e2132c2858af115fa2e345bc8b0500d2174443885ff071618a40618be1112a302c62788a70b2a2adc4358ac3159a15f405a82791702131452c8c7d0d79030e60589e904a22abc17884cb0a162bc457e8b8d16f22c1403485d110e217fc1c5800d156e29d443588690a2a0db453180d503c60ff44fc82f713b2) (ReplayFast.packedGroup 6 0xd440ed8869002e06bc20b88770536100c12441db931221d20d4c8690c962ee4269824108ed046643889e910d22f545eb8bcd05460db45888a63054101a60b681a900d104560be83691352046408a826103b601ec02f424190d21bd427886b104810b061988872849321cc2508248850b21a42698284835f0a6c0d7887685572f843148996854f145c2ae873e852f132c5628af10a0a2b34162429590d212542a8427b896e07d452e87a30c1509d635084770595088e3148b36843b18a444b401790ee1bfc00080cb06b2116c1c983510c7a0984153813507a61adc338825b10e221a400b887706a2087200bc8730d221e5c0b583ef044621cc348801709d909ae5d6859f094500de01b886a84b322cc4d0424990e6005c13f40f981f200aa101c5bb0aae15ec1354037825600dc09041938326080c48142478f522532089c87706d2044a0cbc0ad050105861ec8160811f19f444a8c4f10ea0e44541808e832306440cb8880846b031c443886304be08d2122c25b12bd082e269820a846b09845208a6e845714bc480420b8cc223e2089c0e103c6112c1dd82f900fa1e3402f81130eed081e39688d0837b2f345ea8879037a17ac42a8c0a840b096c35c830e8393116442a85c30252143a0decbcd17aa225c43981230bae302c2fb41a590da107c4834135826a19c443a41a384ae188a0c5c87107ba00e412c843480b721cc144840d00b60b3c1a741858f521c8414e40b3971e02d44ca80b2829b21dc1ed80e102990036557800c80d72abc1238ab7081e079c21e8ae900d606f2006cb93001905ee178847082cb28540a6c7a10c71051610b805d0e760b2209bcbcd052903ee5c08b8f172e03ea091cbe117aa1314091413590ee21d4000833f07a2095c1d8410b867e0f4412b83b0820717a430d401593d2005443440fb955e27a40598a45097902b64f4843710d101be314806f10e5023e59f857e81170e2c1d4827b13cd01be0dd88c1145500d6557826716c62eb44c382f3145900564fc89d90979000600086a910ed0006438886b10d2005417b8000801b1514203835a800321a400683cb0f2e21ac00088710172005432f8877006a005c23784d301ae26dc1a8808b0b121614037892d13ca209c34888cb0b221a0c303821506ce22cc3c5408b806a21c4000801510d621a41e580b9001a035c20b887706a2197c269846f136e0a6c3cb815506820a5c43a869111960354004808b1166163412d821480df21ac2c4887710ea0ffc1a389330cad00d600080150bca0034435886900de035c056886910e2003443b800100de005443583cb001213ac60584d313b211bc53a89e906da298c1fe80890bfe2e341288aaf05e2132c285847116f22224448865f18fa00d462f8c4d13f226dc0f389f701161fd40478aaf03ce078c43b80d517c221c42ff8b8d04a20bc4265850b08e22de4444889118fa29d44358667028e216c2a28b0507161aec1028a89151600745518aff05da001403188950ad625d429d8bcb0eda144458a408f9586003c2728b050946023a056c637021624b2047c38b0d75022e43580b901ae232c2378a8f0dde0d9c5068135121900d6348836d104e078c43b80d50f2e21ac05c865f0136239c1dd833f02ca00d408183f3094a118446583e70b3a15345068aa480df078c43b80d510d200341e5879710d6000443880150cbe21d404d88e7077611bc26980d7067e0fcc037857b0c5624b417e84b511da08fc2e28b7f06cd01be43484d310d621c423787970cbe00d4377890d0d0a08fc2a486b1026612740374089909e1c3a03bc8270cf50056006800110e20f2c43688690f2e21ac05c8877002a053400b866508de251c14d841b10ea0a5c34883510616216c552827f0e82129402e88cb01aa02fc469858d055a04f41e68a2f0e2a16ba00ac86b0002199443484d310e211bc00680b900ee1c4c4aa87b10a6214cc2b984b3002a209c04482751196213c3df853d0eb61fcc1004015879601dc62f886910e20004006876909d6302c5c68aaf13d2132c55b825105e2142c200886d0cce2b1456689d913f212f45d6896d04f219cc238848f0ba2192463e887710ea313c1c885eb17aa2f2c00a4077801a000443883cb09d6302c5c68aaf13d2132c55b825105e2142c200886d0cce2b14566886913b227e425e8bad12da09e43398b7917021e5c238848f0ba21924435866509a611bc63e88770116023c1b686370c5a078c06a84b511da27dc62f8077189a0eec04d88e7067e2394081824b013311842ce408f80022e3455789e909962adc12882f10a1610044368667158a2b3443489d913f212f45d6896d079609e45bc8b81098a11c424785d110e219241ef800d09d6302c52c84a718fa1af2045c00d000231f44f48251155e0bc4265850b08e22adc200848f0ba221b43338ac5159a21a44ec89f9097a2eb45c6896d079609e45bc8b81098a21c432483df09d6302c52c84a70f2e21ac33284d308de21dc045870f0012317c04789f7093a08dc0bd87b50f4a1702047c87106da03540f1827916f22e042628be10b961b04626809b0776082c50d8bcb0efa2662045cc7d0d7902262f685ef0a42243203bcbe1098a11ec2b54001800221da034c3670a4e12b426b8a4f0add00be52c8be1161a02b2000c00d045621c44348001001303541e5879708ba))) (q (ReplayFast.packedGroup 6 0x25f434882ad05a2036c5e68575085a224457e86190a7622544ba84870ac60aac5ea8279044e103c0568a6314ea03f44fe41d783ca288c11b41a190f217540d0821083ab21a443a8075002e21e4013808110ee03540ea81e303ba07d43e1835710da21c43c986b901761eb40bc81d710da175423f895709621ff4401829c83af096439141d590d221d403a886d0cd6005c43c802710521754279883d10720204438887701ee07543f687eb13722c720eac86d02f211bc3d688750cd61acc14486b903f20bac23f806705f20c3418283b10eba24d207bc4d705f1020643488750102009c43b80d513ae005c43c86b301db21dc06a825700c20a24196822d083e0f44156889d00d20efc0f9889e810321dc06a808106ae1062040c017004e01d404080dd90f221b443a88290baa13cc21088690d9221b4335887707a208b443a86b30f2620a41968257051221bc1508b0b0986019c2b7847f0f0a26fa040c87701aa21a426b81e303ad01d6013808110e221d4434801700ea21ac06e86b910f21c8443580c70f2620a430f85d5107e13cc3d5887706ae1d0c295884d10a20f4c35b845709be1b3c37c830d04f6075206ec86d03c627f2042c8790a421c8404284df09b617741d24081802e009c03a887510d6020443c886b1052175441f84f306ae0fe2040c86d03c627f203ac86b00ea031c43581f110ee18940f881dd158e0bd4040407580ea21dc63e886b025e21a400b887910ea009c359862917c221c42ff8af116f227a41288a77055e0b94238857500422bf41b78b8d160a0e2c44a886d18be2b0c62689f9015a27640db8387170209e4262848701ba31b463789930fce0bec20240dd8246158c5e6830b177501d6435801710f221b42ea886910ea031c01386b3105225a4116887708320cb412b83571422049c15684f303aa0efc21081f708a501a643b82891386095c17382e30d460ab2013c87705f221a400b8875004e03b406e821f18fa21c417b8ac518be17fc5c6839f13b227e41708c0b189a2bc45bc89e904a2135c07b8a750996141419d8075159a2bf444882c5160a2e0413c8649172e19cc034899312fa1b345ea8bd7179a0a8c198824880d331f443c887510d221dc23787b1181601a40f48bcd0e2600245da421f85c221dc06a841883d321d4434839f189a2a0c5b58bd50d9a27dc05089bb0cde19742f340dd804e0b8443581f1018e2b1c06e81dc81db07a443b886910ea03b406a82e1083221c42ff8b8d004e275c63e89d913f2302c6268af1002e2de44f48251132625f462f80db043e0b9407b847114ea14142ba80ad1542224457e8b0507161aec0f18227097207743358a6303e6091416041e998be21a443a802701da21dc06a82e1083221c423785ff171a31f46058c4d15e2005c5bc8251043e135c07b84cb0a0a0b94550847111122bf44488b0507160cbc0f281e90ca219540ee81f5046e26dc3da87a5052e0bf2197c87710d221d407680d505c2106443885ff171a2de41288027043e03dc26582e508e21414550888911222bc457e8b050716275c63e8be11816313400b81e303ba07d40f9824510e62f2c3cb8691001219f429d83c90b010bf62e086ba848b21a4438846f09f503de43b80d513fe257c1e98a410eee03dc474421f85f221da076c877004e0b8443580c7158e27fc06ec86b03e221dc312808187a603c407683b301ba2902013c86d004e0204170887701aa10644388abf05f10206578887701aa0b8400b841918be31f460580810c7a0be409bc0c5148102064fc825114ea132c28282e5154201941c38080804f2bc45bc886d0c2627a41288ac305a215d400b88790baa0b846058c4d10ea21a44358a77055e0b940108afd06de031c17e8871171a17fc582838b065e0e7c41f8521004e1f0c43b8c7d18be09141e989f9015a1adc4ec84250f62133c0db88cb043e08ac1c3845713ee09e45a2838f026d009e00b887910da0cbc41f887510d20e7c17e88710bfe2bc45bc861313d2094456182d10aea21ac53b82af05ca008457e836f171a2c141c580c70baa302c6268599179a31f429d89f9015a27643d881b7070e09e45ea802709ae087c11589f718be1b32197c2fd15e227a4128886b14ee0abc172802115fa21a400b8c0b18fa27e405689d9036e0e1c62f808196f22e045c68b0504f2131452c8c4d10e217fc436861313d2094456182d10aea0dbc1c583df114e21a44ec8be110ea1aec3628267010211b423a843f0ea231dc6318c5315be06b4185c33106e90bf643582e112e10bd6508896e85db08b41ee838085d721dc50882f885c321dc170807d00f62992170c2f910ed009e43489d915e22de456189e904a221b430982d10aea21c42ff8b8d1122186400b8879107e21d41cf85d518fa21dc6058c4d10d629dc0708027015a27e43a4855d05ca06dc23284af004201941c389f70a7609e4167c21d17aa317c111856a859721dc12b886d0be60cdc165886d0baa21dc07083db100e15741d584430a8e03c431742cb90d6040c3358baf0a950b0e187862305850b2619682570c660c3c161c29f068507960f28868843f21a424d852d095e288c10f42a190da175424d852d0956183c4ae84cd05d626f214dc1950ffd0926531849e83cb126c25d41db864207941e141af8bb6192c26984250c89005e14d841710ee) (q (ReplayFast.packedGroup 6 0xe408f80310cb1012643683db0b16029c134403590d2025c438836d10e618a40248be1179a27a4128886b14ee0abc17280ad13f227640db8aa101e62b0c566801300aa2abc0cb835b0a7625d45bc847111122e342ff88910c3222546058a59094e005c4368c7d07f631341478adf04f200d462f856a826f188c1d583290d4503d65088137019103ce43581f101c20f4c4f784a910b603d45208808809321a404b887106da21cc144801308b2134c3f7845f002e21e402487b10a4215c40c9801310d6038430083d301e627ba0c9c86d04c6153c1ea820b08161a34301409790d6004c04b808710e505f63f786870e6d05ae1498254829321cc4138746822b0cb412b8bcb179a188c1448a110a2e0c5c15f84f482272084141410781c2062c07dc3d104ae02ac073802681ef27a41288aaf05e2132c2858afd16f22e041c4817b0aea0dbc1d483df114e317c09a8869171e03ec2628a590d8a230c2368475087e1d4463a8c7718da31bc4c98c630fce0e6c1cc854318a6094c23c84bd01ed03f619f895081ef2c4c0d640c9942218f2062c8730f2e1c4c41386910c8222ac0c982a880e3209c3488a0d092e129456a8a6880270324009800110ee0be450880c50a2e2904376401b96f202d45c0821d114e006c33a81bb13262c4410686cc80372e3c0598bd5166e17ac52c8a2908c601c400d8524819321dc06a82f914221062048c41308a50236116832d10b6107c58086f1033e08a2036ca59094e2e6429b4027865a29f2009c013004e033c43b80d5077601b428b82f88027004c013886910ee21b406a83bb011a21c417b814910d5023643b833f12a1004e009808d004e21dc029833f135102360488013004e21dc046801710f221a404cc8710776035443685d50cd611bc0bc87ad11ce1474391822f08fe255c0338421055a0c2418182d4812321dc20a8026811f121c13c88bb17aa11b41558592811b21dc43583d3004e0cfc0be4013804e004c1ab887712a221c404688e71352098406a83bb00da21a4237808f0f620bdc100886d01a601ec249875f0add023e0478091004d023e5f0802700260d5c43b895110e217fc5c68af116f20944046811509960b942388575112214145508afd160a0e2c63e8c0b002e21e4434886d070e2e0413c83df098a317c52c83910d82129c35e8adf0f861f043e387c501ae05ac1a6405f90e62f3459f805e811b21ac43b80e1004e0eec0a4402197c2313c1988873179a18a429d889712ea229c52c86bc802721dc0478871011a009c43488e701aa0eec009802108de1ec410080cf055a2904249875f0add00860098877011e21c4046886d157e0be2009c0270042004a048c87701aa0eec06782ad14820be2010c8770776035406782ad14820be2009c08f10e217fc5c68af116f22b0c128886d0c260b442ba889110ee009c63e8013189e302c00b8c5f01220e4426582e500422bf4582838b0d7614141c34091846a009a047c027021621da046c0270ce221aa03acc5f0722172a02fcc5f07220daa025c86910e62f2c250879712a6023a009c027002e21a4025805f10ee03541dd806d00262b3c28b82f8802721e4414886d0baa20fc3df807510ee03541dd806d0026145c165407585ee21c202fc02710d6031c02f8877158e01f403d878d10ee05244af83650c7d017e025886d10d621a4063801710f2175425b883f073e009c43b814905160cfc1e9836106c60a9c1c2404b804e21a403a85ff00961e5c3ce8877064a0264473846f0776035403680f701920be403e807b0a2e1e3402f8091011a02c456e81e300b607d429c850881ef009c5c68c7d13f221cc3148bcd17c20e446058af1002e2de4128886d1586184c16885751122186444a80f70ce2009a07bc4cb0b7a0b94550838715fa1a3c13c897515be317c36040c990ee03541dd806d022a0bbc4b74099804e19c443540858516034a025c027009621dc1dd80d500da0be403e807b01a502064398a0d0685012e4348081004e01d443b83bb01aa01b4436866b11ce005c43c846f05f2135c03e807b0a2e26dc587805f0f1a0244089825b06020c1c05887770b6214e41be837b05aa012c033842b08fe0264083408190d6009c43b82f900f6044a03ac871004e21a443b82c900fa01ec3c68950804f21a443a8075002e21e407e887701aa0d5c07b802701021e4c26a81a110e21ae43d380850176213442887fd084a11bc46581d711fe115c28980c90a6614c44dc80cd0c4220c4029874d0b1a10ba0d0c87701aa106207ec01710f2009c040886910ea01d43c9882910ee035426a80fd10ee035420c8a1105f103f643886b90f4e148404280bb109a2144212846f03ae23fc2898559097e138c3f189b9163a19742d28541148503de00b8879004e0204434887500ea20a443685d5107e13cc1ab80f705ee21c207bc87701aa1062040c86910ea01d400b8879004e1acc040887110ee035407b81d513ae03f420f835710ee1ae43d6846f0512014c2b68635077e0ed41e7893503fa08bc15282df060a124a07ec1d510d2009c03a808110e221dc07b80d50f5a11bc02981d701fa0ef415640fd90d2005c43c802700ea02044388c7d10ea20a443b80f703aa03540d08ac513f2014c4ec87930d7202ec2ff8b8d0d6618a45f08c4d15e22de44f4825113ee07e41d18c5f0376) (ReplayFast.packedGroup 6 0x224430c889500460a2400984d30cc201a40ca801710f20164012805510d631f453a86131816216c0318b670a8a14ec4ba856b189a01ec04984c880c7134c00e801f15fe13e40318079102614d419b847280ef004c043406996f227a4128803514c609b4172847113f221a44ec82911542222400980230cc2134c5848289002e21e402c803718162abc0f3806900ee1e5c348808710e22e34000855f0bfe082c01280cb025e0f4c3388c7d001a3134582838b18be1aec0f180f5009a29cc56181ed021e07dc2728bad0376070c099813704b616dc3b283bd0ff501de01a8a6313d227e443489d9155e079c5bc825104da0b9423882911542222400980230cc2134c58482890c52005c43c8059006e2f846058bcd00ee004c043407790e200042af820b004a04bc338861918fa003462688950a76229c4ba8a5918be158a039ca2d13ee0ba4297844680d300d453189e913f221a44ec8aaf03ce2de4128826d05ca11c41488aa1111221ac1a58b8b17020d6c1c4836f075201a4009808680d321c413c83b718be18a401b8be112ea22546058a59094e005c43c88690026008c33084d3051201641058671004a31343628c7d0a6d016641187ed0981010624c8c7d0ce211b46268c53049900966368c6f132607043f387b51365008e0098037004601544358869004a21c405c801710f220a432584d3008221cc040879701121a4425082330f8603042aa829b1606214c3bd8323050a1fac3ec404198be2de44fc803514c627a401b80130046015453a886913b22b14436886b032a01043cb84d30f3e14d403c8aff04722e040128b8d04da0944216850508022c1413c84c5137627dc42d8be10c5221c42ff82e508e22224448838b112a005c63e8c0b0ad6313403d8059017d010662f8629006e2f8401289e9006a298c1368251085a004c01180550a0a10045e6853b12ea21b442d88710bfe2e345bc82e508e222244488b0507162254434886b032a27644fc801718fa29d45628c0b00822b7c13c823904ce2bfc2b5805700f63132020cc7d04250096009802310d20b240e9402390da008c000804c804721a4192832d04ae01cc00984d310da00dc00b887910b60f441168077008221cc413869100d20ec41ab833f06a61b4406c802316160c4c50787cf11562a9413f83230266009428386ca80d321cc3488827094a0f4412b86650172232c1d8833f06a61b4406c8b0b055a15dc222851b115604f422e835f0486243450686890435010611683d1083e0cb412b82890c6629a418b8041056e0ad4159818302d606cc0c68923063a01a203bc22d07a221b442d841f065a095c0658161015e07bc5858069055a1bb443983bf0d3a1b4434880390cb21bf40da861d0dc606aa039c86d10d6013607a891a806f21a403b801309a600dc4ad8871064a095c5c784b70cc20f5c050801710f220fc5bc89e904a200d4531826d05ca11c44fc89d905222a844448c0b0986042c05383d1045a31f41d885b30cb63134557802906ae01f43d987550e96079c5af80970dce0e840a48545179a213c410862306de2c1445785c90c322cfc5748b81172e2dac167403790d6032c434801300ee198426984b70f46005c43c883f0bca0f4c39f804d10520e7c03f867100e621ac338819510d20e7c43c88290cc212dc41f85e50e7e0f4c2698257013a0fe401b83e908721d54331407390e2148430287b1169e00ec23585310242047430688cb069a04ac429884f00e6155412d84e3019a06a405e87eb01c50136435801300ee198425b801710f220fc2f2873f07a600d409780cb16f227a41288a6304da0b9423889f910d227641488aa11112134c584834b001a2e041b7838907520134434886b002601dc330801710f20f4c06584d304ae218c2958b0b018a021a026c87104f2082c302818f0ce627dc01d846b024201340958c7d0ce202dc6268c5f0379038e3f08230806f21e4435852b10c6032c1e98661096e20fc2f2873f006e134c302803b024201cc0b140778026005c434807701ca038c053887081cb21b442d80e510d2005c00980770cca134c43c8257065a0f441d884c306ae0cfc4aa85330a6203bc009808681df21cc0628089104e1c4c3f5853d07410396000837f122d038e43c842501721ec446585730eae1d8407240a790d20e7c043407790da21ac065801300ed027641480cb10d2095c192852b161626ec21882ec80ef078c300404d90f2013403b409790f2209c334407d90e231b45148373065a00a203dc8d3067e0e9c1dd809b081a0ec419e844111ae0ddc39c4073896e198459a85310f461814235818f041621e441f85e50a420eac58580f101de01cc414807f02821764475834d10a603342aa82d3089901ce0c881bf110100d6009803510d2193410187ef08be005c43c84d30cca025c43880b906da11bc439828900e6000403d857900fa0cdc07a809c80fb082c269822b0b1e014203dc869002600d404b887106da21cc1448073000221b40f884a900fa01ec0e5409d88be0c54102831e80e721a4269864d04061fbc22f8195013a0904346861d0aee096c3ce80730621025e01a8869002e21e400984d30c9a080c3f7845f03a6095c043832510e6159c25a82cd141e0522041c8730e26209c0414031865a21ac1ed825703fe0dfc11680af083e0d54368838101c6)))) (q (q (ReplayFast.packedGroup 6 0x4c005801d10da148c43c885500a600142ed8829046603540c4842911510016005801710f200d4395801310aa04b4434814f053a1ebc00e81890f820e5c43680050f2600dc4368869002e004c005801d000a00d443c814f03120e5c117872b10aa04b414e833700a621c41e88029083e08843b9403790e6052441382bd0742112419c869f07c900d643480170026002c00e886d000a148c43c88550ae203540f1803710d2005c009800b003a21b4002887910aa148c0f180530f26081c01a4037869a1e641ce88730d4e00b4000837f122d00b602981d303be0d14046841f005a088201ac871065a04a420f83d1045a01c401488730d4e1362002c6650a4621e402c84e110aa1c842eb87a9048e0284438825715921afc0d7857101aa078c1e883ad000a0f4443c885501aa095c3d4872109c20e4c49484b300ba1b1c01d81d307620ab43218a6501f22a62002c645053a232c41981d30c8e03043dd84ef10e62c2c31a8367107620dc20886a7000a1a341e28885008e1f6c12e81b903022992012c8950d2500764358013003a015400b800b10d221e42eb88710bb60f4c380825710f2015442a8425030a04040d3804510e90076012800b003a2e345bc89e904a221ac53b82af05ca11c4557850b111221c42ff8891025e04d400980170f022f8455b8c5f10d2138443c88550f2627e4056807713b2093c336800d0e5621cc5e6853b18fa19c40e486290c3208744ba8c4d0696023a012c013003a005c43c85e5026a21ac0058035026a004c00b800b003a1e040f1886b019621ac0928024806b21cc02d8142804b0a241968257045a074c18c8a7300c20c6c0f681f70122037a010c86913b227e409a8aaf14ee21ac4f485a3071a0ef4193401d90d60f4c43480130016138400b887910aa21b4065802110da216c434800b0f26004c00b8879003a21a4436886b0812004c005801710f2175c12b841f10da02bc1e9822d065a062c0248272804321c4336887300a605840928021189a0cfc022402190d2005c43c801310e2175c5f0885509c221ac33688730c5221b4333825114ee0abc5578ab7158a2b340568281175a2de4172850b08022f341e089750bfe11c4444836f171a2c141c583df04f22f5415584a70f26093c057841f03de069463e8433065200f40d881f0803b21ac1bf8031007e1a72005c01d10ea04d4012800b002621a42698871032a19c443585ff171a2de44f4825109960b9423889f913b20f84550888911220bdc19f89a904b6098412f8035004221ac032806e80432c141c58c5f006a005c009801d10ea21a409a84d3001619840128871032a19c44358c0b189e31f41dd833f1352097c130825b07220bdc5f089e904a2132c17289f913b20f84550846f14ea184c5c68b7901aa024c473863700de1ddc15885af04962734561806501620e0c5668b0500421aec3558bad0096298c2208b5d03b608ec09f831b030d00d600b88790026007443a8869026a002c0128871032a19c44358c0b189e31f41dd833f135209842ff8b8d16f227a412884cb05ca11c44fc89d907c22a84444889105ee29d430985db01aa131c531803510e62f3430c804d13d221a40328545010a00dc5b3404d960a017a01bc05715fd00d643484d30c96128404d81e3013d002e012801d026a004c434801710f221d401a803700aa013412f826104b6134c436819500de2de40128b8d006a007409a801310d2005c43c8875006e015453a89e90996141419d8401160a21c42ff800b11122244026825f04c2096c63e864b09a611bc562886d032a27644fc85db189e302c06a84c70ed6298c06983930c8a08fc551823900e901be438846f0cca18dc47380cf139a04ec11783370da100de1fd803711cd013600e8875067e26a201bc87108de199426984250f62080434c869b125a028a01ac86b003a19c443a4025803a11f443a402387a20cfc1d8401d90d2005c0098023003a21cc43c8797006a00dc034802510e200045e585ff16f227a41288a6304da0b942388aaf0a1622245c688910c3204bc55b8b0900ee003429d8c5f0ce231345f0847b155e04bc5c98c7d18161aec2b5897500de01345d68ac3050101de43484d3041613fc09c89f7045612d43d287b504ed01a6439882710d21e5c34884a500aa1284245886b08ce0fda012c8690046004c012865f09a6095c19684c3136e005c00e83d110f2042c1d8835700c62c2c06a4063865a095c4398691104e1e5c3e788ab02661b2c22e836706460c4c0e9402590d621a4009801d10e60f6c06582570d221e5c585802480b7095c295402584ae074c08380fb156615da00fca2d02da118a00ec023006e004c00b887910d2134c034805510d6119c03b8871017200743cb81fb01ae283400f829a803b01dc5c68b7913d2094401a8a6304da0b9423889f910d227641488aa1111221c42ff8891006e008c144801309a619840348195002e21e402c802500aa184c3148be1179a186444a801d18be018a00ec0650a7625d462f801c803f0d344f28422803b27a44fc886913b20a445618acd18fa29d44358c0b0ad601b46268adf067e0eec13c8bad0eb20354472801d003e25f4551805b02661a340f1809b0f3a1522031cbcd006e2f843148077171a2de44f48251006a298c13682e508e227e443489d905222a8444488710bfe) (q (ReplayFast.packedGroup 6 0x209c2bb8461003e26ba01fcc0b10e62f3431486230c32225419b856b045625d45af8518806b000404385cd08320d5c031402790e20cb404383d1004e0c3c4398b0b06e20a7c06b8aa50c72232c031402f8d22209c3ba401f8222041200dcb79000a051c43689e904a22abc0bd82f110d629dc157850b11122b0c55b8acd10d204d400b800902aa054c0a888d30016157c5c685ff03a215943ce81cf181627e403b80ad13b2134c140835b160a0e2c63e895f0cee299462680330d760d2c5d6864d096a2d7a004c017001221c4002815102a6260c0a38ac310da05545788c0b155e21dc63e8019020e0f4414c84cb02ca2adc4fc8015189a2b3405a80f6801317fc4f48251155e05ec5bc8af10aea04d4002815510f2002400d8b8d112200040a3886d02a60544605801717c20bc4434887718fa19dc46980e107a631344af89f9055a2c2c5088a6513b215942e783710bc61e74075811703ee142c4d78afd0aee2c143488687071621cc5e686290c460c6c29d889712ea272c4538a5909620a3c1a68adf0af209e4531806a803721a4002815102a6260c487832d0012051c436815510f222e409a887707a2006401382990c660c3c074816510e60a7c4708b0b11921a444138aa504fe0d5c2bb821509ee13f43718936803321dc0e680aa801721dc1e8890f12e203845088a65161618cc559801a801321ac0048871020e21da004c135000a051c00b886915e205540a98ac310d6094455782f114ee0abc2858afd006a17fc0bd8b790aea0dbc5c68b050716054443b88d3015a065c55b812f01a221dc0708c7d1816317c338863d0192002c6268a6500121aec0198a2880172de45c68b05170209e426283df18162f844398bcd15be18a4017806d0546002c00c801e806b0cb4002815102a6260c435813510d20f7443b8971064e038407d8a11077a243c5598623003716a42bb4017800a04d400d8017007e21b43c08045006a0002022c3f110ed00fe0028146806b21dc002815b02b2032c22d402d8316299200bc005028e006c4348135002e00040ab8155039e071c438802b90f221b441f82f709a628c430280b1007618ec08d4017828e071c0a981cf02a207440aa815710f221b441f84d30cc228c41318877002e21dc4c1814d114224641ed835706662c2c0d180c4802f21ac05080170105007643b83d106a60ec200dc005028e21b400d8877003a21a417b84d5015200ec21c401b803a00140a3886d10d200b443b801d000a051c436815510f2054c434866b0206006c38987250a9621cc267837108d20ccc53281a3039a106200dc005028e055c0aa887910da00743358843107e04d4434803516f221a400e8005028e21b417b8b8f15e227a41288aaf05e2055c09a815502a2054c4c188790cd6210c221887707a2006c335887710f220fc2d5897101c2151c1ab8b0b0f6600ac3df401b8996142c57e8b0513b227e456184bd07c22b3405a8b8101660edc0bd857506de022c53a80ad022a21dc63e89830036135c319403590e6020c41380d701421efc26888ca805b0bdc438401b98be21b433582f718162b0c050832d0036188c1078c4c8057209c43984b70cd616ac2d685a10a8e0cdc31184d70a52240c4238705078d00760028155028e054c45c8151026a055c434886b003a00b44358869000a055c09a8155028e22e40a9801d02a221dc3d0802b1142062c532402d90e221e443b88d309aa1ae443b80e107a6257c5088b0b11be210c12381f8805721e443b83db01c22c2c4b884d50f261ae405d80ab14ca237c5598843048e25aa00ecb7915e2094455782f110d629dc157850b15fa00745c68b0502f615d41b788710bfe0e2c002814715862adc56680ad050202d413c867310e221dc3d88005028e21b443489d913f205440a988d301c231f40aa813518162b0c45c8af1155e19dc4af8c4d1422299446f803313562d7c05b8a290232317c2f5401d90d600140aa8879028e21b441f813502ae25c41ab801d10e61c4c41387be803b21ac43b80e1015618ca00bc32d0345004e43b80e101920ab44af8a6511be03fc3db802a801728a40bf817105e62c4a002c87710d2004c005801710f2001409a801d10ea11f4438800f90aa08cc0c4400590d2005c009801d0016148c002800f10f2179427088550c9617841198645085212542e9400f90d2005c00588790026215400e8523000a179401a8873008a005c43c800b003a21a40098523000a21542f2803510e6138433281e304ae00dc01e88cb065a0a2406a879307a208b4261802904e626dc007814f0d7e1cac343829d127227241dc8095007d003e4348013002e002c002878110f2215400e85230bca00d44398289065a1384332822d04ae130c4db807303c600dc21c8c5f005a00f45bc81eb14c627a44fc89d9155e079c128826d05ca0a445508b091586003c5c78b050c522f845e6847111120dbc30c889509ca03541a681d3009e03040ef8c4d1506045c1358b81172e2dac63e8122808b21c448a8189006e019c1ce876d11a500fe0998548807b0cb412b887910aa179406a86650a4601642708793025204b4396828709620f4411684c304e6273c028865b09fa1e143d786431616044a01bc0d50d7206240bc80c10a0607e201ac8790e2e0424244402d8f02078c35381e301aa00b2002c869002e) (ReplayFast.packedGroup 6 0x133c3ce823d1376005a00ccadf0a0a1ab200ac00110d2194c22f800710e21e4c14a8014801321dc435867118fa21ac097886d000221a443c800710e2001443a8c4d1052002460588730c522f840038bcd15e209444358a77055e0b942cb8afd0a7625d452c88710bfe2e345bc8ac3000221b430982d10aea224430c8895090e02b45b4838704f22b7c14740098fde156c063865310e60a240ab87930d721cf416c82170be205dc0ba812502a2054c0a282c711a60b9c17182ff024e154a003c009000a074400c8009000e000400d8af70a1a254200dc001000e002400281cf02ae21d441a815510ee21e442a86788033006407e8876803300044348875059221da004c005001205a40b3887701aa0862004c879000e0004002886910ee006420a825710ea283c16480090685001e0038876802f313443a89f70185001e37f8006801b2f843148974800f095c003802310e9001e12b8001000a055c0038017001a1c041e883b0801b000402a800d10d5005e003800910e500360028879000221a40e7815710aa178432584e11052095c321872d0c8900260008257000a0f440048019001a035420a83b106ae005c07681e10c61005e000886909aa0372006c28904ae006418c832107a2039c116832d10f220a40ab886b018e25c41ab835309e6108453482d5066a010c0988a650c2200e427c80a5024100261e88879000220a412b800502ae0ec41ab84f3107e051c4364007800a21a400080190591000643b86a910ee001c4388869026a00340048001000a055c0aa814702a222e40a9886d00231c5c1e980cb104e1a4435c879309aa08943d6884d10a2234c33880c90a562c2c01788cd11be08543df832b0df2147a006c877001a00240038871002221a40028157026a215427086b90f261994127846f0f5a06241038b1d046e1cac20e400d802e21cc3148be1179a001c4f48251155e0bc40008a77055e142c55b80ad10d204d4004879310e2004442a8207025e003429d89750bfe2e345bc817b1112224430c889513b227e4127872b000a006c287834b04f22f5415584a717d2298c03b8155028e05440a98ac311a60f4c02080210bf1006e002886d028d00460088876802b05f410440118022001c00080e1002e21cc3148be1179a21c42ff8b8d13d20944557817b16f22bc42ba88910c3222540028147158621b40a9815102aa04d400486b910d21e4c05d82f113f227640bc85e313ee234c55b850b07a62b3457e8b0b160a0e3463e867715d231345c0827918be048a008caaf14ee00140a38ac30022005c439862917c22f340038af104a22abc1788001055e142c57e853b12ea21c42ff8b8d02f62de42ba88910c322254002814715862adc56680b504f22f5415584a717d2054c0a8886911a603844368009026a0f4c585838d16220a8c4248491001731f433b800a800f04d40048877000e1c5c002815502ae05440a987a1104e1a444348793002a04d40048877000e1c5c002815707a205440a987a1104e005c144801906320ec415c83570c9e29a200acaf5154a035420c82ad0c860d5c3c48a2e800f21dc004801510d2001c0028135002e21cc0ab8155028e05440a9886d0f4200dc436852310aa00f44658289065a035426a8793045a0f442618b0b00361e1c3c2893905ae1b1a00acbcd13d20944557817b16f22bc42ba82f1004e132c2858afd06de186400b8005028e2b0c00a89f910d227641f08acd016a0f0409a8009000e21cc0a881530f4221b400e80b317aa0f444348005026a005c004800702a6051c0a887a102aa035463e8639189a0a24196886d0cd613543148be1045a130c4db807318be009200ec3d1003a28541d88b0b003d009e4348005026a005c004800710e6051c0a881530f4221b41ed80e112e22c2c016801f8f261ae405d817909062684033801914ca0ee4535825d09f1006e436866b04e600a4138803b136e09d41dc856109f20b7428082de800f21dc002886b10d20024003879302a2054c3d083db12e20c9c00c802d14ca2acc304400790ee095c4358007000a062c376897e80173134147400790ee21ac002800707d60fe2003c01710e618a45f08bcd16f227a41288aaf02f60bc44358a77055e142c4448ab7015a21a409a80090f26001c097800d06de186444a8257049e1cac1ed800513b227e400d8077001607245618a630696218c63e802117023134596838918be048a00dc01710e60a24018886c800f21a409a80090d721e4c43583db01c200140a3886d10e6095c00b862917c227a41288aaf05e229dc157850b15e22bf45bc8bcd156e2b0c5668b0b06ba2ba41e0897502f622241b7861907be2e040088b11165a2f5415584a717d2054c4ec89f910c6313400d8a63000e21242488c7d051d006e07082570c7a0ab400c8a6501fe2952008ca77032e21aa005c86b07b6052c0ce819b10de004413785830331002643b8005028e21b40aa887902a600240e7815103a204d443488d30aca1e740138c5f000a00240e7815102a6234c0aa8879026a0ab41de814710da21a4105803510d2002426989d9002e00140e8815102a6234c2b2879d028e21b409a807713f2073c0aa887900360ab41de8c7d158622e45f089e904a22abc0bd82f116f2002c4af86770bc60d5c5328c4d156e142c0198acd1112157c01f869106da))) (q (q (ReplayFast.packedGroup 5 0x29642538c7d07f6313415d80090359002e1fd88748013005c151400390ee00140a388730c52001c434800910e221b417b886b000619c443a4003800e2f3457889e904a227e443489d9001221c443682f710d6178c172859715fa14ec439800114ee02b40db838704f22f5411185ff171a2de4561861305a215d44488619043a21a400281570002001c43882f70016302c52c8c7d10d61ec43388c4d090e000c42582a3002e05bc0a8815311a6004a005c879105221ac070883f084a13cc3a181e30a5613a418681d880132f3400388710bfe2e345788b7913d209440048a6304da0b94238857511221864002886913f22c244ec81b715422bf40058c7d028e21cc3148be1112a001c5e6853b12ea313c2438af100020e1c13c8bd505561af2005c00b10e618a45f08007179a2bc44f482510012298c13682e510d227644fc8b09036e2a8457e853b12ea21c42ff8b8d16f211c42ba88910c322254002887718fa0054626814710ee0e4463e8be110f22bc4003800110d20e1c13c809918162b7c62f806c802b00140a388730c522f845e6800710e217fc5c68af116f227a4128826d05ca11c42ba88910c32225443489d913f22c240db8aa115fa14ec4ba8487000221b41c3827917aa0aac00d8c0b0f26005200dc8730c522f840038bcd15e227a4128826d05ca21a44ec89f9161206dc5508afd0a7625d4000838704f22f5415588710bfe2e345bc84710aea224430c8895090e2b7c14740158d7205e405d8c5f0029006633584ab11f2169c246401790d604bc53b8a6315e209f4595400b800a051c5f08bcd000e27a443489d90012298c4fc886b025e2bc453b84b904f22f545f488730c5221b4561837905462124248825104da0b9458481b715422bf429d897510e217fc5c68b7908e215d44488619112a0aac253800510ee054c0054009800a051c004401593ee158a004cbcd10e618a40048c7d002a001c4388875189e21e443b85bf17c217fc5c68af116f22b0c4f48251000221b430982d10aea224430c889510d227e44ec80db05ca165c57e853b12ea121c35e80991816296200ac87910da002400a8c0b18fa16fc439862917c22f3400388710bfe2e345788b79158627a412880010c260b442ba88910c32225443489f913b2036c172859715fa14ec4ba80170722317c338801900d9005e439862917c2001c5e68af113d2094400485bf10d227644fc80db05ca165c57e853b12ea21e44368015181629642bc8c7d10e221dc2ff8b8d16f22b0c000861305a215d44488619112a0a246268487051e006400088690ca621e4002817702ea05440a988d30a56043410b8687058e) (ReplayFast.packedGroup 4 0x140e7887707760ab4145826112fd002662f8005028e21a40018879000e21c4000805510d6003c60586650bfe2e345bc825109960b94238800b12fa29d432588750406298c1fe8b69154222244488c7d018215644148993189a02e4002886d00ca11fc58284b102e60e2c4e283bd0011002e002800d000600140e781d110f2001c438800110d2002c00281510006000402a886b0cbe21dc00281cf03a221e4003887110d2054c46982ad077a0eec43a806913820a2418888f905b500360a3886c80170154435865f10ee096c35c82ad077621d423382c313ca12c41eb4009800600140e781c517c2001c00089c10c52171c44a8bcd0ad614ec0064003800a0554002814710da21dc06a800910d2000c43c800710e20004002815102a621dc416879701ae234c15683bd0c120eec22b88750d22232c132808113ca0a2410a817900310026002800b00060024000800502ae166443b886b0a56001412f826112fd002e43688bd02ba057c43b886b018e234c31282ad019203c43184009800a051c43b886b001621ac097800710e217fc5c68af116f2094453b82af05ca11c42ba88910b2e2bf4582838b00060004434836d14c60ff45b48387170209e41ef84c50012001c435800110d2000c438886d000a21e40ab816f02a2054c00840099816)) (q (ReplayFast.packedGroup 2 0x1c438800905ee000c1a8800b051a105c1fa400b800a000c43583eb126618f2001c86910da001c438800905ee21a4001886b000e21c443b80cb001200140ab81c7005500260028155001621e4001800710e221a4000805510d602e40028009001a21d40a8815310ee0cfc22a400d81820202004c0090006) (ReplayFast.packedGroup 1 0x3cb000a051c434800710e2002443682f710d2002443b800100060e7c43a83fb10d5000e43b886d10d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000000000008000000004000080088000000820200050000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000000000008000000004000080088000000820200050000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000000000008000000004000080088000000820200050000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 30, 45, 53, 59, 87, 91, 103, 122, 159, 205, 230, 234] 0x44000002000000000008000000004000080088000000820200050000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
