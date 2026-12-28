import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d81b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdd5b324a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239c638a7)) (.fork (leaf 0x16224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12d82a)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023846c8a1)) (.fork (leaf 0x18628c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122814)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1035ff260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe2dbe24e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12620c09803)) (.fork (leaf 0x1722a453889) (leaf 0x160eba572))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2b44688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb7d68236)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c22844f821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xee5d53a8)) (leaf 0x3a03c0700d119c32048050)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x124818)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x108e0a264)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d432855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822c4578a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2844e895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdfdb836e)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee39c53867)) (.fork (leaf 0x16625449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc4581300)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x79072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfadee25c)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11a804)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da394668ad)) (.fork (leaf 0x1722644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615429843) (leaf 0x123816)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43685d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128820)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a473869)) (.fork (leaf 0x16a2744a815) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcbd9031e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1005f93f0)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbcd722e2)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf25dd256)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12589a)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10ae0e41a)) (leaf 0x1f637c6d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4578ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744d895) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ee39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc2d7e23c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf85e925a)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce394718c3)) (.fork (leaf 0x15226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd1d9c244)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x131832)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x106a0b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc024e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc9d8c240)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1322240c809)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xff5f725e)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a844))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd8daa248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x109e0c416)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe0dba372)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfbdf03de)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da39471865)) (.fork (leaf 0x15a2444688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xecdd2254)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3345686d)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd55a3246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x107607262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x12622c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe65c5388)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2644b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1025fd260)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d88a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf45e1258)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdc5b124a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x152874))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12681c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de39c718c7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e80c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf75e725a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239464869)) (.fork (leaf 0x10d197) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd0d9a244)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x103e00260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e22c456891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe35bf24e)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120810)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x18620c21803)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfedf625e)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x107147) (leaf 0xb8d6a236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b826)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd7da8248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba15426845)) (.fork (leaf 0x1de2c45782f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10960b414)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622bc54831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2544681d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe05b9370)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11f80e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b452825) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394718c5)) (.fork (leaf 0x1962ac45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844f899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12a824)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3945686d)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd45a1246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4250)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x121892)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1660dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3a4738e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x20238460881)) (.fork (leaf 0x1171a1) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c8a8)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdbdb024a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10c611266)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 89] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2744d895) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce38c53867)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x72064)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf95eb25a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x138840))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb2d5e2ba)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f89d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd259d338)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xda19416825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x105603262)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3546685d)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe45c124e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcad8e240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x19222424809)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xffdf825e)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbbd702de)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e470881)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf15db256)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd9dac248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x151872))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d418)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c457831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12789e)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13a2644a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc758723e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfcdf225c)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea39471865)) (.fork (leaf 0x15a2744688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6d66234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c48821) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeddd4254)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd5da4346)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x132834)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe6dc638a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xced96242)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x102dfe260)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbfd782ee)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf55e3258)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdcdb224a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b3364)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c63867)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc157b2f4)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12d8aa)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x202384688a1)) (.fork (leaf 0x13224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc738e3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe7dc8250)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a472869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122894)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe37a)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc8589310)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x14620c11803)) (.fork (leaf 0x1622a452889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xfe5f525e)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d2394628a5)) (.fork (leaf 0x15a2744888d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb8569236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xeedd63aa)) (leaf 0x1181d1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141852))) (.fork (.fork (leaf 0xba15429845) (leaf 0x124898)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20230440841)) (.fork (leaf 0x1622bc4782f) (leaf 0x150870))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10960b264)) (leaf 0x1f63746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432855) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744681d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe05b924c)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfb5ef25c)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xeb5cf252)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x123896)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x106605262)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e62d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4d81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1288a0)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121812)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x130830)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x2023c460881)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c828)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdb5af24a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc5788f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1338b6)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2744d895) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce38c63867)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf8dea25a)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19226444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb255d2b8)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1722644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c336)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1318b2)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4d897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc037e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xca58d240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x15222414809)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xff5f73ec)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba56d236)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023e478881)) (.fork (leaf 0x1c22844e891) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf0dda256)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762744d88b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd95ab248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac4782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264)) (leaf 0x1f637c6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc48831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12781e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb6565234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xed5d3254)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23bc738af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c45788f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10760740c)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1722d4598a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe6dc6250)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xce595242)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1025fd3f8)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c71867)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbf57723a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7)) (.fork (leaf 0x16629c51883) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf4de2258)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12689c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de39c71867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e88c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf7de825a)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb155b2b4)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239454869)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd159b244)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x103e003fe)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b448831) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf37c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x120890)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12222408809)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfedf63ea)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb956b236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x148860))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12b8a6)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd85a9248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19426845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x109e0c264)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c457831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2744681d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba24c)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16626c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x11f88e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfbdf025c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da394718a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12a8a4)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd4da2246)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc5388f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x106e0640a)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe65c5250)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23a473869)) (.fork (leaf 0x10e195) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcd593242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x15e2b45582b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x101dfc260)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11d80a)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf3de0258)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb035e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ea1d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc56831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdfdb824c)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c63867)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x73066)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12e82c)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422644a889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd2d9e33a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x105e04262)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459833) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe45c1380)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcb58f240)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xffdf83ee)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e2444788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf1ddc256)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x12581a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e264)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822c4568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144858))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe25bd24e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc758730c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1622a453889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x104169) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11b806)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d5254)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd65a5348)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c45782f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1328b4)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c728e3)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe75c7250)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcf597242)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x102dfe3fa)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x4e01c)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf5de4258)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7417744cb931e24e437688b3112d132624e879b098f1f0417a44c58a4625fa13fc27f05dd130e2cd88530b0112de3028a1d0bfd12d625984af12fe0384258c0ff02020bca250c98503b227440ea449d93161e5c14a879a89330b5416882ee892f25fc197807901b1125616c82d705dd124e19f83430eca203215ec2bd05860bca248ce2b1c7510362068c66891f1034632448d881a318a244c40d18c1121e2068c5e86b30d645bf448586b22df2241c35916f512061ac8b7888ff0d645bb43c987922dc223ec3c916dd11ee1e48b6c88f30f245b5447787922da21e8c3d116a511561e88b5088a70f445a7445187a22d32227c3d1169511360058b4288970fc4575444987e22ba2223c3f115cd11161f88ae488870f3456443d987b22ae2220c3d9156d0f9e1f38aaa87f30f9c554436d95360fe41b68a8c887f0fe4544426392f6098a0a2c97b028904ae4bb812a811325ec044408792f6021a21ec279075d10ee2cc86028873181c2c685ce886b15642ad899c88631b844538708885f0c5425387730935107607a8980881f31e43798c7a881b316c0008c5c87ff2d542ca8b5687fb01e403a43f78b9e27f42e643e995822b0c1e9c4b113050f465a3831716910f265b28b67028716744c28143131d0dae5aa89cf16ad0d9e5c085b717050d665b9831b16e9030627880c1130d03ae5998b31160a272458340e79636039c58e400b80162cb458d8b1d06a6002c1f583f1165a03ac56d8aeb15fa002c1f883cd165a03ac5978b13162a2c145838af915d20ff456c435395de271c57840eb963a2c6c56889bd15a5002e1ff80eb07e22bb41f58adf07d22b3c1ec8abf06ce0d641b583c907a20d4c0058e391c6e293a005c00b14b90d4e1a98a6a87a30f4453a43c987922a0a1b5c36b15250d661ac8aa286cf0f4c55840eb87e20fac1e683d907ce2c045818aef15e22bac56d8add15a22b4c5658ab9155603ac1b6836715162a345438a7b02a229e2075ca9b152a2a5c07583f687ff0fc41f583cd162e2c645828b0707f62bf45758add07fb2b2456089b915850fee5838b0515de270c57843f987f229dc1828a7887f30d9c53d43f78a5226021f8cae106322b8a1f5c3cd07d22b321e6c3eb07e20f341b68367153a2a7c54b8a8b151a2a1c53d814f14f10fc61f38aac87d70f6455d43e987d20f9c1e98aae87d30f6455e43e7954a000c55343d995660c5455a43d386b20f34550435986d60d64548436b87920dac54043c987a20f2453943d187a20f4c71b8e3514990f4e0058a5a87a30d4c53443cd86b20db4547435986d60d6453f436b87920dac53843c987920f3471a8e3314950f360058a5887930d4c533436d86b20d9c53e435986d60d64537436b86d60db47198e3114910db60058a5686d70d4c532436786b229b41b3836b1c5e38b4522436b8016294a1b3c35314c10d661ac83671c6238bc5234367801629521acca6306a725ec52f400b92ee2942004c00913f6002a1a8c00913f2002a1a7c00913ee002a1a3c00913ea002a192c00913e6002a003c00913c6002a002c005135a001a18dc0051356001a18cc0051352001a001c005134e001a000c001134a000a18bc0011346000a18ac0011342000a182c001133e000a17ac97d12f22662179c97b12ee265a178c97912fa2652177c97712f6264a176c00b12d60022173c96500150b8e4ae800a85bf210400542c78e0e001a152c705000d0a8e3818006853b1c0400342958dfe001a139c6fd000d09c637d800684df1be4003426d8dee001a135c6f5000d09a6368800284cf1b34001424b8d96000a122c6c90005090e361800a848316b4003423f8b56001a11ec5a9000d08ee2d380068473169400342338b46001a111c5a1000d08862cf8006842715fc00141fb8afa000a0fbc577000507d626c800683e3135c00341ef89aa001a0f6c4d3000d0796268800683bb133c00341db899a001a0e7c4cb000d07362638006838f125c00141c58926000a0e0c491000506f62478002836b123400141a78912001a0d0c487000d0646242800682ff120c003417d8902001a0bdc47f000d05e623e800682ef11e4003417588ee001a0aac4550005054e229800282a31144001414f889e000a0a6c007089a00120a5c007089600120a4c0070892001209ac007088e0012090c007088a001208fc0070886001208ec0030882000208bc003087e0002089c003087a0002088c0030876000207ec00308720002065c3e9001103161398004818709bc00240bd84da001205cc26b000902b61348004813f099c002409d848a000204dc243000102661208000812f08fc0004095847a0002049c23b000102460aa8004811f054c002408d82a2001203fc14f000901de0a6800480e7052c002407182920012037c121000101b604e800480d7026c0024067812e0012032c0950009018e049800480c30244002405f811e001202ac08d0009013e03680008093019c002403580ca0012019c061000900c602f8004805f00d4000402d80620002015c02f000100a60168000804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19444c142218bf608842ff466b980a301c335898283b307644c2443d87aa10f2374c057055d1b4e49889828da3152c17a46cf9236211c48646cd876a0f044cd45218a4225fa0ffc987035605b411381fe8d9726341de835c8d9326341af86c586fe0e0417940af815602bc17743b7876e0f0c4cd46c38eaa1d7c17a46c193161b9440c877112361afa147c28f13110806100820b13c21a4a35fc797131518f620584008c4b21a44c644c18f7213043d746238ad215ac4ce45f79152229445188a705ea158c2b2899c8b5336bc4558db08b4f203c50a88108ae304a42be456f875a27bc1d3405d80ba26220f4cc0503d2301a29bc56f0ae2267215bc6250c462672133c7890a6d07064c385b90c6a1a22043c70b05e100f63c3803c807f099c01ec70b1011008e4c3869f004500ee2748789101100e66fc8dfb0bee24844c540338c06280c30040298d3e1a22012c7d30f9a0bd2011c9870b66138435b85e2803700ec01e803912fe00cc01f8003004e00a40118025060a006c0e080f90b4e16a415b808713050ace15989888aef20ec31e426997722f3a11bc7b914161eca07cc0f91301070600d803b007a00e44bf8033007e000c01380290046009418285a70b5216140e0858d130507060e08984838b261c2d986908383169c4bf85a90b0a20844c481c1107e07340e241c192fe26042bb80fb046e0d0c19f89870b6613bc2ba8691038207dc13482f0839b0f541d241c58b4e25fc41082b70af616a42c2898f038a1afc2bd826709be073417a86d70e161d1a35fc2f10b0e260a358c79f1315071625f81c509bd1a2e46f83a484d3099c385880e84cf099c13487468d03181c2d885830b9919ee10089868cf30e5c4cd46778b7219ce2c485808c7b1af431e467187aa0e92325cde3068e37922ecc9dd040115de4c0822701f513060ed8576896736bc6d888b911760bd2076c981011308c407d403581f6260200dc029004e006c46c83a68037006c01a8085004a00e44bf803d007600fc0018027060a022401a803912fe00f401d803f00060c1434f80871305022607689bb0111072617a86df0f3d03d641b84de81db261c10186b1010e260a045c981137603d2043c8210952192a01ac025007225fc0768821006600fc01380230966022c0e4801b810a03b401a801b002e00a40118011001a021a042c08509822602297ccf11a0d07264c3897f137607244c0852f04010f966b383251ad109967028670811700940118029004e00e401f803301da12cc4bf8821006a006c00b8011001a17644c080851376021e045808684c7260411680f4811303b401a80290046006c00b8011001a0224045c26301160f9413240ef93120f7415940ed81da20fc07745f38be6383a338c5f31c190bfe17f898a81df009c01480ef11b20e9a336c5b10b36143a322c337133518f64a789668bcf24ec49a899c8b3f175c2f385d081df18f4076803b007200f401f800301dd143644d898e81df25fc2cf897f098203bc286857b0c8a15e22cfc59f130616342c246498c92150a330c29d054a1d1232fc5d70bce172a325c4a30b3919164bf84c10a1a144417a84a913051446135826d0e89143628685110c8a1926501854484af095c374898c8467172c11985c88af707b42bd4239847a08e42e346458a1a14442a1457b8af60bd215bc2b712fd137626e849a8c7f08fc11d85c68c7b03b401c897f007e0ade41085a9056d03b601d803d007200fc013802900060c14076897f0b4e20842d48983094612a42ce457b8af60a8c3a242458c521602076c98101da021401d803d007200fc0138029004a000c1828989068625fc4108575130e080c358851b09d214642d385851306161c2ce82f103e21c2c3bd8747048a1eda31dc4ef12aa203217fc2fd13d20bfa2bdc1ed0af5187e304860d133917e66d783831b6117a62ed85e90b9517de6fc84151bf517d63e7899c8be738241a78e0a8be31c2c3c386d70da912ce259897e8a7f14fc4c045ef87aa263a2f5c6370c6a0bc22d5c7850b55179630686070afe144c17a45e38d1628a4348453f8a7a283429f42b7856e25fa2ecc97f0d3e138428d45ad89d2146a2d1c987035e156a259c8210b461a7c25945ab8f060bc22d4c6ab1305169e46c83a68b4b07bc11c82f48b47261c4bf8203083a14be35882b78a36283428c4263856e14bc13185a18de6263a2cfc6ab130516762c285870b1a0bc417a870b0dae1d1a2c2c5c9143e171a2bfc937127a26722bec36113d20d8a2bdc29505e915e63db8a3b0f6115de16382f483bf30140ef8c068aeb25fc34f84b28ae71b9448d88688ac3080c4c344c98992262a2adc1ff130d156635b868a8a6f1e1c178452f93120adc4f582b2856f0adc4c4442b869e10aa042c0851309082610489868a5b0d3c187842a8a571b643a344b392fe2084277851a84f709ec13a82ee80fb01f4259898a8a4726341ae8365011a0dfc179427f850609fa28fc4670c161742289c7af04de1ed2287c3170c62161c2c0450b82820dba27cc91f120913ce30f8623098d13c637787ae89bf1edc51887b489b7252448c88d712bd136635286ad1339135e48f892305f113564858a3d120d134e428885305e113464c381b902da07fa267c51f12fd133641988351339108e2118984898f1ef426342dd903620544ce42db85b6) (ReplayFast.packedGroup 6 0x387a382c44b1c4d192e3258de10e0a375a325c64b1bd51c7638e8ddf0e0a375238ec64b1bd11bfe37f8ddd0e0a374a37fc64b1bcd123e24787071ac9123e1f28d72891b12343838d62891b0f946b8448989121c1c6af448987ca35b2241c4830912103c64244898e22324a241c70f194112062408483081e320a241c711192112063878c9e88f711ec240840f190112063888c8e88f71c3c64e447988f211ec2078c7e88f71c4464644798e1e326a206c40d08f21ca462544798e2e3162228c48f08a21ca462444518e2e315a222c48d088a1ca462344458e2e3152220c48908821ca462244418e2e314a21fc43f09060d4c5ae847a887f0d9c5c443f987f2120423c845116b50fe61b38b8687d3111437f83e908820fe421f871c8df337641ef8dda868720fc4c083431311048e18b81650276048a37bc98702be0f42339c6070ded115e4c386b70e450d9648e898d1246247c22b83648cc3182c37c4623862a028404180748bef0c5c3394571931a0e042b841639146229431185f6827b0c5c0b1813d024515de00485768be300042f844c3927e263c4a0850b130910c6002843087cf2474426890481f70c5c2614049853a0a941f3866080632604024803101f514764bf851d140e131232dc8091426204232cc9830cb6282432c408b811603e22bec57d131919b6429866c8bc7178c4c3436f86de263a32bc6571305195632a89828d8f001c36342f985f2262a36ac0010da91f961a388e48fc721ac4c647dd912e263a3edc89f131d1f6644c898e869f0d3c4a34709800a1c223ebc895131d1f5644e898e88670d4421940dd81ba25fa28dc51b12fd146628c897e8f8b14744bf468d8d1a261a344c689130d1e763ce898a8f331e644c5414582860512123c001048d1e6e3cd898a8917000c245435d86ba26323dec31702450bde17b898a85f70bec4c542fd85fa262a180c30113150d1619283448b5f0c6c2d747ab862a01d206bc0d712fd0386070897e81b303644bf40db81b625fa06fc0df12fd00de18280368f3f0d944c6435b86b626321b0c36113190d7e1af898c86c70d8c4c6437786ee263a1bac375131d0dce1b9898e80d3000c0344581862e16020e9c1d3130907560ea898483af075c4c242b1856226223cbc86f13191e56438898c8f270d444af42b985722622157c2af13111d5600489668d1f1a3c4c346538ca6260a348c867131903ce079898081e303c44c04205840a261a103c207130d080e10189868a87150c4c0449b862a126a2a3c547130114f629e89808a8b15144c046878d22261a2a0c541130110de34389868713002421b4385870a0e244cd44538c1a232c2e643e794661d2a1a9c45306a62cec59e8b33166203ac3aa8353167603ac5988b33167a15444c08b1d16422c2c1f38aef01822bc23aac97f020e260458d8b2116160f9c223caef0a022bc21a9c755088e2c7458d8353088e2c6c3ca87550f260f9c5868af3088a1bfc1f4844107f21c7421f8a8513662a1a3cac44716361d544bf8b0716161e4c1f34353960a2c2c1a983e68f272bbc0548af08f23347c0128d208f1f261c3448a230d191dbe143828d05dd1db64038a3310191d8e5d9860f176915ce2b9898c8ec3002421b40f781ee260221dc6070875088625b82210c160bd238ec71d1531111e2238b24807300e46ff475f807237f23aac447164d0fa61f48ac48dff1bfc56a474393161b944168796858b33341628cce8e83347c3e18d208e7f020c41b89808e6b208401e88090e1a0bc2398c28f05122022397c00505e51ca6620822b187d1c9660a8bf317f51c8e27e86868e3f1a6434443df87be262235dc14106e9142616d840088af09544c5444d9232244c4ce4449875a27b41d244438f7e1eec4ce43fb931a09441bf836087e30f740ad83b087d711843a3422b8d76261c115898487a3261c108867a879b05ec0d0874487930c2c3e1898a856b0ad44c44371931a0eec1ae436b86e2263a1acc30508ad039e3b9876f05e1039666682cf199d031e4058a37100d002e1b5871f06b20f241ec8b6307a21124221800b079a0fac1f88b4316622d1457783fb01ca2bc45778b3316622b0456180c70a1225fa072cac915ba039c5788aef16662cc45688ad301ca149c4c040e795d62b645748aff1626039c594444388862be422680eb161d112622680eb08922c4c595800b16891c7e1b38b8c86d72e7c5ce871f06d62e3a38fc3d916be11f4242845586ce2e2a1ecc4550e3e111c59583d908922c5238fcb41088e2c9458d8b1d167e2ccc4e58b30888f0f645888b0f07f60f9e1b68af487b30db42218afa86db111c38f872307b20f9c38e836c8e470fa4563471f8dfe2b5a38ec71d13022a5c23a8a948e3b2a5402e8a968e2f31340038c4e8e23321c0028c888e1f32541478c968e0f356c41c8d588e0b1c144c68dcf11aa3742382cdcf077e374201cc0391bf61b4c6fc4039931a00e2381ce1b06a23872225ce2300123892224c44315fe112c37f83eb15b5110e224870307d2110a381c6ff15b10fa6560898315860fa403e897e881f262463d8c79081e09844c741d183a22612380c983123a164c32946ff95a2021456946fd86320bca37dc82108d21c2c3a346f988c6174237bc5990c011bd64c6827104d6219a379c65913050e466d783911b6119463ca898a8bf7))) (q (ReplayFast.packedGroup 6 0x285e373899494270a2c14282ee941706ac0d682ee940f161c1784159930e08440ac856093f733dc67f4615976618545da49f998d2095c63549f7927e109c4c743339a920ccc6a549f598d21b9c635437b86fa0dea0edc7b903b61eba4f9c6e510e527c66028665180d27b610a820f1335160e2c1858093d31b7c3a782a30d61278e500874c93c31644454869093bf260c10b858d0de504665998b310232046c17949d78b020bc24e9c23b0de5273e4c0822d01e1272e68b8d2c939334b46a049c7930e08b44e1c1670ab526f61ea83ae84bf097c12342039372080c4c345a3844e168a0bec5c902fa173a4dcca170b9526ce30585ca936336446d38db887930f24179437b86f6266a4d6c227130126ae2d885b505e126a65f38bfa8407171c2e682170b6e080a3a5c74914561d2a4d3c4a7093526961eb896e934712b43d049a18b1a194a4cfc97f08ca1d244b481a1140a14824ccc4a30935151e4c3855b13a608120d3c4670e92069c2e5445b88b60d622a0c547141615024cbc6e5132b1d1c0bf874e8393262c26484c7095a07224c9c4650a9614824c8c4c705ea1b7c3ce497d82be25ee1de856e92f326042a484bd0a850fc61de83f092ef11a4468874692eb12fc24d497392fe20ac234897192fe12bc355851a92df059c1d2496d82ce0f741d2496b930e083c10e820492bf1a7c4af4933930202fc11380f0882b24cc20a898a92a7262c256895292d306840bf87c483cb194c0f286f292cf2634494894692cb26342c988d50f2d1d0e4c5892f0e85071634c81c492c71a642e2869292c31a644afc5b30d25248e1ef83a88d1b102c4914437886e2884346495d88be0d622dfc5bf0b7a0bc24adc5c1074d1b1e0ae82ee8a3b25fc0b1892908c614722e2c5bb0b720bc22e1c5c30b8a18920fac1f103ea1b1a4acc46106b1255e4c584a7125e254e4c586e511b1251e4c687950f2e1b842c882f492831e5c14e86249097212442582f092731b6c36a4935931612b432b81f50f3524c60b386990b6e1a1a490c3bb124124b60d581229253229c45482f48053059c2db802887a70f4c4bf4927845608943464923882a2412416c281016220b2490c3a713ae0eba47ac24d048d23960db81b305dd238e12782468da704ec3de4199832e066417944158da610544c648e1908e0e9c1dd898c905b010c0b4803689eb13d424d4333866620b44c548df909a213c17848d99316206435f48cf930e16cc34c868e89b70eec21e4351903e0d4435684da914325fc07089b701b5227e1dd82790755216e6c48da4907f36246cf44899af2353c244483d9a4a34e241dccfb1a2920e667d8d0e904b334c674481b881e32f240acca719791c5e6538cc28e1f1c5c38748019816307a3fdcc0b18491fe63258bf68fef2f8c5fb47ef97c62ff223fc47f179d0d9e1b38baa8fcf2e4c5d5472986ce2e92391cb9317491c7e38f8db3107e367238fc707107e3682383c7070e3e20f46bd47078e0e362a38fc711091220ec6a84711890e20e469d4487890e2094693448788f2206c688447988f2205467e447988822004675444188821ca466a4441881e1c4465f440f881e110423c848718e1103e2078ca888831c1422087fb186d1c1638187f918411c0e33b87f7181919de32587ef17f1192e32587e717c91796304860b0bc9192e23f872317a111fe23b847f177511de1b38477174d0ff618a8013092a0ff21b3c44f06ce2e520b5c167130e05ac38f4075862a02ac03c81ad00e909162de884b062e166c2c5824489bb1e1425183150c6612fc26e442d862e213c31a867688531ab41a8882911ae24b44af412f885204ba1cfc42d073d051e216814686db0db442d43f986da2c841fc87051671113e1b6844f0e062c8a01cc64b00712116422803890af192c42b489d908a215a44dcdad1b7d22666d58dbe912f36b46de48959b5636f2444cd811b2d22166c08d9490f7351424748779a3a34ca43acd1b1a6521c668e8d3090df346c698486d99e23422435ccc919bd21a66658ce090cf120c659440d98561032430cc2d0819217e6018c168017002c5e3485d80162f1242dcb21089d0db642d836d15ed216e5798b0c8897384c22544859c22112a23ece131c2d11567088e1686a70d4c5d7443f86a62eb2005c35300162ec21ecc43f172d0d4e42d8455090a11f41a983d916c1216e21f8b9a90b310fc5cc444b9c2a112a2f9ce070be500e66fb803890af37d401c475f9be61d7a42acdf10ebd192e6e6864a908b372c325471d9b921c72421cdc70e391bfe6e286fe9083370c37f483f9b0e1c1e41e8d76891f355c247448d9aaa12321f2cd5307ca1c1c6b043e587ca35ba41ec83b107a35343838d5c907b0f946b5483b9a6e20e669188259a1a206e67c881599ce2006668872999761c462078ca4890731dc241448198ea120223dcc7308f51c3e6378478881f121c387871118da103c63e47118e22322a387c70f1931103661e840c88a330ec22844459872111238bcc350881121e3fd84870e2e30cc3948c428e2f1c5c62847fb983a1fe660487f797ea1fbe5f087e7979a1c8e5db847f974611de1b38b90889f2cdc1fc43678e0a0d9c23f847716b22cd4227436786ce2e12382cb1f0e072bcc58443e9950e0fa2248ca8507d1112e248844b0e063882225c44b1c51124624887050e06) (q (ReplayFast.packedGroup 6 0x1dec3bf82f084eb0b5c126827514b5010e0b7800d0506010c56b4385820604141c284b095c313f456e4a4b8772292a53ec8190ee229f401e82f095bf081c4e0855a95bb1df441b876c8c9319244c04adb92fe1aac55246cf927e1b3a56cc3430efa1db2236c77108d92b5e17780af006d0d662da845d06b12a964bf882108d21f122acc559130d19e66d78db1072219e22d0cc050cca301a130c2610b411f0e2698aa488571f0c2154ad58142028c1774abd87060e644c782f311722af2569cd411b4e1234568c82f1b211a7634e88cd0f25279601e88090e1a17aa196c3b50d9a2a84196834586760d1217ec9e505f92b3e09f836a959b0f7444f48ab931e0f5c1ba438d871a22ac4c74acb8a0a140c17849bf81e226fc0794ac9810a1eba50ec9870a0a2872563c3df07aa263c49f87da958301f417d49b784f22622180c98b060226dc17d4a1d822603f4560898681df016c0774823904620223cac79513191f664c787db143a1f62562c05301150f4e38d86be80fb01f41e94ac394e6000c1794ac18d3217143444a198c5a247c48747958fc628643ca4abf923e194a55ec00305e92aee37786d48bdf1bbc2f78988956b2474487450789de141c50d8ab49377213455b46f18dde1bc20e9c98503ae26ec0e94ab989de20844044ab78e1624e255ac97f008e0cbc06f46f18de20dba559c9870c5a1a643c74ab184622612557c6ef0de20dda534c98d05e2237c534426784ce243a556c2f109a61bbc555c70b0da91d3e3a78982955313f44c0457592fe11a42ba4aa7908e2a9649f890e943713bc27e8a1b12fd1d3e316870080bf107402f80f0815302a4280898085471d3c4ca82a305e92a8e27b8974836327dc3be8908835306c44c2406581b2019406d41a597662ed40d281a905e51b462a486d089af247426b825513192a860818105133504ce09987bc953f0eec4c6859311aa172254ec6b712c109861308988953703ac2278a711635156627e85589533261c27789550f1d28be27086868e530ffc5d08a2f160e1ca43b18268908b1be4422487b866621ea244cd7506661222420c6f910811c1e1ff8d7506660fa441887071b490f9619983e490b30ffc42c470f90621c3a207c3ff10620fa42078cc288f720c423d470387fe0fa43818c24890320c424048679062219a21fc3ff087d0f661ff83d886cf0fa41ff836686a70ffc1a9447987d220c41ff84791a1d206e1f483ff1062206a3fcc3ff07d21fe233bc3ff07d219da220c3e907fe20c42208ce8952f0fa41ff87288e0b0ffc1f48704952b0fa41ff8703183d11fe1ff83e908fd11de1ff83e908ed113e1ff83e9089d03ae1ff83e901d5192e1ff83e90c962ff244ec6f9113900e637c803890af1be442b471d8df21c72421c6f9108522266ba8888910b35d4442448d86661232247c3331a8e123a549cd751af920be6ba8d7e89cf139c27582f08dcf20bc3c942578dce095c4c54a91827e1ef23bbc98b05e21ddc36c86be951b05b40b782ee94571c945ee8be68cd31984231860b15191996334866505e926be06f89af01b91de63cc8a2b0f351dde3bb877905e1295648d8a54951f1744546ca190b952a2e1ee81690749298e40e8a6280fb01f44c142ff93160c9c17f4551966615445984a89908e24a43cb449191be12441784225930e059c1128206950f1174542c6ab0b912a0e6d78a731b612a064c38227014a081253fc3e907fe11dc3b1826885830f140af83a68413261c108815f04110afe15f82c1133529f6386846d9032202222cc46d08b20d6253dc3c502b60eaa4fcccb91312336c66e89f5858a33046518caa9323335c66c82c5194620521c7c8ab071e263a42ec699130512464c6891b0dba1892005c3ff10ba12445d0819b1322002a248c43f0015066e0cd8b8e87ff0ffc4c143e987d211ac248483193ea27e44c543339a963524199883112fd26461ec8352845b26444c54159930e0294116815894f3057c1ea83b094ef13ec239895894eb0f541b74051842e28d4329401b80a2006c01b4a73918e231417a46d78dae1bac36a4a719666041c5984a5994b21f52537c98d0dc21d3c152869094db0c9c18e4a6b931a1644534c6db0c4906f60de815105e102d605a80b31011285e27b84fb05e127a64f4898a81a3206450b40c981a2032417c4a6780ae0102532c29504d61ee2020c041006d14f62c385c8829f05440a7853c8a87150c0bb853c9327263417a89470dc20a943a7454b92fe152c23289930a9f28143e2454d8a9a153c4ce4993932625fa531c4af0d7d234e4698a5e94c323442c9858494bf0efc4c64a5d849e296a139c74904e61d1a4d0c9830d56268252dc25d048d0686062831105e505fe0d0817f0a31296613887d68aab100c20045538aaa154c4ce4a5782be0ef41d34a55908e241a4f1c9e30e9d0b2616482f294a710842004a51810601d2527c6070b1a10e450085d0949b01e43114a4b8766266a4e1c987044a270a524c60705e9291e6dc8dbb0bf236646d143f99b4636d21b6c411085503ae1b680eb07f12916235846901b128d62c98982945f124423583e8944b32ac66049eb9b5e231c6d8419b9766066c5da436b931e0dac4f5837493bf260c10b89df0b1a08f42e747b58f8212f43da4a1f9b1a368a30dcbb30c362ed250dc101130107b635881ed0d7d) (ReplayFast.packedGroup 6 0x174450085ce91db2a044c248e78a3e1abc540898491b31b044c588190b2a0d7446988d9131620640a4811f0992247c4c148d98d522d841168a491047119c4dc89828d5316344c143d381f617344c788d313790b8e4c58149023e132448f898283ef262c40c883715ba196c50b81f70292047c1e987b483ef262c40c82e31316206410181f70b010f4e47384c885c7181c5b08a4883ef07dc47583d28407161c4c141f78b9a160438c88eb11b10546360898b103223b435f879b093a1f04524815113022b7432d8a170e361c640fb85cc82a326140a88633130505464c380a5044e2a044c186af0c622d2453e815104061744469859506b9071e4c385b70b6a26ac56f81c71692260a0e3cb2d1302089c4c2417385ae25fc5a585750002025c00a801105b60b5c3c083f507de25fc59e8b4b08d2262c40c817305ae262c48f898282e71afc3cd849d0f7e208c5b288fd02e6260417185b70b6a071c5b389c485c72d8c2ca845307ee1c6440385d105c61aa42664b638d822d8c1ae4b6592fe11a44c5881916d216dc4d584e9165a2d9428d4b69931620644bf849d10461e6c3df87bb0d7e11a45b4859508a60fdc2e882e30e321aa4266899d129e201a5b4c6c112fe2d8c1ae4b678d5e146a5b2c9810d5e27122cac59513052d8e4c58819093a208c23488d30b961aac4c14b61826a052c1164b4b931612bc4c1458181f62d2c2c04b3d85ae262c1f78b3d0d8212bc4c14b3d812e02744c686cb14ae2cf44c34b5f908e15ca5aec983094e18cc3294b5b8d2e1a844ce48238c0e262c305882314912d66304860d09992b0e4aa862d153907561c68ac280e7261411381d500e607425abc7a709352d561ea837896a726341b883bb011b02343cf4b518b6e15ba5a7c9fd0a3214043578204969b0f140af856e94eb29d44c74b4b931e050c53a4ae192aa2b824dac08115f905ce00a801109c605ca217c633085d0ae6357868e856b262415c89b505691a5634a86b30d1d2d26318863305e12d1e66686c3199d2d164c483e300b60aba4d6c9ad0a8d2d0e4c783e30a1515a620a840b1215158e2b18569096503364c0833f00ae00dc066841c911330c43578c2e86a722241a989db17510d4e1a98bc093b72ecc5da89db17412d066d78abd1b6125764c1891d0ca513ae275895c967f237c4eb4b3d930618b448f84af0b2a1a6c3294b3b931a164c3728691162f28fc3124823895613222aec19105e9155e2ab855d05e9084e1ef83a4838f071c10982f086570c9c4114321863a0cac190899a8a17263c210850a88b71c3422d4a6782c2299a3f1c98d0fc628b43cb462f8c5e260a2ecc983123e1aac3188b168ac3261c2ec85608b47168c4c340e78db2039c36a47838f0613c22fac7411a5111d63e385f480bb11d402e89808f171e2c31249c5930e19ec4e2820690bf217c5f98bfe9673263448e8624961b20643b88812910b260c48e81e48f8b1f140ee851a90f706bc540475d93022c6c22380ea8a7b33343ae8cce80830104182803705e211ac29e43bf877e2632100c2010d1120be43d882e891f123c417447b891e2212222c44508f510fe21f8bc091130d4c5e1482f905e2222388c82f1b250f961f28d251a7d120e244883107d20ffc3884481890220c42418cb4954712046584a93890232ba1f2c3e5152512366a1848c89cb02a42728980884f109c4c24501815214044c046af8d5e260a27fc0a909fe2602514c121161905ce16d817293cb28a44f24a8995122632248c4911319277e10889de926b24d44c14a5d8eca129c5514285850a0b4452e4b1f8ee22c7a59bc8510dda17c20d8c42103612a7e1e28a9e94ef18b41f34a2f930e1adc5174a358b6a29da10bc211042e28d42e74a678146299a59ac211042e28d42e44965877625920e2c1c5130d13d631584a709e9248614089208d77263c21086ba87fb00341fe4b2f850e296a596c77f154526ee3c389ba957b0e6c55e4adf95be261a3bcc779131510de21b89868cfb06a42db867d0ab51f9e42c87e6901b2074271880c9657260404080f69653089c4c24b27927e2432079c98101f227140794b2588d21614469856e9647247c4844b218c5a241258fc95514312c66372892f0f412c5e2c3865294ab1da449f8a54962b24fc26a4b1387760e9a588cd4109192c36586898c961f238c1774b0d925216443f14b0b8456151a2c1c5970b050efe1af879f0b2a0efc2e44b09835e294a06bc0df1382035a060c33f063902ee05b80bb05dd02a605480c112fd2c0e43d8884960316a44c74aff85962bb44cd431186221d044c541738f0212544c58837103a2032097c12f02e52bf64c080f7136a00d257dcd2915f32a4c69e83e495ef22fc6d842639302016c13149fd92fe133c4fe85209493182c524423f847e0bd2188cd1f0622348257ac01f003a2ccc5988119021225fc2a889809393345c4e4848c95e717e4259898e95db33345768cce8597333c66682cb13110b3616582cd13352bb61668988907b20f424447138e26333a043c70d010d2bae083856712fd105620a898295d3263c1c0813906d52b9e4c0822701ed26be4d7897e95372fec6074a8588d22a12507c97f160e2a6a4d8c843105e26c2403c811141e201a531c91f14c52b960f481df13350cb615f832c95c70dbc05c837495af26342c786248507)))) (q (q (ReplayFast.packedGroup 6 0x4c43de4223931e1664111850d047617ea111c22304821432220ca590e4a02a465c844096970e3418c8a7292c7162c59c453b8a76258a577c76f0ce11fee3fd844486af2474590435586aa0d5c17c49ff8dca2d824e9c77116451e063c0898f1c02251470147819c02109c701472599c61e0467245a598021c92262c4a90b4a1312448c143084e22441b540ef81de2622346c40b082a1a345218908898b133c4ff84c48da709044e9465783ce26122d2c6530b4a195a093c1270da529665e481a9179528ae5f98bff145526c62ea85dd14b122ce69689b0915b2b446d346eb829604d449488b9131a0eec57742dd85ba1ac2363c32f16c91a9e4c6825506e117c60b086c680e701cc4c1455190021c3a039c98f00e62d2437585f0899b263412a8b6680e718b44c3877d04de26144c78135029a01cc2668a0f0dda26043ec87b30982089c052808506861fc43f5867d137e01744ac44cd80e62524316877d04de0a744bf84cd0aa119464c382270176151a266c29d04da2d8c4c78989130e052c09a814d0dda1f6426088b3125222e445684cd0d4e26341dd8b4d16a215f42ca845d07db2d642e84073931e18b43be826f130a06a414e814b000a04d40a6890d0ca2283c37687d90f66130449488b9010a0d0c4c683bb169626341dd8981130e029457384b100e60fb43cf825516c12d2e4bf855116962d9e205879e96cb011c14c4af1951a0e9a453c98d114e1e52136c26d054a1f62577c40b04aa1e7a2a8c98b095e1542555cc0503c6301a54dc1e717ba301c5f38a9a946f261c11380bf0a8d0b1e113815f04220294105426f84de0b1c3ec4a0f931e1bb43ec82c7046d11de0548981163a29c423b47b18f6628e43d846d591a60ea2227c2f105061b52223c0a9089e283a054caef15e2111c05489808c5f2fa45fd81c6853b09ac14e87d8835306a4317898692032a4c66246518ca21f641638983130a24044c5876516c1240648087d90296263c09a8929058e28dc5a488b9046e1ecc4c0808513120a945b1897f131a102c316898710f606a4052822712fa1abc2d183fd0cfa2a34230824f077d28de3bd8aaa93632c444d847999542022a328c6ed131d18a6314862b05e115464c58651146e1e62227c44f01d6154458e4b6388be1c34410874c96c3262c40c86b0946b1c3451a4a3187760eba3eac50d14621f525afc16502d20b6a5abca4b075d2d2e12b82551381298e4bf810111cd27c64c3869b0f1d27964c3862d0f1d270e2228c0f18452706531898a9367049c1ae495b931612bc35f444591121112241c88909051c3e444870e88a32224228486191122182206c8890819206e444881a8883222422046bf9316247c35f491189c6208440941079302029408380f691db0cbc4c545d9930612bc2ec4409881210ca473c97f008a228246cc3bd0755208e469846904e51e9e4058a3d101d1b2e4bf882b08d2146a360c91f0ed2241a332c2890c9b0f741d244f98ee213e2320c98100b6273a1fac95507a71df4481438d871a0e3c17942d78cca260a11fc3c502be0e9a112c987044a27044e141d593e2260a0e3cc1117ba1fda0b9c8d307761a420a8c38f03a902760be823f0b9d025e0a882d71316260c25383f307ea247c0e3898902e6005400882db10320fbc3c080970136027400089ab07a6164c32685950b0e16341ae86cb05e20724469846113650f4e4c584a71356247c4c388190d821e9c30584670a3e239c320898107a61e6a3d3c98b094e26ac25681c90c0e293c32387a70c0e26ac336859905e216bc23088a911761734469879e8f4f263c53a83d502860ddc2d78a73070626323cdc83716791b060fb815f14ae263c1d3898d11a62d7a354cdb51b6e16a46c2883e8407285c56e41c782a20b5c4c5801500220b6c00089550d5202744c48001002a004416d82d70f02054410181c7137a234c2d9898b1032260c48f85870d3205f421c81c88d532b2c53e84a71305071e4c5898f127e071c48f8982838f262c40c81c712aa243c4298acb14fa129c4c142e39b5e36c445d8b4081cb333466780e5059108b648d8aa68407000400a801105b61e0416b898b1032071c4aa809d040607dc48d8aa7131d080e000801500220b6c3c082d7131620640e3895502a20fbc04b809d131a1b2c1de859512b626f44c1898f094e03ec5658a7c83ef26f44ea81cc82a30b5c4c5801500220b6c40c83ef0f02025c04e80010d8226340a886cb14ae0ef42ca8987075e256c4c18955038e247c3cd898907aa263c07d8acb0eda2d5c53e415185ae005400882db02e6262c40c83f307de0fd43c0809701360274000898902a216cc0e381f707de0b5c00a801105b6025c000809b0f020fd41f9817302a225544c588190406161c4c1420395961db453e849b0f4e1e6c48f898283ef07dc2c080fb11d6263c3cd849d137a1f0452488d30b9e1a644c141f7931620640e385b312aa2b2c3b6846d14fa126c3d3879b0f3a244448b871b0e322d642e641c793ca18d4565415193121b044c58819038e054447488fd11f207dc24e898b0f361f0452482030b2a1aa41ae822d11a6208a101c49d13161e6c3e08a4911d907de4c08837165a2cf4101858082a326240e3815103ee260446c88e705c623b259eca1705e21c3440742e39316206430382e3045923b647686af1403) (q (ReplayFast.packedGroup 6 0x1f9c3b18bac982b134c55d4b7781062bf205ec981017a2dda609c2610f5d02f604f80bd057526d64c080ff13692f6e46a83ae9517263c09b838106d520b62db83a48eaf0f745458747074907460e88dae8e8f059417746cd866e1b3202cc059105908b6468891b1032255455386370c6a021c3a38bdb08c208b23a8c4670eae1d42508c62d0d322842607c90914862412606c98101fe2caa508c68914221a3a605c69b181313bc3444bfd888e2ff2601c95513a511de4bf8b0708ed300666d886c97ff36bc45d8db097fb1f9c5d640078a7a001c57f4bf98dca1d1a5fbc97d13112fd637b81b9037608fa5dbca150d1d09fe0728319168d08fe13f823e92b7262465c82c5176d18662638619088511f6415895a889711f42254bd397a6261a0c3c18715212de65f984448d6312b45bc41ed83da0a8c3584bf19a5212325f7c0a7018117f644085fc97cb2a8c6624be39a56123253fca7f168d275e0db86228813086c20449a38f82268a2dfc5bf13ad2f864258ab705e12f6e4248b7a97b314142818acb10962f5e36e8aba97ab08f4263445588aa121254cc9870c5a1a6c54c41918b321f720a8c1510321184e599855716611846308861313392f4e0758447163a2c1c517c69b145d2f1e07587229413336c5b548619a1620e23a1c0830f550a2e651828a81c3038406d88a100fa1d0a3cec05300d1186e68c8d2c85171c5c5b68cb91029071e40c8b61034b28243ce415197e6261430d81a5038d03366d781511b6102c6058828b0199039e385811d01cd010e008800f008512064308480881b1034240486790c2219a5b3c40d10cd11f62f9847c88ab17cc22a486d96ce21b25dfcb671a092dae5b38d02887f10fc5b5435386a62daa228cc2908a12da65df8b68865b0f0419643bf939a0efa594c62d16512e265c4898a88bf117c4bf4a598a022962163c1af058d208e1dd8822958713f4561487b90f6261a514c14914512b6619f8ad88b0716c42c1412b8b2a04aa387cbc70e1d22ce68b88b297a30e4c1ca84b0817302e42584ac59302040456241e396662cc40f181188e531ca46d8410f80a6043c20e4bcf9a5a342c68b425984b2091a5cec08301e11e063c0870e83af2e746d741d1916236c2030c1d100c2075a3aac9430ea91fee60787fa979b2fcc3174bcb9a16344a381c08509bd08b62f5822c888b1c0c22247db92521f6a3f7c4e909da0bc2134c2690fdd2f264c38227035e151a5e3cbdd0f012f165a486c097872f0c4c34265908609925e1c1af146d2f0625f864896db33645b64a9b84561a3a3aec1ab152105663ae844702b22c120d2c269000a2a6c0d24ba79666043c598475f96662cc45d3811884cb00e442085f30ebe11f4132844a939b26343cf89cd06bd29fe18d80e49003200438744b39b5e36c425986fd87360e6437e41e3800a155a0abcc05180e078c53f412782ae049a397c23101e1186e5f98c0f038e186c2d041e7980a301c2d081e703c61cba5decc05180e079c0f182bc97771c446d3420d841a082a400c7591001186e30d8268915f22bc2a6417b82f6146a5dcc8bb15792ede6608baa9763309c2284baf9b5e0e346d84bad977a2da25d5ccd716d92e9e18d8556974b10d44944ba38e4609a25cfc8190cb52e765c58db0973709a45f4475984d21fda29ecccd199e14f43ac899c97331d7c1324b97995a33025cacd131727335c5b68cfe932326445b645e78bce243a5c8cc2308892e361348be917f51c16382870e97170e641cd82f297131b9448d81ec969736bc5a58db0970f181c2c785cc824f06cc0934b85954203b25c1cb7d1071116e237845a97031a644c144f5897e13d240dc81b088220945bfc2c519452df640a882496f71b6455d4b798f821de24dfc9bf13012c8648f8b2093d327a417a4b778962022a32bcc050cae301a3aac6b90ea92ca64c381a91652156a5bac227017e156a4d8c9b11491088621d82f508e20882286c79f06c210542864b738c0e16342e847d5931e166445d87d496e322dc5ac4b6f817e168a54bc60b08c6172a384c8b90e11296627784e30b462602267cba114b105ee0bd84ce94b32a5452c4a7f8cae0bca116c769045929663b18268932332e44c48cad198226424bcc97905e922264c681210292164454445ff93ee10844864191980a303a0bbc177032217fa42ac31905e920c648f89828aab10642aa480d82ee1462394c8b1116e267222fc4ed08be146a392c8b905e91aa64c78d991b461aa238fc85504c9122620184071335121e2718483906e203a1ffc765106e2032054c7250152296424143e98e4a02a452c8889091220c41f483ff090e34e237fc0a914b21ca237cca59015229fa199c72514b202a444486f907fe35d4199883107d21c7c37f47078e4a296405488890e0d20963928824881f29640548889081d1c0e0548a590e0521b6392886c8a5f1c94297436781520d9a23cc725015229644448478903702a452c881a8ff302a452c87f88cef02a452c8676952b02a454b47058152296438247818152296454a447f8152296423f40eb815203aa134ca5904d1192e52c80a90c95002e52c800b17b22fc22f9c7810be509963c0826496db1c946764b6b94b22f525b4ca5917a52d9e3928cee96cb1b442924b63931e166412087d496a3263c2cc88a90fa914362ca86528263) (ReplayFast.packedGroup 6 0x204438585c50d1e021c2c3865904860f7461a84290052021428588cb130a020c3a38a5b04be263c3d787b71286110a1c9c0350726040c2018a4b075d0e4e04e896d12aa260c34c868f04560f7454d898100b61e2c014803502062c8425883af14960e4c4e74b3b9846177c2e7450b8eca2f543db84df130a09842854b21811a292c1ca89ce811b02341ae49cf985a2612425c84b01dd01de047807703290fc61ee83a5153626044aa809d1856029c19f89830d320fc41ee8b5f02d62c8453687fd10061fa461481a7012a2cea2f1c9cf0bc52cee0e4891e953713f44aa83dd130605ac1d242639302016c1318a9b083928fe19e841f0ec122f6159884b815a0aba1bcc25b06f11e2e2d983dd074a02744c183dd12aa059c0b58a1d0a061e2c42583af069a1aec4c2478b87ba02745ed89830b261a641f8817d125e1b9443981e51252309a0e5c69f1811026e07882af009e026c3a34185814600da04ec98d13061a642c9892f013a2d74116884d0b8a26344c1809d0c5a25541ee818511a60eac0b5822d109a213c5654185931a260c04e862d0d321d3c497859316ba22f44c0805b12aa0f740e5884711be263c3c581850bbe173a3c5c5050d25072e3c58904813b16cc4c688d1130618b459d898d130624bc2c9869907ba079404e81cb07ba29ea0e5c17d012a0bd43718691147e309a04ec9830d32263449788bd1302016c4aa83dd0dca072c4c7896d0d1e02740c2c22b02b60eac0c281950282261259dc98d130624bc2c986e50c4922f64c18699131a24bc2c98b5d117a16ec2dc88d1092122f64c1895512da28422a6c8bd0a9927f636889fc964714bc4374b2186522d7c5f74b0d8b2a17320ccc15b03320652566ca6705dd1a863b28a6e86931a841a4451d8b8a14724f3c6990b26173a4b7c3eb05e124963b289250f7e27fa49cc84917ad245e52485ca921b0a3c40c85a68047305c01184468abf2ccc2af8b30913f182c2e64829923e07222b9c6e512362fe4151846111be2b5a2aec2730ab90ade3df82b689eb234c1d742bb925e072a11ec25b05e502564c1858d0b9e08f432c4029812a00a41448771051e20642d3834312aa196c4c0846d0a06141427f8ab912fe095c15d89830c5a247c063898f130a06c40a08231158a26d436288aa85771dc44c680591236237c22787a912190a4646885930ae508b6316895509f1072e4c688d11675008e0118b06818f18b404fc91f181d01664c688d10b12213c2b940298b6608b404f895500b225fc014862d130500a62778029159902f661485ca813f08b404a898d0ed20f7405e898280b302543b48059127e25543678982812702143c14059930a01644c0809512aa263c116876907ba027c4c1862d123e1b3c0d884c3012602f44c68a8b0962031c4c0805b07ba140407680830e8e227a063c16b159902f64aa8b210c5a1a6453b8593109e29ec565816b0d260eac4698c3680b308b41ee805913ce0eba02cc059106e02544aa84fd018e08b43b483dd131a260c34c84f51642237c1d78153153d01661168985012a1da41ee80590396260405e805b04620cfc14889bf010625544c186cf098630ec1d541cb87ba25544c1896f142102f64c0823100b6263c0a083dd014e0cfc4df80bd0576020c049874705de0654047807f1156072c091434990520d2215bc7bb098e119c15b479386860cfc31d46cf8c5a2c8a061c7690d9d027e061809f184908b612b83dd045a25fc41584ef12aa30a41f586fb0bd600a41d243499296245c3c9422d930a2c344c08819012a1da412b83dd18520fac116898d075e0d241d983b9127224fc5c2805b10322554428885309a62b2c18a849318412e161fa86350c6e17ac0438aba92730f741d281651302016c4c78c250282024c455875715aa106c2128083170908b612b881918520fac4aa8769045a246c4c78141074a30f431a86370bd6021c46f89390bfe1bc21f5c70d07d52c364aa84fd106e2c34386870b0bd60f741d2816b130530f63b4891b120a242446f84c3062a30ee0498746984b263c0a083728bc72a6c07840d18d3e13842f140958b663094144827910320a3c3b285a7106e260402d834307ba03444c18c2f012a1a644c28231137e1cfc3b78747024e06cc09d8123032a30e62ca8bb78c1e2802068c8191306095c4c6892f0b26234459d869101a2261435d8a7313471d944d14b178bf236d20b9cb1702e524c60b38bb7126130de2ef85ce97ab19642e7817d17a930d60ad88d894df20dc27e876c813b260c4c6892f11a22cec2c986910eca20644d186990b9202742308a6f184e30ce385862887f3263c6cd85f907f130961ee8c31130630941ee83af069225b46168984986316dc1d24c2f92fe12bc2ba4c2d8eca1a6448f86bb0c5a255450e86890a061f0a615c5b70cc930a646983ae834b072426381a4984f05f44c1892f03ca29cc35d8984984b095c1ee89830b661a64612898d04ae0f745ed89830b2624bc3488625147e263c049875703ee0c542e4846111bd30964c1898d125e2f6c2c986910c4a28fc5a189848e8f05a43a34c2391a60eaa610c3dd0eae024c15746218c42110a28ec5890b9112ae6e0884282c714740b184ab13f90ade15b85ca95ef2bdc6d74c1f8a0a140c5f04977810e25da22cc45905e1307625f87ae974b228c4528ba4982f))) (q (q (ReplayFast.packedGroup 6 0x7344c74ad795ae262a590c847164d25764c1859316921aac4ae4b1794ca0bd2502c31b0f2127de43f87ae82c7058c4bf49d193ee06c452089028f732a341d24377927e1ee21b9c98f06ee27441b949cd940a0272313c6270b95094e12989cc8793348418883c88a8b260436882f5097a1512216c589085a17542e74ad7849a0be2567c58715092b364c6837b0af9017e144805e9593089c505855a956b2ad44c74abf8962078455046698d3e16cc3344abb931a164c48e8940848f091c17749d780f2275a3a7c07d0e9d1e5e2c9891d0f2d2ad612d8b429563346443b8b03112a2274225871f108636e46d38ad11622297e5e58d2e91ab235452f4aad91a60e9a553c343067e1df44034a9b9306262c48f897f12e612bc2ec84ed09d21dda53ec763175929ee2db83a694df2e845c787631745278e3b781cc939f1f243e8899c9383263c2108ace93671aac5b9479b822603f4088879a935f1b6c55d49a787be28c24cbca350cda0bc24abc97f1042152a4a1c1a9035e1352498c479107a0fa448dc74119ed05ae4c7816b05e503ee31a80fa919f261c31688ce81b725fc023810101b524462148b908ae7262c40c898d123623444ff8b890ae509965cc826510b62c5c42048ab8d321cba425cac900691e2e6958af88eeb18b455a42a1854201a23b9c98d04aa2d4a39fc7c514911cbe55f89828c4b095c127862511a22632394c2f3057a096c15a40678b262ce2031c06700c51b4e03d89ae8d971df455646bb8ede2b32354c3dd04f229ea32cc98b0ee2270232ac98d077a26cc4c645e3923a237c48745bf923a142e3be8aa689871acc35c844285bb110c16e44a587be0f542cd87d685fb166c2df42659b32363c6d186a91b76099217dc6af0d322914057898680db079436982f480c7262c03682fd0949015602a806305f51296036806705f5124e1788a1712b110a6223885917522eb45e644239b72098e4218262880716cc52743f588d223442e943f1864e2fba1e8c62b09350e4e2e083a4871f2f3422842cf97e61e02164c7291b5d0aee4c080830e5d0ac64c08b1d14e22a52152c3d70759098e42b871f08a9090e14789bd131107064c5877312ad04de042853901e1049e0d4862d07a103b649f83f4813b260c48e865480bf0ef453c40099306255402f80090ee2031a03bc2bb1319002602f80090512260c617869910320a1c147895507ba1d94537890d101226041a1809d00b626344c28231137e1cfc3b78747024e04ec0d985b3032a30e43de405f80120a2413c8983185e0a3c4aa83dd131e11b43b8862d09fe13f44868981068603b402d805f00120a1c1448955051e11b427f8983185e1dc4486834309fa01dc4c2405f93a6109c545805f04622612076c98f068613f44c0805b0a0a140c40c898d00b2246c37288d111be265c565879515ae278c4dd82a505ea098418c82b100e204dc1c78372813b0024144890d068613f44c0805b09de25fc1478bd9130a0c5c118876f0e7e26fa03bc98f1302016c1ee814101162b1411886bb08422b8c07f89bf00ee0bca004c0091306255404e8769018d0276076898f0012260c3168699013a25541ee89730382260c4aa80ed0c5a2a720e0c98100b62ac456c89bf010a1da436789a7084e2a2c02f80a5014e070453e405f9302263c02f841d020212c40b5c6c504b60dda076c0ed09de25fa077c97f105611a428c40ed89fe263c4c18699001202744aa83dd130a05043b486cf13ee130c5458ae31156098412e84fd1302016c11884b1136a022c07686c503320d0c0428083000615e43a384c7184616cc21c407781061d1c03b407f923601fa074c0871221032e25286ca81371adc4af407f91be2412004c009130618b2038c2cf0591010611982f480532064043865a801325541ee80ef12aa2a6c4c089830d32002427f80a50f1d00262d9809b13061a6454d898100b61e2c04e895500520f7403883dd01360274611881900121dd44c1869907e22a6c4c0805b12aa0d0c3b688110a0630d4385808700820c5c2c3849502fa172421c871b034901c62f1826301d2032c2588071082a102c03f40ef92fe1a7c2778c3112da1a22065c05b07ba212a04dc00902d205944aa898302d6140c2db8699126208ac24a815b0eea0fc454d898100b60f7440c809b06862044043858718522f542e4871b038d00264c18699153626044aa800909fe02943c7400993061a6454d898100b61e2c04e895500520f7412183930486260c4aa842910321a6454d898100b61e2c04e802907ba056c2db89310bc6098c1158085020604143b2842301de0abc425841508160984258831b0392002420184891496032c1b085950a3d108e0828103010a16dc0ad84290d320abc425826109620c6c00485b702ce2c821c9c5b30bc6098c1c980e9082a102c03f43939302016c1ee85e304c603a4038884b096101fe61188190d321d9442584b1063601dc0e484670c16172c1de812906c101c603b835f00fe01c40ca400980120e246148423056e1ec2121c81913061a641f88a9b130202744aa83dd06861d9424988110a061c2c043896d186a17142c3868f167602741f88343153626043b2896d12aa260c34c88190926140c408870b0b8a1a3c11583410676016c1ee8393013a0fc41a18a9b13021d944b6895513061a6440c84930a06) (ReplayFast.packedGroup 6 0x26d261cc981014a2b1242ec11d0b56217251dca490b661a6452782f508ce147c50ac5cb0b2a234c1ae45c988d6012c2e446878d1e28543434781945a1d0469441d580fa01e435f8982826715443c081d5026528b667b883b147528a64c6891d108e259c17a8a2d145130de4bf84690f892db65b68cb910292fbe1948bee95af0d041f0838891db01f425388ed15ad2e064c7825d1685068601280030341290e2ca8b810ba1171e2e385cc8b1326342c487950db60bc20acc353087e0f6442c8ba102b22e3a43fc97f095215d22fecbc1130108b61168a431805153e43f85fc8a43153c29049d1822603f4468846113a130d63578699040930c619f80bf05a60c72291c98d04aa0eec0468523057a1b1a16bc14d05ad1d8611383d5068210943b04c2199723082616c7690d9d30ae13c81f6984f32e44c4886910d62dfc5494c21954633144fc442395a2108a60ec47109151fde0af85608f13060c0ca473f97421d8c52b421f8e7e172a0aac15302aa1732106c21f041900ee410803a836f1e240db44cf899e1fda4b1c96313192ed6377844e940b28141e446ff963a26044bf8a710dfd078e0f18d1e9767263c12d837f06e52dbe5f98bfa90d321a465c8cc49427284c4a24723888e1c8a5a2c3c5075505460a88b9094af2ea45d64a3989c62c1a4fdc84701d91eae03c87aa939f24740d885bf131d07be0e781ef0c9125d649f8769121d252e10e82291335202e5b789868eeb0d2c485413d8b2a04f235ecbf30e1d187635a86bd13390a4e1498ca28c2f2ecc5da86170c3a2672373c81d095e1492351c6a312961b9a0fec955101625fc01f898d0eea07f427f877d1042262439881cc8eeb263c423893f0efa1dd44c14431931e1bb4137826d0861202e05980a515c226023bfc98904ba2d12341c3d505120e92315c74113f509663bf8c1c8493092412c46219a3e0c1c69045c5901628e440445b98b26174a2aecbdd16f115062a0898083c7273c69041339556078a01fc03f02660a244c4452b905614aa1d8c8d10b262a12099c3b1007e07f427f80a5026626221d8c98115c104ce13c897f0ade25f44698041130504960928132861b1e144ba42f787760f741d8409b9316104418682f6807f00fc05980bf12fe26044aa809b0c5a260a29dc5b9159d11fe2698a26807f00fc4bf80a51302260c561403f930607f45898a57155a13fc02080a5130225542d9882114ae11a401f86990b922b3c2ae84a30c8611fc29d8c208abb208452b84690d3214942a4855d0c56026a020c82108d21a6455285750f8a128c2ae870b007e09cc4cf86830081157641084690d3227442e2858d0b0e172c043855c888b2f743b1844489e713cc3104131824a04c21c5c8d10d210e1e34c8a60870b0e141c3838b154130962db83a49847164c4e84bd78cae1542326c2790c99195e32b8bd69443261c2d984568847369c44b84228b8f28842e34c21942e021c40543d386ea109c1e9449b803e126a60ac1670cc9302e14783ab07aa2622506c97f12e61aac2578a0d01dd30261dd83ae82e723540b94bd988d229825ebc5a1130a000c55582f28183126419180c08b7703f404385ba88df182c237860097ab04d408f8a4908ce172a5e8c4710c1612da51fc22907b628fa0c8c8bb032125b63b7896c9747015c4c44b898ede0e925c2c77d144d286e5e88aa08867085421948e78f22000c1e442538a0a261412989888d0b237c1ab425389de13f44bf8b8513021df428184ff044e26d450d88e70cfe1a1412988df06ae260a129c98f07aa263425c816b04a610540d84b85930a13bc4bf84fd058e26025bdc8d30add286e50d898d12fa26225afc4d301d9286e33f86850b7e260a473c4ef09fe25fc1088a1b11cd01fe3b4807e964f237c48e890480cf2344033474d945a1d3256ac77100fd2b2614481f681bb25fc06e80df08d62cd2548c98f08422ba2060c0bf0181019e033898c944f24fc5938a271205299e57c8a3b90c234aa4acc84712fa26322ddc5bb12b1094e4c682f30d8a094a4ecc563059127462e285c8928b0b4c1f841958462016c0ca46d38842274225cc98d077a15c224dc97f09621b4c17941b7893e12e424d41b3836606dc3b74427884e25144c749af8296052453886131301245e4c084e3106e1922463c58f118e21ca38ccad5017628bc4bf443f887e2ecc1a983d9171e27645da41718b6e05c216ec2dd1315124e38c86df0e36245a23fc08709250bf608882fc834b06944c5444583a61112214cac9130d074e23f84288123263c4c2813903a602441b5491188fe244242ec11718291d3e42e874e8f2f1e5c4c6446d92aa11b2424c849135d284634c8982921b28444c344e18512243204dc4e10135072e0e5898681a303444c34a2f9816261a4f0ca2f130d1026198840891bb27844c646b18d62262a23ec47d13151d5646e875493ff1d9c5bd49d793fe262a485c1b3152124164858a3b120916f616c89d681f716f407d4137845604da1a4c8d706912496492898a93330a3453340e78226039a1e4c3c91a3d0dbe3c48998813302641b74aa988d60362493c2311552249a455c5871155071e0e3898a8bcf11342f346958d2a261a4eac3a513aa0eba4b3c98d108e24744b34b5387760eba46dc48d1a5234ac3a08cf710711f9646d87e495e30eec5784b3b981e)) (q (ReplayFast.packedGroup 6 0xabe5d8840c853f2fb4515426581d62162123cbed17d2169211dc00b10be2f745f5423386a608be0058bed10bd069e4c08b1d14e20d9a0d0c3d5185103ee41084ef0b8903e64698ace81e711a41df40b982ea203200ac01509de25fa00ac955002a263405c85bf130502e63168982815b2a3c0ba84b6802b13f42828503002a02b408e86ca815b0bc43368982804b1c6c39c85a6802b00944c08015127e1df453285030a0a134c4c48a1901720004377870b01ce1aec0ed898b1492284c2d985a70e6e02b205ccacb0cda260a056c7391882172a00ac93f0efa2994281850509a6095c4c48a19062e005456586ef1376039c0ed898b0816133451d8982804b140c28284d30efa095c4c08989143224fc27f83430fc21fb407d80b90f460a5401289ff0ede27bc143898b062e102c60f84cd130a2b141d185b3130a102c3d183ad11a602b42d9859513061a6451d83510b9e1f3c5ac40ad86be242c50887d9034e2e2c45d8854804b02e43d18989143203e43ab80b90f4603e44c484ff06862614562829501f6328c3fa8d350fda1f8458e80eb10b20d4c005898114e213bc583836714fa2fb442f85030a0a134c3be825719722864685893f17421bfc5f485a510ce00941ef84a507aa2b1c5658c1f1b321f5c0738d850b32262c67b8bf3081618bc2668451171e309c54987630a5e33142ae8dc113f232ac5b58cc11a2e21dc58180ad0b6603ac42c835306ce29f45f68be90b4a0f7c4c483d50fae2fcc31784510b32328c12b808d0736234c1d0835f06e21e444c18699034d02b61e4827f1a5a2eac5888cff15a2344c6d38d2911362be46c68a471b46210c01c84551732260c4208a3b045e36d2012c0fb19462c74075885906a6002c4c08a7109de2c1c1b38a7d17da217c37f8be90b4a219c5d080b90f4603e44c484ff0686261456287f51a6a1fb43f085030a0a134c3be895504ae32e450c8d0b0726009418b8acb183e039c6c2898b19ee102c2668b8f18521d8c6e083a50f722f340378c1908a22e441af8a11184e30840d3852f16d628142598bf31a2e21bc696870f16062c444c8881515a233fc44b8d131a522be46c68da9148e0994421883d007220e422a88251732333c420872b1b6a08cc6d1827f07023662012c5030a0a134c4aa8981143213fc07982ef17460acc0458c29015a041408184b1075e1ee418d83b907660684073898b0816009418083f31306233c11583891496286c55f852c845f0c640eb40258fa6009436184670e910686565866d130503e6281850509a61df44aa8257131224fc0008097165e2b2c2f587d905fa1f0c2b48863047616543c6835f13160c041cd81a081e726241578057048d02e63208d2101f6328c3fa8d350fda1f8441988350686140c28284d309de2c1c3be82571312286449f84ff00021bbc59b89bb01ce1ecc4c58cf7081602e43b783a314322624205877d127e1ecc2b78b1d130229c42778b07131213345c786f901d621641b38a7d06a62fb45f485a5071e021469085030a0a1df44aa8d0b09fe0ee446983b31b8216cc2e080f90cde19fc33a87c301e61834304844d130503ce25b85cf00ba165407989bf06be08bc50d40f9931225542e08ba10ec6361458e80eb10b20d4c005898114e22c1c1b38a7d17da217c37c8be90b4a219c613852f10de2c0c65c8c19122230846558b6b1982345c6968b1115a203e414f8ccd175633fc6898d2915f236346d4889b04ca20f441c88250d7a205207cc981026e233c4c140b9963a03ac42c8353130229c41b38a7d17da262412b898b081613345c786f917d2169467b8ca31a161d5c5d080b9071e03e41b8856e81f31a2c1af835d077a234c2d981cd0fb21f5445b88b116b626140d38ac501f11906565866d13050e8e1d1806f06b91706042898100b6190409b88cf1305133632a86ba86e33614075885906a6002c1b38a7d17da217c5f485a510ce309c297886f1606095c65c8989077a0d2c5c78daf0ec616cc6e081cd1b322f3444a855d184232ac5b58cc11a2e34b45888ad11b4e36e4421803908aa2e644208db51b46363457c8d291a2633fc5d58ccf13061cac34c83be81f31bf417a40b999462c74075885906a6002c4c08a7106ce29f45f6885f10ce021467b8d8512aa095c68585f1151a2e3c60c8763176224446e08c27184214bc5b5886f1a2e2c0c6968b1115a202e44c0806f05de2e8c09b88cf130502e61af835d11a60e8405c839b07021f6205ccb1d130229c43b18b8f183224442e08d85194632e44c480b900a628440d38bf309661c3c44b8991102a33fc6898d2915f236346d48265107a20e44128ccf04fe1cac11940b9930203e405c82ae81f720cc41a85030a0a134c4c48a1907761cf413c873b01f6000437789bb01ce262c20584cd0d4e16546048b13158e17c445b88b116b6161207dc5030a0a134c3be895504ae24fc56585eb0f8615a443283710b2a03ea123c2ef012e091a620c6991305212e20e8343109515a620a856912ea262a15dc98100b60aea50ccc4113161da44aa893f062a14142698a191305310627e89810b7a2612034c06905e509964c68d851b1a291c421803904ca112a61fca4b011917d641d85f493ff0a3c3b7831713fe0bc2026c98105e612c4026808a915722ac4c14425884a0e2261ecb4914b930ee4c080a5044e) (ReplayFast.packedGroup 6 0x5bc4c38955005a00ac01385b708ae260400780ff0102022c01a831304560ae4032400f82de261c4aa85b708ae263c006842112fe26340078988802300444c38955121a260a008c981163a29c44c78421160e25fc4c3898d0ec630645c789110ba6004411586b7104a32b42e087b313122ba442c89b51a1601341a180e5195a34d43be8955131a263c2fc8d9b1b0a00bc072897f12aa26344c785f91b36361440c898b19ee260c20584a51412100c1458d1711ce33fc43b8a5f1a262c0c5888d29112a2b4457c8da71b1a36e41fc871d0072112c5cc8dc1108100be2d38cb91322090c660862f0776370468b8ca310ee2df45818d01112a344c6978b1115a2369c6dc884300721e0422540118fee260a007c98115d2216419f804c801b05845c783d902d21cfc296876302de30644c38ba1005a00ac0178011001e0c1400685b712aa21542ac8981163a261451582af176212340e5868f0d1225fc5838825045629c448885d3195a17043d98989197226444da8cc10c5e21243be898f07aa098c3fa833f014219fc09b88bd05e609843d78427085a05bc4c3895502d216dc42a855913021234347802d00562624182802f02c22e8460c898517e6072c3448825171e0f6439f852d14562ec41578b1d0ec62c1c4bf8a711222174c65685c10f66264465c8cc10c5e2124131833f131e0f5411589b5117a02841798aab1a16345c43b8d9b0a0637b446f8ad5164e2ebc1e98cf717be360c67f881b1b82108a216cae91319098e685877d171e1d8c281895510d234d44c78d0b1a2e21dc6cd897f171e2c743b18b07130229c4488899112aa37b4216898d1b0a17e4581889504c633dc67f8dc10f4d21a6178886914ee260a434cd35131e345c43b8d9b163a2c1c4c0897f14e224444c889551bda26346c285f9160622541318cf719fe37043d34263931e17e469a8d9b0e8234b45888ad11b4e36e46e0826290cb0d0c562442d91a210b2431c42715d1217612a82988beb256c145448d82de261c3168982884720ec2fa8d2f091a11ec2114859931e0f545d9485582de261c34c89829093261c4aa8b5f0a061a220aec15d12f520a6414898a81470054607404d9302028c026458999561622412c97f130229c45838b1d18321d8c5c78bf30e1d171e52482f508ce171a40ac809051e07dc4c4438b87162632406c4e315b91fde4c38955119d14664bf8aeb095214623c0cb9910820fe46c6878115f1100e34c8402854b234c1524123801e239409147ed8ec61c3a3f3c8d114d11c5e65687168fc316f454645f58bea28b23eecb7d0fa629fa3e5cdaf118636c23dcc28907aa0eba072c0e513111ece23185ea8f4f366c55847a38ec61d623c6cd2d1a2e1dee31a846399723302050c981067e2b12044c9810106016c25880a101110e56561898086db0f7c1d741e183c20e541b6417f92fe0bd4524846302fe15b42454767859e2df233dc6af0d3219ea295c0870a560bc200dc16f00351d5e27188210f4d1b7e410848688fb262c40c84e308d211f425786ab16e61b7c5b2474987aa09e45a9472594960eba37fc76317351bf62ca8593131a102c35343d3931e2ecc36282f302722a441e9862d130506464c787dd03221c92223c447175a2da44ed87228ad32f742b48bf30eb11be600a89e48c4f119c31346e9931a1b8445346c3975a066c07546bd8b56289a354c25d14e91a764c783d506e5186646889f2804703ac0118b1c8c231efc3088618848f23441234697898e1ec2345c52d145519fe4c4876f0dd20bba1a7c34f0f9e1f2c17a46758d562f62337c7230eb1091e23082468cab0f5c0cc40eb81d62eb45b489db178d192e132873e8c832e3c3b18bfc855f148c296885f14560aba1b3c26506cd18d666e8b6a8c5f33745df45eb99ba21b22e9caa310d117065518cc68b772a4c43445899526331a228cc1108a115a66088b90887f10fc5f5455d887e2fb2005c43f00150d4e1a98bea8a5b0d4c5f6452386a6002a290c6f917d1111e22387e6899b111c42c40eb81d61f9a25bc8d307be0eba17ec8d105f908be0a4822e894b09e42914041808225fa0e9c1d30ab905ce0b9898c881b16243f142f784f20bda1f9c1d316f10f262d986b30d2e1a4a1d1c63511550e860948a4284ef09dc5f7439382da04920dbc4f7036d0e3e495869c80cf019c4c641918322263a1c4c1110b75035e06b897e86e3044c42e435f8a4225fa12cc83704b10b5e3b389388507048416b4201906e0a0c40941a79832111c42c8353034e29f4100431993022c74538864a85fb164c49486e5125e21ca159c70b0ef6212214fc91f039108be524858d0ba508061178200848f1a64611423b97521d8c5d64127824e2a6409389870c5a16cc5e9885906a63064583823b024e25544c3423b921a069c11d8a7d0403103414f8bb0824f049c58d80eb130226245618c1b10b208041a986a90e7e08bc5f6840d14562ec211fc2110fed080660d885906a62e3c60b822f17da10345158bb0824f049c0b3844907ba2622093c247174210fc052821102be049c15985b30d322b0c4aa8b1d01d6216439f822f17da28ac240838f0dfe13bc1008985035606b411f42b382be084405285611309091e5d0843f171e0f6439f822f02b22b0c58e80eb14de091c2408bcd08a105660ac8c1b045e2fb42068a2b1761))))) (q (q (q (ReplayFast.packedGroup 6 0x2372017c98113120f740ad898d0c5a1df44aa86991316263c4c28927028216cc344802f02ce104c3b08195033a2b140cf803106860cec042837b02d100be4c4898519ee00bc0ad898d0d32260431683dd00b6263c2d98955124e1a244da8bb30282066450e86870f1e140c08180890e8d00be4aa898f02820f744c086990c5a1e3c281815b131a2ecc02d89270b661a244da81990d0e177c5008595149e065450e810318322c745388b8f01d628bc583885f1762069c204802f0ba614bc68585f91b36361417b82a50112328c2e58627084611ac3c887f7030a272c177847b0246370433282a709e506764da8bb3131e260402d83d70d8a0bcc213841b06e6067413087de854f34d4569410380020bc42c385df140102264aa862d0d3226044c783dd0b661a240ad898d1766249c15d808901060d0419d8ae907022bf420d837302060a9c5ab48dd802a11fa1b2c3bb06c92176685885c918b1fdc41c847b17c621d2017c521005d217e132868a8337066c52b436781d6066c1b344f39132217a15bc2b70b1a13cc50041e188360782459c8b30909230e2428454917b00e445dc899109217e46cc482d9b1a20b242ec7f71a262c0c38f889516221c74456844b1b72217244ec9cb112f2c0c5888875912a22b442fc71d1b72115442ec84309090f9669483e4907f20fc6db47118e22225a42bc7111b5121265688896905b2b446d448299a3234ba3fbcd1710e91c7e68b8d2e8a47148c42f400b8016217a38ecded113917ce6f68856890b37b438f4333866610fc1ec8ba90e462da45f385a5176224045048d171a5a2c445688da717f6270c6558cc1175633fc6898d2915f236346d18dbb0e3a2e64005885f10ce16ec297886f1606226401c84850be638623edc82913191e265da82f08c231eec308422f829a08ba0b9c3bb02e5065e0cb898c891b03ac246476b8ed6262a17cc6ab05f10dbe274836e848f03f412346e396ea261a13ec2d104f91a1e343898680370a3400d46a98d52263a0dbc633036d0e2628283888da716dc49145638ac62622290c4470a4115f6469857c86eb098434e416982d20dd233fc2d514a118d658e8b8f01d62c1c23b86348cab1d8c48843e393c22c1a1ebc98f07c619fa1b3c36717590f4649487db05e90f2e297887087570f2c42e424589762eaa118c77d12aa1b4a0b2c8df00d9056e3d3815b131e0f5c0b2898104620a244c44231905a269442441978dc62314348416582ca00244c4409582fa079404a82f482cb05944c787a682cb262c0ad81650d0626220b4c42718260dca0b2c15b02d2059424c87f71311056e3d38ae1048a26244c2815b130a2604118898900b609144aa898f02820f5c316891d0efa24141e883e7109e1954565808115b226fa0adc98f07ae05040ad8981032a065c118805b13322d0c55a8b810caa022447280810d7626fc3c482a7075518a627e84ff1369026e15e82bf00f6026a122c6990b2627444aa89890b66280430785df11761a642c989d1048a0acc31488bc9177230c004898b130a22ec4c08ae0918722c4316850312c122f656589609177263c5c0814107ba16f43a38194830b016c0b4828d030922c63168b2691572c1c167456589762812026c9d90aca0132434c97f08ca21a20e5c86d0395104e1dc8413066210ca453c8d3077a2a123e5c00b10be2f7421f455395ee1f2c21a85528f471e8c2a8489b85962e0a204c47709de27c21c7c94d071d0f0e1e1840890ef21b40f3446388c618ba436cb330ada2cc2434c56d06bd207e04287aa850712ec5be4021980e0a0c602401f8042007c07244bb823e04845a3449f829605345a34019802e006407243d19212109c571438f903e0e3a0bcc4bb093e0f420bac17902ea1d122a9cdaf1b622bdc54188c30aa52156583872312fe1d64099484992aa243220cc41908011f7e550884a85471fac3ef82a2902f205c2d3484184c215e2414ca73128d1dae253876b0ef11fde14483f080db1f8c4a0806c8d8324fc36047db8dc221ca134c2690ad11ef65b68cfe8d872ea436147959196172a1adc41106b51e2609d87890f7900b65f9802c8dbb263449786dd0f291e9e31689550b7d0fe65cd83f88f030b4c3c0478d99ee28223c0c40b16111dee5d5862e8dff262c3b488288df3131c5bd88dc8d1f234c2b7468989fe07f4344467f951605aa13ec27d11e918d6252852117f50fe65f98bfb07f211422b5c98b065e01e4145456397ca00d22accd1f061e3482252c7630ad10f4e5f983d2884732ac211448d8ec62e6a016cb9b0059115e5cd8268885b263c0ed87da884717043bd43d397ba26a41e943f997ba1d621e9c7630ad10c4e6558b110b821e3217cc59307e90ae65cc8dc110810a2e4c5825508160be2131c1210292053451441cb963a03ac5ee8be717f6260c4c084450ff62e9c0f341c99742192c54a86fe82c32f745f38b6e80cb1be44c3400f82de261c006800f00ca00545598982826f1c2c36c837081ff1b64365406582de261c4aa404d8ac62bcc2b582c8806b28244fa8634805f1d8c60c8bf3005b2fec2b4402b8b2a2802013c7650391003e0b7800f1532260a008caab01c9003e4c28161171e0f640b4873f0a5a1d8c5d08b070e462e6c2d2800b10be05bc60c8bb1090225fc006802d0b6e00440b78987001e18b44c1400f92fe) (q (ReplayFast.packedGroup 6 0x16142c380870bc1175e04384690fe213b417885d70d9517b64bf882115351786411826a8a6b26244c18987007a23ec4c2818f03ee23c447c897f051217840b6816f05b614d44c5840b0f02263c33685ed12fe11a450786d109c620841af45ed930202fc4108805032117864c38985130600f447d81f712fe23c447c880b130228344c58781141e1b442718ada8a6b20144b941f7930625fc0c786751319063e4c3815f031e25ec4c4418f930a00f44c3815f11e223e447d898312fe063c29a8988831f29644c4818f12fe26244c686df12ae0a3c2d482f503ee10c20c7c981138a063c2b7454b9216278a29ac985007a28dc4c0897f1306263447888f9159210c43688821106e20144ab89170a9614d429f450b8b6e26ca14ac5ad010d09ae3e2899f05e908de14a826b046d0a7e4c58769053d105e25d8790807b00f44c442a582ce0a92202c98d139a01b21ffc405082e1002121c08301ed00f64c1803d185e26144bf803d1056260c257898707fe1aac4b98a0d01de13944c082270a16032c22f820d11aa247c121879512ea19b42ee42439302263c548885904862a9c08745dd81fe2d22295c6d9140e147a285c67513190ffe4c2803d1306142c4bf83ff13022f2427289728a17261c4c2897f007a20ac4c184af178626043b284e312ae25f4564815f131a263c49786e50df22c62106c4690a56199456741a188d230946148acf0a5500f64c1897f131608344c2803d130a25fc1068983153219d40af8a590a1500f64c6840b0efa20340888981007a139427784e914b2261c5e485b702da05bc24a86ab08d20d4431e8b09084e263c3ca866d010e0bc43c488070dde095c3ec862b16e20efa01ec97f0efa208401e85c50e62068454c45a992fe20840db8549010e0d7c2c587210e362ce2285c821007a24743be81110e622d240e6850b131d05465fd815089d716a44c641a197ee1aac23485ad010e26ac3368acf0342263a1dbc5f512fd0c7e3c38b10841b262c4c1897f05a60a244c2874d130220842f0828913160b4c4bf8821130a260c34d84ef09d625fc4c584ef13061a6c3a68981130a0a24169867513ca28fc0fe815f063e08341db87a7131d13ae4c6863d0c5a279421085b30efa263c34986b30d7225f420184690cda21fc1a885ad0bba021c40988330e12244c3e184eb08b617b43ef45e1930e202c51b80bf0b6e19d43558469131a16b431e840b0f02109c4c7877d0cda021c0c884ed0fea1e5417887890baf1bbc36b825703b61e8a0c8c97f0d5611a42d680870cea26342db8c370a3601f43a18a8d0002093c12f82f10c560efc22d83590bae17840c847df89960bd23a6c98312fe262c4c2874d130e1f7c4c68781131e137433680e88fbf260c4bf86751592263c26e85bf0c6203a23a6c97f09de18b454e43b794f210641db454b92fe152c4bc4419880a10622fac465133e25a43a645ad92fe128c2d64567960a25fc5d585f50ace1c3a2efc5df1b051f4e41d8a668f0f2f2c414458f9a161fda050cbf101422f8a1fac6070b1e16cc1fa477f87be2d4228ec69f10422344234851d12ed1d9e5c7876310351ca64c380bb0b450ce636888b5067115966c2898d15e62d1c3c34339915e1b42191c49906460c7218fc339063d126e3948988872f262405b80bb0ede1dfa1bcc6c506f20bca1c8c0190ac9091622c8245093503a641b877d01d109be6518cb91312347c69083110fa61d9a086c3dd02ce09ba085cdaf1b620e440eb8397021604323e6c3530a4513ce67f84f28f4729243154111822203f42768734853b2a34137c76f074909b6137829d04d91e5627687948c57285450045dd896e17742e5431f863e0c72087c109021e0bca279cd1309e5118e25e864888b3118c3fb889708b218ac4e5410993020424595479589d2134a3c7c73b0d95199623485b50cc9032e4bf84e901951c2630f8795133909b64c786ed04da1c22086c10d133519be5d0866e8acf2ccc5988af50ace29fa3c3ca0911391d9e3b18a7f0ecd19be5c787630cdd1516277895512bd14fe4c082f50a8a12f42728b0b0a7d1d1e0b683a489e72c446c2887115f611ec27946c7974e0b3a332c5b10a5510b6423842c8c4f2e9c4368a048bbf17e458040a181422812279cd85131a363442b8a471086121445e845489371fdc67b8459112e33fc4e58bab0032281222ccd0b0fee344c41488968887133439f43e78f0e0f9a212c55d14550cf619e8424886712bc4d0442f85861b1a204c48508a9101e2ca8b5c850712fc14143d78cae1e8a1b9cb1113960aee68f8d2106161f343b182ba86132c0c67f889517561c7400c84bb0896281445942ef9a26186c5f8847b10e90aee32b8800854f101c219428389ee10ba0cdc19b088d08ee11d868a834f21f44fb419f969216fa0cec25f04b106664398383155d06562308b34830b0cdc190415b823628120a0ca1708b104ee307821682470c0c184899a8137262c12a832f0135040e68f8d21060e0c3c4f640a1850620e2017c02f00122622044c2b71196110a02dc937185900fe4c080a7014100c600e849a805f2b0c34c898b02b626344c4802f130a00c401f805b13021df44aa83150b7a0aec23f850515b1016e0b383dd130216cc4be805b12d900c63168955143a00c4559405b925a04ec2ca8bb7032900c63be89550a06) (ReplayFast.packedGroup 6 0x25fc00784ef007a255405b89830c5a27c434d898d0efa26242d986930d72022c144897f0d3613bc410805f07aa11a443f8c290b5a07dc29d80868117263c4be80f10aea21fc56d80fd011502de4bf800f007a02dc4c1891d0c5a2554410877d02221a1431d89090f5a0dba05bc0b7001e260c4c4828901e61e9c4c740f387aa275205ec86f05dd02de4bf800f017a13bc410866908d21a7c2ba88d107ea16cc05b857b151e087c37085110a3a1d1431b81b50ea6151435c861f126e1ec2078c62d12fe1a6c23485b30cda1af42d5885109a6303c27384a31232244c1e4851b104e1c22077c7f701e6225c3a089ca81d328144e540bd922a233435140bb963a2fcc582872317ba1d644c2897f03960fca007c00f130502de46886db0df50176520890880270b44597400f9312261401e877d12fe20840098c1b130e328c58284cd01de043c5c786750c821aac234897315b630dc29685ad0a36262c67b852300fa2d9c6e080f9127e19b4043808b129e003c4bf86ab104230dc23485ad0a3619b404386750efa0f5405e820d101e26041a18227016e16d41ac8a4f08b6017417a8823075e0eb4143816d151a02ec5ce40b78cda24fc3be84d305e21b2c59b8257149203a448386430b0a174446985b70759003e6cc81a1163a003c69a8cb9016e16d422d8a4f0f222d1c17a886b104614bc2b7816717421c8c24685a517622404504858f1a16159205bc77d12fe208435584690b5a19b4043867512e6262c28d807d127e261c56d8c370116003c40783431302134c17886cb00022cdc12b8a4901ee02dc5468b2501d203c207bc9871302089c4bf86ab186e156c2db8a8d149e020c17a886901ed03e6077810f12fe1aac6e08c1b19462c1426686410a5a148c5b3897319ee208423485ad0cea361461b8763007a2e3c4c2877d0026263c6cd88590bf20f5468580f9041a260458e80bd1a6a203c65c8343027a2e84391848d0b4a2ec42dd89010a5e03cc4888af50c4e2e9c43682f310de0c6c2b2400f9302261c14487f3017e1b8c19f81ff001e12643a18a8d0002093c178825f06b21ebc02e8085126506864bf88210d5611a42d68351146a134c0d040e9882a193c31585850b6e1a3a045c66d010e24fc1a884690d561df4410847f04e61cc4409829503ee03a42da8359068620d43218981149e116c02e85850b3e114c05f82f5011612dc2658536817b11a405e87b8841b25fc355882108d216b461b8957146a1b7c2ce88d30f7107de1ea846910421cc440483af017b02f44118a48834324fc4bf8adb04722cdc37783390fb1043e009897d130d03be4c2803d0efa25fc410898709ca138c27684e91302089c12286ab08d203bc3ff87f10ab616dc527810f127e1e54336878905e229943c186ef010a076c57e8a4905ea28042b68b4f0c9e03c2087cc1b19462c1426682450c8214b42918b6712fe138c58e8b8f1302139401e80ef138e2e84391848d0b4a2ec42dd88051a6a370433a8d850ec6004c4c78d9b0bf2342c5f9802d195617043d98cb91982159c22c40f18c86241a077c03d12fe13b427482451b82306c6518b05099a1904296852316ce19d46c287630d562e3c4c2898709c6260411384e50efa004c23f898f1b3621642fc83d51a1603e4553868b176216ec07789c7130103be5d08723005a32ac2e087b3034234d465c81f7095e083407788d3021e0ebc1c983810ede1a7404182a901e106861ea897f08d21aac4c38981044e208414481ff017a30a40d0860b13161674142851904860a7207cc28f0e16021c1d789ab01f109164c2824512fd0a563be890908fe204c489864f0b6a0fb209ec987138e0a941cb813d0b0909ce088847e84d72c744c087630d8d08e64bf88210d5611a42d68996817b0a2434183d50b6e02f20fbccf71956108c660858f061221720c7cca319ee108c6558d85198203cc6d78db10736239c13f89cb175613ca079c90119ee32ac21180f2830f2df43e9401392fe263433a818f108e263c4c2877d1312261c0af868307aa0e9414782870dbe26044e286510026061a0c7c98912fe263433a8987007a057c4c2891d048a063c4bf898d0cea2614122803d123a08e44c08957106e07dc4bf898d0cea261c0af868283ef263c13182b3127e13540398b4908e614fa0c7c26b1302089c2a380b7138a1abc0c3898f056624fc0c784d500e618c40fb8a28830f0f541d68187171109ae3be897f1042263448e895709ba203436f879b1292253c147870b0b52021c5a4815f0b1613543f1893f126e263c1ea86d512c6250438d82f50a9a0d7a122c98709ca138c4d6418f92fe2084254818f08be2d22120cafb12361f4a11cca370dc616dc1d840f39982091201ec03d01e625520fbc97f1042119414a83b6832309cc135418f92fe047c0a584c481e700f44c1897f11d223f447c80f3031e25fc4c3815f032225ec4c44191930e04844c685910fc609040af898916f610120c7c4690a1616344bf84690d5626242b788d304721bca079c989130625fc29a8821031e11a435585ad007a07dc4c288f111f223ec4c385e10b6e05b40b783b10bda102c24a8a53131e19b404386df1302175c61b819101760a1c127825f0c5603cc3ec88b9149106464bf882108d21aac28d807d02da06443a1876e8bc325fc41084690d5616b452c856f11a6))) (q (ReplayFast.packedGroup 6 0x26f42b783af02de05b41e78495083219b402a897f01de19d44c140558ee61a9c3cf812b025a051c1cf814500aa03144bf86ab021e003c2548821150a02dc22f878e818b09ac5dc88eb11fe0e7432980c51581058e2628983001e03bc37e897f0d56020c087893f077626044c4827906da29ec330839309c620dc1db82f50dda1bac12c89bd0fb221444cb40ef810625f44c440b985de0dc2041c98d130625fc33a800f169a2622039c00f00e609e44c4407392fe260c257881d0996043c03981630d56176407789851312020c00787490776247c49f876506da02e427487950fde11fc37787f10fb2088c26040b992e6260a041c227001e25fc090811f026a02e40bd83a70a021fbc57e800101062bc20b1c98300e6247c3b2897f103a12bc087898d1642211c4a789490d5603bc4ae86dd05ae1ffc0b14073801e133c03989b7134d01ce4c2897f0992057c2db84c51306003c37e86ab0cc203bc0b7816d092a133c087840b127e12bc48f8b0916ba176439784d30bf60bc40398b630dde0bd40e786968993133c00784c904f22622267c98300ee043a265c983141a2602264cb13001d09f613e8a8c898b262c4bf881d153512de5a6800e8957238459486c084a309440ab44a188f610264568849081112360b3864c888f20b422340ef92fe207407744798e22102617783090811111e22c84471b3217e4275445388a6112a07bcb1d17ba260c58280f712fd10ee5dd889904de10ec22544659622344c57d848f08b1117649d8576888f1c4422344599776226413784550877121417783190876287a229c3330909111e13782ef11850cce45682ee815302a419984791a2636d43c582a48877177c6c2400b87ea002a216c3590015103e21f800a880b157400543f5833615721acc3590ab90ce619c833287db115c2b44339867236d2122c9cb0f0e1d0412243e9836a1e1c68988da83b31d8c4984063906a1d5202ac05500c6076205cc121017205fa13dc1db162d09b613d8495161d03be27680ee833f0acc0cf410b85c6042c3e0870315f909ae3ea826d05e903de167826b01ed0b2e10f8239144a0b2c5768ae513850f9e5be81b487c3090c211876300590ede4c0854908c50ec638b87bc875b021427843a792fe138c4fe439b99722e5a106c74104190e5e33188b50b5d0e4e3398a0308750dc61348a1f08aa36d415c436f863236d41b7401f803e127c5eb436f84d20ae422a43678e2e1ef4689424599ee2e4a100cd0b0489032e26680cb0a5a148c1008867176216ec121865508450d7e1f982cf195a103a19ec3e104520cf20cdc4cd0336110a1acc64b04ca1b0a19cc3e91b1e1c1a01ccdbb00710c666dd84aa861336e42f942ef9b7212aa152cd8d10b50a5665685c084df370438e42699b822112123cc010fed09162f587f6848714bc3fb4239980221ba10fc5eb10dd08362f58870840314842d241f7973616920e5cb6d0c5d07265b68d00836b2eac6804191903626220c7c97d13110546547862a80630f543bf4017802e00c209ec31913022c745388520822718cc1b741118226091a087c00f131e25fc4c4827907aa136c6158c25131a0ec44c1410d81d22c42077c0ef12fd0206355881d021901ae4c0898501022bf403584a0821b262c2578439152e1322084cb490b0503f65ee84ce81f3072454a815081e72d2407940f790ee1542079c6ab164e128c38040f1849a004a077c45d12e1032e1b38442817b09e416040b792fe1aac23488210b59003e0078988811725541f3405d923a237c26a4041885a263a007c041130630bc4bf800f130601044c286ab12e6261c2ec80cb0fde021c36c80bd06e2263a007c0411306003c4bf84af0ae9003e0458041001e261c4c281af035a06ac0d48a5500ba263a045c98d12fa261a020c04112fe260c54c40418082003c0d789848083260c4bf8a9919462c142668985001e2f743e68353016e2e3c2238a2b10ce2f9c4bf8469008220844c186ab0b5a06b40d5877d011634d467b80bd131e36641398dc1021a25545d08c1b0cea1d8c3918bb104d216ec2978d0b1972328c67b84231b0a03bc5ff818e817b25fc234882113061aac2d6800f035606b43b783d5185216142c68587010e06443f78001053902de0af897b011725fc4c1800f0352263448e8a990cea26140d581ad00be01744c7405f908e2c5202ec15f07aa2e22020c041131a260c4bf805d1532260c00781a912aa1df4144897f03f216cc59d83a7114e193c2ba405d92fe2084020898d19ee262c4c1800f19462c142668987183626144ee81ab035a2f741a987cd16ce30545d0844314562f9c5d885bb0a5e01744c7805f008226344be898680bf2e3c23486ab0ec61c8c2d682691956108c02f8981067e02fc685808b1b8232e4660805f163a26044c1897f0d5620844c787631b3236144c68cf7160a2a9461b810917e60b8c2b38cff0f0e02f4689862704de2312045c77d09da201423f405f930625fc355882108d216b44c7866d010e138c51a8201129e068202ec3d5050a0a72020c983123a003c0d48041131e211c49f84d480830f544bf89830512275433a403d80ba240a007c989016e260c007895512fe13bc31689f1131a25f44bf805f001e00f4410877d0c7620d427789550e6204444c1862d13e2010407888d3131e0f541d7405f930a) (q (ReplayFast.packedGroup 6 0x1254098831501560ff404989968267328c67b8423131a25f45c7812d17421c8c60d87631b0a2f741b640399a16328c67b8423160e263c49f8d99131a25f460d898b082604cc47c81af141e15bc56f83b3044e08a410e810d17ba2c6c6518a25171e04b45d08b070e461d8c4c5898d082633dc6c28759064a1e1c6898b11115a226457d8a1f063200e422a82b91b6a20fc6d78db1059220f41cc855f1072195c3b34133994633dc211898d12fa2e3c0968ba10e46306c3b18d8517ba0db2064c981163a02941138bc717ba04cc0b7816d02ce102c0d784950b7a21ec4b5840108322a343b7841f049e238c12f830101922bf44258085055a1ec41d783071495059e6858d851a6a32e41b84133931a342c4c08bdd025a2e844be8b8f163a2f1c0528ca318360f6439f823316ce14b45158bb10b761d8c6c28d350b4632e41b840378e462f1c5838b1b014a10a42b0828d00ae035401b413182da2a343b78001049e06744cb410d8c4215644a540079946255460d898d130a25f45c783d9025a1cfc1198b670a5a28ac5d885bb17e61d8c51e8cf71316361469a8ba10bf2342c086898d131626146858ca312aa306c4be8b8f07b204b439f823316ce14b45158bb10b762fcc3b18cf71b0a34d45d08133025a26344c2895512fa19b44c58d0b1946306c5c783d90e7e08cc5b3852d14562ec42dd8763147a361469a8ba1000e05bc0b682f719720e4c583872317ba0dc2003c98d130a25544be812d146a20dc336893f1316342c2fc8ca318362e3c1ec873f04662d9c2968a2b176216ec5f98763129e252451e841319ee361469a8ba10ce2043c2b7828f051a089c11489dd0eae2c6c5838bc7005a0f842118b0319722f740b383b1000e1e1c47c842105ee2c44485813f026221241a58b5504c2096c14d8259089e0464666823716fa195c3e981d9105a0a941b7413393022c741138bc717ba043c01683e102de05b42118b0305ee32e41b6410d9b360aec4c68d9b1316342c1ea85f91946306c4be8b8f07b204b439f823316ce14b45158bb10b761d8c67b8d851a6a2e8441b810d0b6e05bc0b682f7197202dc0168723160e1b7c1c9828f18522b3a086cd9b131a262c68585f91946306c4be8b8f07b208cc5b3852d14562ec42dd8bf319ee361469a8671021e15bc147828d044e1d5c58d8b0717ba2f1c0868133005a0f841d884230f0e2c4411282f70eea270215dc981163a089c5e38bdd021e00b41f0816f02da108c58182f708122c444e5878705760ec21c9c6df09ba021a1b8cbf319ee328c01683e108462c0c1b6cca3144a33dc4c58759064a1e1c6898b11088e2bec1208d1f1a420c4415d87dc864b2e4c00f83b085930b24192867885ef102c24a8b08800f33dc4c58ca307621e1c6898b11088e2bec1208d1f1a4215645be87d1000d043e338810f15bd02e645680b885af192c5d08b8f0ec62f1c5c642c18472272c135cb11044b2c0c204412d930a00bc096898882f71c7c0bd422393161dc402c80870ae5073e0528501090626020d0cd13048210ea0cac91d15ba13ec27b817f964e18c4534410d96362e3c5e3810c82cf2c6c4c0876310a9058e3b88b9e828f2b7427d877d15ba13dc23f412d87ba059c096414595f603da096c225074a043e0d581ad0edd04363b1875881ef10ec4168d990bf211e204fc771013d03be6d78db1073222e41eb403b8fde00ec39a40bf923a017a05dc9ab032902de4808563144a090c0628b03003212ec086840880e726342c98a6111a2119c036405584ba1aea026c7170189003e4c4800f091a262400780ef00aa043c4c187491b321df45f9898504f20b140398cf7098a2c142668bdd0f9a0d4c4bf8ba1088628ac4d48163171e19bc3b18451090206844c080bb0ba602fc423879511c236140b7816d018234d405b835104e62b6c4aa894f009a32e460d856317ca03dc09640bf9306043c02a81630cda25fc3558989001e03bc3a4877d127e2e1405b8469010e05144c18163016e043c02a866d010e25fc2348821170a25544c281a11302089c3558989001e03bc3a4877d077609e449f8121023e04d40a3897f104225544c28981044e003c4c48279098a260c05f833f100a07fc1918869039d051e0a384ed0a021fbc3c480010dde1cec2c28a970b6e1b4c33e84290fae241c02b865f0c9e05fc42541458446260c0b180b7021e0154336808712fe11a44108b8512aa06844c086ab130a003c4c48279127e131405f833f100a05140ff83230a36250c182864f0f121cec2c24223828e13b43f787f10f121bbc39d87d90c7e13020a3cd3502c6260c4bf86751b0a01cc67b800f13120b145ee8bf3160a110c4d484cd06a628ac3378451171e2e843b181a10176261402a810f170a255460d80f7052a28244a4894f0f9a12042e980ef0e92366456d804d028d073e02b841c8343260c4bf84dd021e068442889968343003c4c48055130625fc271810f01de1d245c2894f034105ee5f884a082c712dc4c44147873603120a2c00f04f202fc19f86e303fe05bc191412d972e031610080c481df25fc4c68983001e262413c82c10ce903165818b93063e1022041c6330f0a241a02ac083001e01540b382f7131101562628983001e261407786fd12fe1aac0d78083021e102c49f8255077601cc0b18227131209e41b68a7b0cc2) (ReplayFast.packedGroup 6 0x2e3c20183d918361cfc2ae840516ce06d4119898d1b0a001c4c2804f019203fc41b898d1b0a001c4c2804f019225244a781b5131e366c096840318362e3c2c686070e821d94090814915e61854010814d1032328c69a8ba111f223f40ce842114ba160c58d898919722cf41c981d910b20f5436c80e7160e342c67a875f038e2abc37889110f7e0e0c0a18a250b5e2fcc32e87f90a7a2f7419280a881ff06d44c78d9b194604b42018c1b17422e3c1ec873f080a2d9c2ae858d0e821d94090814915e618540a68819131232e442c83d50ebe03fc05281cf16360a3c5e38c29184a07dc5428bb1160e16ec48081ea81ff05340da898910b21d7c4c783d519721d9440c879b1b36247c651812d0806306c5d08b8f07b21cfc2028b670aba16343038741024205245798615063607b4147870b185230945a485cd13be2a1407f846b0e261c6c58381f710d62ec448081eb163612c425a88a10d7d07b66858837194604b42018c1b17422e3c1ec873f080a2d9c2ae87410eca04840a48af30c2a206469a86df101e2c1c39181f7176216ec48082370b6e15bc08783b9044e08a45ee8b1b08ae0fb433b82cb03d908de651812d0806306c30a8b8f07b21cfc5d0855d0e4607dc5d88901080a2d9c2dd8607149e1abc2b0816f03d62c6c29885331502181450585970002285a119c981163a06745e38bdd03ee0fb45d885890b7608766cd8989197230ec51280e51a161dec16041eb9a16328c69a8911144a087c1128b111396072c5f9870e836b1d040b38ca3025a100c60d8ba1171e0f6439f840516ce18542ae8b1d178e07dc5d885bb13022f741f68589033a089c538812102922bcc18d8d35131232e461d8a2501ca1dec1068b031a16272c5888409088e366457d810f1a2616dc0da8a4f16fa1aac455419d88060294082c227035e168c61a85b7149d03fe3918433160d03264be8988809f013c4aa4071863e0892027c007130a247c60d812d0ec61d043b288191b0a26346518d351742262465c897d171e0f6439f82330aba2d9c0648ca3183604b44c68985131225f45c783d90e7e08cc5b38ba11972001c3b187411b0a34d42098bf304762ec42dd89011a1608744c68007130a26246858cb91946306c0968ba112fa2e3c1ec873f04762ec4480823316ce16ec5f987630e82361469a804f127e26343b288f911fa06bc20580ff130230ec05282270b7a168c4b584d1186a16dc0b78a8d0ede0bdc24a824f0aaa18f412f8249083e1f64038811f08ce2af41df40719302029461d898d09821a5c1a1808518722b9c1798105187d013e0b38b1d18762f1c5ee802d0eb2289410f8b03003e272c588844715f6344c02781d701de00641f3404f844a36644c689891302089c08785b7014a30ec4be8b8f123e306c027816d02de16dc4c489810ec20f5411380a5187624fc4c68413035a250c0f58a0b0ede222c1278a5b04ba0ebc27a82eb05ca0b8417482b50766291403880030c162c34364404f950225ac61a804f0006119c305851f0d8a172c2ca857c809f26040528227186a04b45d08b1d178e1d8c5ee875914e232e44c48ca3046e29340278afd0202034c0f38b070aa2067211bc16d0b6e26244c0876107aa24fc336898d0826247c546876f0002093c52d825d075e13d417082e9056a0ecc11b898d049e131c4c08227014a30ec3b2888b06ee01c41a184611872134c20386c8846f020c5e2808708c21d2c1df837d059908764c78d9b0bf207640f08981163a1d845e382d717ba0b2c016875903d9032667a86ff0d62000c25d886b03aa263c6cd88590bf2342c5918093163a30ec5e382f317ba07dc54883ed17620c4c11240939a6a328c60d812d07b21cfc1198b6710d633d45918b03112a2e842ae876301922c1c39181f71762240450489cb162222b4177826908aa0ae46da8a1f15f6344c0498b9283ab328c60d812d131a26244be8b8f07b21cfc1198b67197212ec435860b08ce000c5d0855d0ec61d043b288191b0a34d40b38981163a30ec0528227178e2d045ee81f707da2ec42c48a2508462e4c106861b16062c444248d0b1a262bec223882d035e168c26882ef186a16dc134851f0b9611542ca88d3057236d450f8d990d8a26f41b183610ede0fbc12b81d50c4507b61128a25003e27220f0c98f0bf2366c6858ca3183604b45d083d90e7e08ec5d8890104662d9c2dd87630e821d9469a883703c22d1c13f88630f69078611c82251622272c3bd8a25005a1c8c58385d9072507664c783d5035e102c2108401012e0b64546829d121615bc1a589c0833b06440e44071930224fc3b284c70d2e0ddc04287eb15fa1d2c55081e100e1007e3bd801f0395059e336876510321e6c0b380ff8cda1d9440c879b14ba03fc4cb41678c661772064c819095e138c23486ab093a0322099c8190e161b640f640c98da21b9a003c0071311024e5128bdd07d900e64c08837044212f407a84f10f8e07c43e7861f0c92180c2cd8a16800f26144c5898d194604b45d08955147a306c4be8b8f0ec60f6439f852d04662d9c5158bb10b76001c4c7893f019204b44c6898512aa25f4003898f0cda24fc6518c1b171e0f6439f823316ce14b45158bb10b762fcc3b1894f129228f467b898b1b0a34d45d0883707262c1c391802d1a160f845818cb9007205bc0b68133035e)))) (q (q (ReplayFast.packedGroup 6 0x11845c340e1800e01244c280c5131e28f44aa8607063623444be88590cea03840968955130a25f45c783d90e7e001c33a8b070092031407f8c1b123a00843b18ba1146a043c4c783d511de237c18a825904c21a741a6856f075e0a1c546410f97e6047c5a4810914ba33dc5ee866f0aa2342c4be8b8f160e1c8c60d802d19460ec468983f503ee2ec4211800b16ce16ec18d8d9b1a6a0f84099878706222c44072848f08b2090465c8b7c81c3260405282270962043c2db8b87042e11ac070411f91a226ec36d8261118e1a72084c10905e103fe47c88fd013a160c4c08a351312263c210891d11a20764018898b03821b941788087118e2abc22740c5923a28f43038149024223442c988470b3224fc15989290b5e03fc30385930292048449485990b5e197448e88d1108e21cc1cb82b30cda253c4a48a3d11fa02744c088371312265c50b897d097e2cb42fe80f50c8e0b7c53080c5133903fe4838083169218e44d58461045d031639587e4813b0b1c0ce4049825a1d8c0038ca31a6a2e844c289551836012408f804f0f2233dc0658d9b01fe02740528227047e03145ee8b8f0cea10fc1ec8b070e7e28ac5d8813d123a23442c98a35036e29a446f86310b62143c44284d502861abc61a84270ac206b454686a9131104f6685813c813b03fc0038985009224744aa88d10b26260441b8a35097a06dc5348631029608fc28081ef0c92077404e414b9946255460d812d1636192c132800701fe01241578ba106b228ac5d885bb17e6360c4c280cb1b36013c67b811f0f22052c2d089af0ec634d45c7867505ae2c1c4e1870f08460ec41e5878716062c440ba800701fe01242c9891d130228f44c280cb11a228d40db8a690b62237c31884bd106e263c47884211312304c2c0417588b22bec6858d1281ff001c4c280490196013c67b811f0f22052c2d08955183604b43b18ca31a6a2e8407f80a5044e08fc0628bdd171e19d421f840f07b22c1c5b3873f0e4628ac1f68bb10ba6108c1e581330aa22fcc3ac40ff800e261402480cb009e33dc08f8791147a24744a989af12aa306c09687631a6a2c6c07f81d9131103fe5f980ff12fa262207fcca3174210b45b383590c96366c5c78675178e2c1c0fb89111762174c21183cb0e1e03fa099cd9b194603fe1d887871622123c22c8afb1a16344a065c91d12aa211c49f82b3128602644c080a5044e08fc0628c35017e29842308b48818b164c47e81af186a221204cc1b7132d01264aa8c1b129e25244c2812d0ec6001c6518d3517422d1c0658d830266263c6cd8049026a1f2c5b381750422057c11f80a5015614044c08b1b106e28d4309864b06b228ac5d885bb018a04b411f80a5130211c44c7815f123a23442c988f9035e10840338adf0db608ac2a08543097e29a44d583170a1e05dc057814307be02644ea40c5809a33dc0c784dd097e17f458385430aa62a54115802d040e162421181ab018a289407f8cb6831f02944c08a35123a23442c98a6911be0c5c31885b10a1e02bc26a8143084e1aa44c441759946255460d812d1742001c4c280cb1292253c09980490f962d9c5f9860b08ce04d46cd8d83168e247446885930ec634d45c7867514c217341ec8b070d5e16dc2da85b10e7e0fd4391856114d228ac1fc802d014a140431985bb0b12260458d88370c2612fc52e86490a861c3c67b855304561c5c0e58207035e031207fc3d51711013646885930522016424884a711ee0c32024c007130a25544a4894f019604cc6cd8d83168e306c48e8a3d11a2164c0968763194634d45d082f515061b8455d86f50d2223e4477884d109e012407f846908c233dc5838a6908860fd40058b67036a12fc5158981163a0ac45d88a71014a00b42dd823f17ba16242118b8f059e0132099c91d11a2164c423893f05662a243cb894308ce182c06480a50a02260441b8997174a2f02086c1c10445032e003891d129e252451e88d1031e04cc4aa8c1b025a1d8c00389850376263c0c78b8f07b21cfc5d08675160e0fd439181f71762366c5a3894f129228f44688593194634d42098d0b039e33dc0f68175026a119c3058a610b9a1abc35285b70ac202944c08b1b0c2624440658bf308461c3c38b83b1048a344c588848f08b22bec0f18989068e04340874175825a001c4c281bb03da28f40e78cf71a16328c4aa8c1b1742063c33a8b0700162d9c3b18b8f07b21cfc1fa872303ee2ec42dd8d9b168e34d43c88b23005a108c4e58b11091e116457d8d13172632e4512413393160704492813313ae206437289ab0f76131c0ba83cd056e136430f84670eb6122a09ecc1b00162d9c2dd8b230e46260458e813d14e212945ee8423059e272c1d8846483db07644c441cf931e063c468859310321b941f5898903b20f5407384670c1626542e6828f1849039e372891d0b260bd426380e711be18641c1827113760bc45e289ab1122143a0ddc91d12aa23442c98847127e0acc1e8894308ce182c0648989014a14044be89810b9a20dc4cb85b7097e2b7c11585428373119c44f41b58a260a8c3d840279032009a07fc819098e25bc073c819094e1e82064c8d10b261bdc53085cd0b6e19ea054c1bb037207e45c4404f925e206437289a2800f001c3a0898d009e04840a48af3025a185418d89851b0a328c69a8ba10192) (q (ReplayFast.packedGroup 6 0x2c0c5f98759064a1e1c58880f70fa602dc58382cf032200445be403b994604b400c800700a2051c58e864b130226145ee8ba1171e2f1c60d876307da0d645158bb1013e33dc2118589080a2d9c2dd8a71170a211c6c2898d10a2214c3be8d3500762c1c1678717076208043c38b03162203dc3e98bf30882008455588e715f6342c68941078fa603da072c9811b62075c43c80530202212a069c2cf03222df424f85a0816f214c0438a3313021aac23487950226128c2928ad9010a041a028c007130a05ac4c48985035e001c00c814b131a36140968ba1171e0f643b18a570cda306c3be8ca301a618cc5f98087016e006433680d30c66021c00389850296263420581af0efa01445848981012e0b6456e8a350cb62a3428086cb0e6e1ce433d81590a9502de6cc80e513022c7405285bd0b462f1c1e98a8d016e000409e416b847e0b1c2808add130105662ca8584829704cc0cf40d3825a2e845c783d90ec6295c00c866d130a06bc60d877d000e328c2df898d1b0a2fcc0698019000e16fc4c6877d0d1a19b44c281af00a22c244c0809705b22b7441b8a3504062a342a5850109ee1b2c385856f0cf6165440888d30e721612069cd9901ca260458e80a5044e16f443d85a3178e0f4c54680b700022c1c01d80d3010e2bf4042811281cb19b449f877d000e2b7441b8a350406140427b87830d96000438588510dde1b5c04284bd0a4e14a432d87d914920ff439b87390e4e2a34245867b0c7e09ea05bcc1b07b2295c2ae872303ee2ec42c4840516ce16ec0d78d0b082634d44c08b1d187629c405282270e1e168c4b584d10e2e072c0b78201092a2c0c2aa863d083e2bfc1228b11115a22ec65c800b03ae19e419d8ac480532ba40b540198052001c00c898515ba140411f4029803226144c080a5047d00660968ca3000e306c4c28ba1171e0f643b18a570032203458387230aba07dc5d8840516ce16ec072898f146a052c4c685f91b0a2b7427b8d9b0efa34d465c8d0b016e18c4016802902e902de4c28007131e00640968a3501ca052c4c68d0b1972328c60d8ba1171e0f643b18a57101a2c1c391855d03ee2ec42028b670b7617e46c28d9b1a6a02dc0ac8b1b183604b43b18ba1171e0f6452b855d000e00644068b070e4607dc5d88ca3197224044c2898f146a03940a5898d131221642028b670b7617e46c28d9b123e1d040d88ae9023207aa05bccf7005a02da0baccf7016d05664c28007131e00640968a3501ca052c4c689891a1632e46518c1b17422e3c1ec876314ae203458387230aba07dc5d8840516ce16ec2fc8d8515ba13dc6cd877d1a6a14cc2988bdd07da02dc67b84f9005207840fd85b10c0e18120a5cadd09ee1df448e859311a2237c59381950bfe2d244dd86db0bde0662072c007003226144c7842101c207644c440e195ba13dc51a883706a21df44c6891d0b26234446f840d14d2250431885b10b06178c0dc82f5131202ee25e893d0c6216c42fb8593131e16044488261117e1edc23a86a50c121ad40fa40199946306c0968ba1171e0f643b18a57080a2d9c2ae89851b36263c69a8981163a2f1c5ee81f707da2ec42c485bb00a200642fc80e10032263c4c2898100a2328c60d812d17422e3c1ec876314ae10145b3855d163a2f1c0fb8bb10b762f741f68589044e0294538877d000e34d448e867511a22c1c16787170396080407289cf0bfe06a4319884d040a02ec46f40e59b36262465c8c3b15d2342c072824516fa2c440e4848f034103866c28cb9144a342c5f980b70eb233dc00f87410402272c07040cd931e17e465185891b36001c69a89891972342c05b8cf7123e1d040d88ae9043900664c78985130201446518c1b025a2e845c783d90ec6295c2028b670aba2c745e381f7176216ec5ee83ed0b1229c44c6867517e62c1c3ac82cf000e26346518717039608046c18d9b1a6a262465c8c3b003233dc0278a7f019a2df41128d0b07d1006638b81cb04022c0c19280710f0e2ebc5888019030e10ea028c227014a0d443be8007035e16f404e84d110f6168c61a85b702de2a3417b8001131a24742c988d10266085c59a81b916920144442807305ea213c37081bd0d221db44608b58801709145be8b11039222b468982ef0482002a0a4c3251a2504f601d8b068267234451a85b508c2260459a887a82432d2413340e1962201264c68d850bf20892005ca1f04d236d415c844a800f262402480e104c6366c0038d8312aa306c4c289eb063604b43b18ca31a6a2e840a5804901c2098c6cd898f000e360c48e8955130a27ac0108149024223440968763194634d45d08a35027a04b451a804901c2098c6cd898f000e360c4aa8c1b147a26144f58763194634d45d088f911ee213c46f8393062a29745838cf708860fd40058b671a1628ac5d885bb02662e3c391802d197202da09ec7db052229ac0848cf7062a13745838443027a098c478837504b104f609e8133171d052e4c08b1d187629c4052809d0c960d64072823f17ba05645c7867514562f1c5838bb107da19dc16785bb0b121c5c00f8201044a2c446858244827b306c0058b6707ea28ac5d885bb17e61c8c0168589084601c42a88bdd0eb101c638b83b1040201c2099c3d502be15bc5c4818d0eb90386070898881ff234407f8108821f234446f80ff9356) (ReplayFast.packedGroup 6 0x75c432810a815b12b43e0877881270bd452480ac81030cd41e382a680e32fcc5d08b8f05ae2f1c2524027804e262a024c101009101563f087288093011c161879c804b262c3b2808080232fcc5ee89a8800f004400c80250c5a00444c58771123e2064003898513121a844c08c3b00920a3c02880c70d9e263c21383d500520ebc00183bd08061bfa028c98b123e1dc43588819058e16cc20186990dfe124c28f86bf0b0e129c04340498d4230ec3b8881908da169c0518343131e30e41ea81b10051009660d801119ea262c0038ca31a6a04b45d087410eca262465c80250092051c04f80c3123e260458e81a90c6626145f987cb131a36143588a71014a099432582731876089c5b38a7f0d162c1c1048bdd10d62ec45c786350cde289421183250fda0f2c30d8b7d16062c4441d814480932614008898b0eca247c3588025000e206467a81670296260404e81d50dfd00960038011131626144c789890eca20641ea80250422057c02483bd11b2302c146828702c602d450580508093004400c40259946306c0968ba1000e00444c580250f962d9c6cd898f197226243a08cf51a6a2e3c1ec873f1a161a2c5d889010b762c8c02a80210092262c4c2891f1032070437288d107d62c9c46f811f169101260248b111396108c0b089c280ab262c3b2891f0d621d0440c8cf51a6a1bfc5a384671412272c5888049038223445fc80870b62006a028c981044e0812012c98f000e00444c5876510322614012823f0a022052012c985000e00444c58989131e0f546cd8cb90e82306c67a8ca31a6a04b45d08b8f0ec600642fc8a9110b204646858025004202744c08b1b15ba20340b18a3509ee2c1c147870b05e224446148109109e1a045128d850e262e4c6898afb17e62f7419c4025930a001c008898b13120064685898f0bf22e3c21081af07aa1d9448f86b11b3632e43a08819053e2d1c00184670c1600a461d8add012614040648d848037119c30589b903710066086898c802f2f1c1f640118022005c00c87a7131a25f44c44019802218b400c80070efa005c6078913123204b403180ed10a62144565876d1066185c65c8989068608b467b87a71b0a26345d08ae1163a192c2028265130229c46518d35171e100c2d9869907922f1c4c28bf30d160fe429e87091872219c2dd89011412119c23480251a161e445838bdd088a2c8c4e5870516062c445be83b1020d005e00d8211131e004457089810c5a07f43be800704a6057c4c483d500a20ef460580fb0656298c00b898510b200a4179823109710146003877d00360044129876d131208444c7801915c226040fe898d130a1d84316877d007a24dc4c2898f123a06c41c789890b661a64468874f16b20be42dc846b08c22aa4450868506620e1418a869d06d604fc02a401b9312001c008801900362634316898506a21a642d9898f15c226043be83d51876014441084ef0a8a11a43c9863b07921ae461c88330e1200a448981b080a32c1c651812d174200445708b1d0c9610145c78bc706b21d8c0fb8867130229c41fc85bb130a001c00c801b131a361431681d3019900ee4c685b30f22239c233860b0742172c1c0857c80370d4434c85b30c5a1df40458357007a164c427893714022b2c5ac876c8033004457089810c5a001c00c87a700c600544c6840b131216cc4c282c70b7a1a644b083c90036004431680070032005457089810efa1db44c485b3130a0b1c1e483510d32089c4198063157211a405b870905da179a00dcb07007600440968ae113020064003877d0f4e263400a876d131216cc4c282c7080605e45a3806310660d0c61c869906a218b41e48025081616f461d801b1b3232e4651876317422c745c78bc70c960d640fb83f91202101443385bb17e6075c6858d8514e234d40e98a250ef609141238b11160621240058bdd0e0900ee01d838908c217a42ed88d302a215bc1278a8c807719b41a8877d0eda20cc04387c30d96171448987390e11009633581e708ce1c2200dc1af07aa10845298097151a0a74092813f06f1006600c801115c226041638984803300445708981130a00644c784210b7a089c0d781fd0c7a025c546820b041e2624209898f13022a4461d876110b20bcc00d8ac505ee0cec1bd89c08033263c4c28421035e0d4400886990b6618b4570877d000e26342c988d102220e1c2e7801906a21df449b88f316b2009403340198bc6140c3b68b59131216cc34c85930a3e234448e8403131e260461d809115b230e4179800504b6171c34e8667071a0d3a008c01900a2001c0a38981014a261411f8989183604b45d08019000e01440a38b1d06b2192c4c0898517ba28ac5d88ca3171e2f1c3b183ed0b1210145b385bb044e02945388b85108e36144c68851127e1df469a8c3b002218cc5a48bf3135609cc3ac8cb9160e2894167801f040200ec0968ba106b2192c5158bb1171e2f1c3b183ed0b122fcc3ac8cb9144a007c2028b670b7608045818a71059e221c446846f01a607243c38b1101ee09046858d12807736640728071044a33dc58887410c3607245be84bb01a500464c28019000e01440a38c3b183604b45d08b1d06b2192c4c08bdd14562ec46518b8f178e1d8c1f68589080a2d9c2dd822714e22e144238d85131a34d404f8cf7084600ec65c8a250402))) (q (q (ReplayFast.packedGroup 6 0x12542aa8055009600c4003898904f22c4c0b7816d092a023c49f809902ce15aa04cc16f02da12540984055930202942de822700aa2a84136825f055a212a047c031000e012c4c4898f04ea09e40e68a8d00f20c541ea8747015e1d244c6891d0b6e26f446980b90dfa0cbc4c2842100aa2604071813301c20a5c0dc88df11fa0364357806c80bb263c1b5869d027208f2025c007131201744c687491b3200c413c83bb04aa10bc6c28c1b025a2e8405c8b8f07b21d8c52b84251762261416281271a6a023c58e8c3b00e2075c2e98099000e00c44c4898500ba263460d80b900963614065808f025a2e845c78763163a01c413c83bb04aa10bc5ee8bf3178e1d6420983af079e0f6c069855119722e5a04cc09919722f92069c32f03d2077c5de815715ca2a840918344819f2c745388c1b0aa21c3c6028bbd160e0a6406a80cf150206fc57e40c999722892047cc1b006202e44c4804b00ba26346c28bdd0efa001c3a48d9904f20eec12a842f025a2e845c783d90ec6295c2128bb117e619b416281271a6a0d440a3839302ce28d44a78b0719ee023c0648d0b0e4632e4613802d17ca00d404c8247172e0dcc11240cb8efa001c3a48d9904f20eec12a842f025a2e845c783d90ec6295c2128bb117e619b416281271a6a260458d80710ba60d440a3839302ce28d44a78b0719ee342c65c8be5006a091c04780c9044a032c588813501d1032e6858247044a02645888b9713961c3c68f8d2106161d7a064cdaf1b62074425988b7086a182c2338c1c811f20dc3be872d0e2a1ccc36584f7101d01764c2805d044e029402588470172164c48e80bf170a06a43198c350cfa234415980cb01fe147c1e8405d9302012c05f8633009b0acc4cb404b983604b45d080b9171e0f643b18a57084a2ec40038989131e1d244c685931b060f546cd8279058a00c419781271a6a10f44688449184a012c53880a517ba01345ee8985044e0294003898f02de1d244c68593123a0f5413c80e301a60a4c51a81b9056a098412e89bb151a282c5a48315186a0592026cb1d00e2174c33a81b901b604b40388ba1171e0f643b18a57084a2ec458382cf052a2fcc4c28593011e079c1af80988097001c018898f13120f542248d0b04f230943a4898d0172234421e8c1b025a2e845c783d90ec6295c2128bb117e6164c6c18d9b058a049c69a8981163620dc03885d319722f9433a8351146a065414b81b9160e253c0258501009a33dc01a8247019202641128b9716221c3c4e58b3302b62cc2025c007131e1d244c689810b2606544a7812d0cea2c1c0dc8a3506a22c6c0388ba1171e0f643b18a57084a2ec45f281270ba620dc6858bf31b06366c162832f1a6a012c4c6891d09ee030c02e404b809a012c67b8099006a2e5c123870f044a2ccc5988b11023603a2071c77d131a164c48e86ab09ba0fdc2c285150a2e121c543898d11be170c125895c81a704b45d08b8f07b21d8c52b84251762001c09385bb014a2fcc4c2898f0e9226341978b070e4619bc016858901a6036e024813b01b5034e4c78761014a001c1da83c10e9226342c98d831b360b141978d35011e026438b855103d2077c572815706060cb2064c9810aa6118c54140c3823a29a204dc1b714e501765a4898d000e13dc50b88df167e01744b18143084e1cf43548b35092e2a32025c9810aa6023c324800300950266685877b048a0804135408f975e2d2c03d860b0b9a085c554404b897a2a0a00ec04b065e263404783ab003a01ec04d811501c5023e4c6825507560af409481930346023c1ad82be80cf019c36d872d123a164c04c86e900ce0d443f18a2914921cf45d28c1c8173057c00383c50ade2622018c007131200c406180c9131e1d244c58a3500b202e2066c3d51849021e423866d0b26262c3b8891f038228d440c895306a2186417e88d10dca021c5f08a49114a228c23887510c3a153a064c0311316059a061c989131a262c0038749131e059c01840bd86ce05ea056cc3d05e100c60038989015a00c405e80b70b6a16c405cc5931316247c0e087e6816f262c3b881c100ae0a4402fc84d021d00c60188981130a089c056898b000e2624052891f0e9225f44c7805f0c6619f405ac84713161dc415980ff00ad00c64c08985044e262405685931316001c13c80a5123e2fd42d181af0b6e30d405a803100ee262a05ac98f137a234c0be8439004d00c60038981130a02945fa85a30b6e02b44c5898904f21dc43a48a31131e211c0188056815b04b43b1898b0e82001c4c48ba1163a0d643258771123e33d460d8127131a36143a4897d131e36645c78bc703ee2ec44c28c3b17ba0fb42e980b5015a342c5918d3517422f1c3b1864b07da0d640fb8bb113161d0467a82251622272c65c8562815b262c05682e2816b001c0938c1b025a1d8c58e864b17420d644c58981131226344be8b8f178e07dc5d8898517ba0fb42e9822718761d246cc898f077636143a08279058a02945388771123e33d469a8081146229ec1ed8d0b16462c0c05b80b5130102de44a80b7160e196439d8024816f2e845e387630c960fb41ac81f71762262c3a08cf51a6a0b3c05b82951a2628244148afb162202e205bcba10ec60b3c5e3864b07da33d45c98cb9172d015e2c9898b11a2206437281b90349010e02b8042816b) (ReplayFast.packedGroup 6 0xa240e64031816605bc2db828907aa1d1c49f88471286260441b877d009612640788b21151a20144a487ab010a137c3d78649111e224c16f81f10bca00ca010c263018a067a009c00713120a244c783d50e8e004c48f8d9b183604b45d08985016608fc5c783d90ec6295c2128bb100220abc5f9874100622f7440c8049194616ec010898f00922064003828907aa1d1c3b8891f016608fc46886e507d60e9400382890b6e05bc02781c100ae017c08f8108804326346c285f90ce2342c6128c2902de006c0278cf50dfe00945918021020a2c1c4e1866f08460102027c49907e10126003833f05120f543a380b3047e136c0218323131a033405b40418aa202f2018c98f13120f540038289074a004c01888191946306c4c28007016608fc5c783d9025a2e843b18a57055e10945d88b1b00e2174c4c088370e822624144898f07aa1d1c19e87711b362fcc2db816f008226346c288590bf2342c1d78c290766006c024898f07aa0a241d783b902de1d1c19e80b309320a145368a8d14160cdc3d5896b010a1c941bd81690822106c34e81c304c210ac2bc404999ea1bfc23e842307960534583875f0e1e0ec4689817b035e108416d896b0a1215540c28488808316dc51a898f07aa001c144877100820ebc1a68049131e16dc468801b009e001c14483d50e8e1dc419381d9050a039c5468a4f170e01e417d40498d3a070402b826100be26ec07f404191a2164c02c8040806326044c48013131e136c4c68593146a01644688040803b19fc13e4013931e2614003898b13120a241ea8013000e2624144898f07aa1d1c4c589850096007402180c0803b262c0038989130220dc4c2898f09b626342c9891d01e21df414483d50e8e28d44688031100a007408e811714d1007600380b3047e2634468867500921122009c0130cfe0fc41688a8d0749004e00380b3047e0d444c5877d0512263c1ea8747130220dc51a80130512263c1ea8747067a262c0598413050a0a741d782d5035a01e403a8a6d12d60bfc042833706f6292c18788410d39004e4c6891d0b2623441d285b700aa006c3f48805100613dc0098a6911be10843188583121e1f8c05d89928027001c144898f0ce2234451a80070512263c1ea874713160c9c2db816f003612640098285053a0ebc03c8354802723442c9891d0efa0a244c78031003a004c12e81b704ae014202ac98d11a219d44c08a35000e20dc2db801b00aa26342c9891d131e004c12e82570c4a1a741c5809b11bd01564c688d10b2624745468049062a030a028c69d14e60e2a025c33d051202cc0d782d3137a25ac1ff86cd14d901264c0898d000e0c9c05985b702de2a3424c831500f201d446f810901ba021455d85570c9100c64c6891d003a0c543198a8d167500764c6891d02fd001e02480310096001c4c4803115862604021862d003a01244aa8985013e06bc13c81fd07760204518856f02da01444c085bd04da12542aa80ae80a300c400e891f0092255431687710146027c4c2805108d9012e3d3898c803b261401880490096262c003898904f200c40fe80490c5a25541dd84130b7e0ebc1ed80550422057c00e4055800e0eec01889550c5a01244c485bf131609543be868d06ba165413c83af07b60f3c046879f00c610bc20981fd158616cc34c89811876089c50d82f315fa100c1a8851f1402001404282f50c1a18240f28475089a20cc26f404b8f4e2632024c049000e057c4c7898907aa09e45a24049806216cc4c78007009626243a4827907aa0734054898d17b607cc4f3800700622b0c4c0860f0092263c1ea8279014a261403584210122126a025c0311586260434c85b3131e18b44aa80070096247c3b886cf084e26243a4827907aa26341d7859311a6279c4c2860f1876012402e81970129012e0188ac31302029434c85b3131e18b44aa800713160cbc025828f13121d241ea898d0e9e022c4c28c3b0ec2273c1d788d307822a7c4f381530c1e03cc024803901b9012e003898b065e00c456189810d3216cc4c7862d12aa26243a4827907aa26343a7808b0b26261461d877d139e1d841ab83af109e234c1e08a9f1596279c2e485c50c1e145c02480d700730e1402e4031930a023c49f877d0172001c018804b0dfa262413c812d035e01544c6891d108e00e405280430b7a168c43d85b702da2a343578215092a093413a88f504be10643ec86eb1152019c41b87af03b614e40494067815e0ebc0b9873d153d00e602a898d123a012c047893f017219b43be800700621bf44c48279130220dc04c88d302e6222403380550172023c4c688470062262402589810132234c55d8007123a259441b81af127e04b4336877d0dfa0c5405583fd010a13c407a87af034e285c4d582f111062204324803908e618040f889b080cf025c0038989011e01544c08a8d04f22634423821308ba019a057c3cf07b60ab41558798812f095c000809704be096413d89ab05e2182c0aa814080830a0c24840399302117441b8847123a24fc336877d17a200e411080410d5a252425e86ef0b0a053c09040999302263449f800704f202644c68981062a013204cc099049a025c12f825900990266546898d108e001c13c83a907be11740334055809606bc047893f0efa001c4c48279006209542098a3116260f3c1ed816f02da)) (q (ReplayFast.packedGroup 6 0x263c2fc8a911b0a366c5f98b8f080601c441287630ff2239c13f85890e2e08e400f8b03112a32e40054041850e17c201ac001130e0e3c01b898f13121ae43598a23006a262c49281c110321d94372892f16c20b7430888c913ce1d941ea862d12aa275440a84e10a0a1e942f14039930e03ec517870d186500d62de8037131e26241ea8421000208ac01a80390786275414381b30ede17c404889c1027e152c2b7838514ea0184571818303160aa414d806880731df44c389550c5a0e3c3598a23022223442c98ab313ce140c2ea860d11be178c59f8ab70afe1c2c3d48816806f263c4c483d5084200044c386b90d66288c35b822b05120cfc053803f128a30344c580290eca26341c789250dca24bc5b082dd0c22232456489e6806b08d456b40278002233c48680268063261c3168955143a00c45af4033930e18b44aa8a1d0d0a00c62818ab2804f08ac4da4025825604bc0b840198002261c4aa862d131e28844c085b315320cbc26d843d131a234c1e089cf0b261a644678ab30e9e1a242e4822b0a0e037c4da8ad7007100564c385b3121a2acc685862d1532287428188250142123c44a8b2704de36142294013803627a2003c28116250006003898912fa0064000898d0f4d001e00085b30032004c003862d002a26241448403004a262c48f8349127e206437f801b1196255458f845b12c2134c261876a804b001c1938c3107290066003898f00322b244c44019931e000400385b30d3200644c5891f13120a244de88d30872006c01340219492280200cc0130002001c4c48289128a0e52009c0011312004c00c89590c5a03b200cc013000218b411689850032089c4c48007025a2e845c783d90ec6295c21280130cda00042d982890c5a1f2c5f980b3131633dc010895507e219fc6858d99170a018c3be87a715860b4449f8851181e26346c28b1d007e30ec5468acb1232244c16b8bc701ca238455683c90a7a100c1fc8ca300362f743c884810b7632e40f38759164624043fd8a09144a2e540bd401980022b0c4c04013800e004c4c48289004a1da4000815f123e18b44aa8b3a802700944c4898f07aa001c14480010b66006461484031032004a00cc021003100964c4898f0002262c00c8021800e0a241ea8747009e0034341401995862602009c01b0dfd00464e58417048900060098c1b025a2e844c28007016608fc5c783d90ec6295c2128bb1055e2fcc4c4800103fe2f740188ca30b7600642d18b290dc602fc0d6898d1b0a2bbc6cc80251312001c14480190026261400080b30b462ca405f898d074a0f6c1e781ff0dc606b45778d991b0a15841078215183604b45d0823f171e0f643b18a57084a2ec41578031194616ec5ee82270cda00445f983f1009e040c68582d1060a02c401b80410ad21d6467b8cb9084603245918020804b262c67a8741004a19b451a8040804b2c7401f8c3b178e01c40eb8cb90eb216242118a25041a0c9430d847b08122fc46858d128043052402840198062261400082271312001c19f80b303fe0a2411f85b702de013c4c58019123e00840d78a3f013a0b6c2aa896b186a009c1908bd5079e30a2010c12d0062004c4c28007016608fc2db8989051200040ff816f009e00846c2898b18362e845c783d90ec6295c2128bb1055e328c2dd804b163a01c42c4803f17ba032467a8423041a1d0461d877d123e1ac453f8b930c3611ec00c81d714e2009461483d51b3210245f88d0b1a2500964c5874119ea1d8c5c78bf3130a009400d8b0703ce110441d8bf1088e21841f240319312001c000833f130a02cc0ff8289002609dc021832305b6262c2558989000e000419f80b3130a07fc14480430646262c3a0891f04ee342c67a82db058a0ca45ee822700261df4096823f18362e845c783d90ec6295c2128bb1055e2fcc2db804b0d6201dc0248b1d007e30ec17183bb1b322f1c03887590ba62c8c0108d8519722f9401a817b1a262e4c5cb80cf04a21542010c1c1016900060038989051204b44c280b3047e004c3368c1b17422e3c1ec876314ae10945d882af17e6260458d8bc700e2174c010800713120a24018898d162600c44c689811312261400380130cda00cc51a804d146a001c194816d02de20dc49f849902620c5403c84d309ae05bc003816d093224fc3be80b309aa250c5a4800109e2207c546404d8082262a010cca3146a01044c58cf70846342c121804b0ac21abc10a820f17ba1d6402a867100ae28d4010804d033e06dc0dd4057874a36646c283cf07b632e40818a25064a344c02881af05a615543228a6c80ab263448e8847009a18cc039405193962fc423d817b088e19e4077889b07c9012e3368a350082262c41b893f0efa16dc025816d02de001c059849902620c540d687ab075a265a025c98d009a23440db801b12cd010609b80ac806705b40b78329051202cc0d78a3f010228c416d896b079e0c742aa86448063001c19489811312004c49f8985016608fc096891d108e164c4a18031006619ec02688d10862021c5308633165a020c5ae846700da01f4169828a8067261400989890062211c48e8007130224fc3be80b3047e04b42db816f02da283c02688d1010e0c543198b2d036e020c00d8499151a23b42058a288063247400380b3047e04b426d80330b6e00c405b4033800e) (ReplayFast.packedGroup 6 0xc00089828007261c00189550036260a001c003131a25543be85050a0601244c140039306000c3b88039174200044c480250c5a008c00780051832109c58389850f9600241fa8ae9002a28ac5d88011006a000c4c48025004626143a08001183200e45d0800f160e0fd40048a2b1762342c2138ae9131e0f545d981190f9600545f980050c5a25540208ae1184e32e458e802f17ca002c00984ff0a0a140c021800d006e007c00b8cf5000e055c07e85508027255400d40118806009c561802904fe174c0198295007a00b43bd803e800725544c180030035001e01a8981077a263c2b88859096201145318053158a086410d834106762b341bd818105421a72001c0351316260c3168cf717ba004c00a80011832004401c8ba1001e2c1c0cd8a2b1762342c00383bd0a0625542828003008e263c2b884ff00822b844c08989003a261411588590c520bcc5318ac50432062410d83410075001e3be8005007218b40008955171e16cc0188699000e00ac01480210032174c591801f13960032002c03512aa34d4002801a807f00fc00640398072260a001c003116101260018684808f000c5af4043800601fa01fcd0b007d00260048442807f09141c889ca807b32e45cb40038006260a01dc33b159900be5f9802e800f1d8c00340378e822f3a016cd0b005900ce5d08824802b000460c8b67002a328a018c001130e254435c801c805f000460c8039174203e2006cb11105e0032016c239048e1d043c6400d9b0a26344c78d9b0bf22254199800c8033293c00c402b8002000c0184029800600040194027800200e401440258c5a000c1164023800618b4601400f80022a62006c00f001a09ba005c00b131100860008694803b0004467401b80022aca00bc01b131100560168126801f003c22a4001800200b2009cbdd130600e45d0840e80232f744c18039174210fa007c485001b000c4c1400780462e8460c8987002e0fb458e86b7006d000e001802c800b001c002862d1305001e0078986800b001c00987fd130620140018041001e28744c385030d0a26342fc8bdd005e010c5c784ef09fa11dc1ec873f06a628ac3b183f91742209414a800519461c5c0e5852318322d9c2dd87e91006001c46782e7001a08045f989851b0a2c1c2018699006200ec6cd8011130229c458e802f1742328c4c48441007e21640ab40118392342c008847b112a344c5f888ad061211541778484802724fc4c7400d801e260c4c385b30d2a28741a884030d32262c48f89350026232c02d86ff0a560b72002c007000a24fc4c74005800e00344c287fd100a1fa40208983001e28744c384fd0a061a1434c85b3119e263434a82e707760054002801d00fa14341c0802100f60bcc01f89888043262c48f83a30eed00760128007084e00344c28983001e261c3fe8805143a140c342898d0b661a5446782e7002a0eec010808d0d1a0072010c00f130e00942838041001a260c3fe8805143a140c34280050b66261428082f3004e2622002c98d0776003c4c385b313061a6400283fb06fe16541b281e5004100963fe8983100a0034020800f143a261c2818685131a0eec2d9869909de13f40038985084e1fa44c5891f018e24d400e8025000a0fec524802a804b260419488050a0212c406f804705e6009c4c4401d95d2262200ac0410b661a641a887fd04ae09540e38089131500360018982800f261402580070006260a003c4fd1302141428180491316005414087fd100a01044848903007a134c20a898d131e0eec12a879f06ba023400383af001a0da4490801d0049012e00789868093201402489d3130501260018982802b005401c8982802b00544c440438ec62e845c78043183613f42778981163a2c1c53883f2802b003c00a40438ec62e3c1ec873f1742005c1f68b1d14721c8a00ac041171e0f6439f8ba1080a15743b188050ffa010c01e898d1206328c4c38c19145613f4281850509de2d9c5d88981163a134c58388250b7629c44c78d9b12220a5438b81cb0bf2260c5ee86cf0cee261467b8325007e08043c38d0b1a2632e400a40438006260a020c041001e261a020c0410c5a260a020c04113021adc27e8955001e10da020c043131e01044ea83d51311010e0218989009218b44c14049806a266449f877d12aa010448489fb131a057402788311315010e01a8003130501061448988801f260c000800e807300bc016401781d62e843b18016806f1c8c5e38b0701a22c7201ac02d130500be000802f130d00960378024805b003c54c897e80532e3c1ec873f130e16cc3b18ba1183201c40168b1d07c61c8a001c9850002261c3168001130e000c4c086b709fa0712001c001130e16cc00186990d0e18b200dcb970035007e65c856280371dec5bf81ca8007000c000898712aa00044c3869900c9006668f8d210f221f243e8801b08ce235c384400b847227d410f40038002261c4aa800b131200d44c68a9110b212c44c783d5084200044c38a230d6e08ac316800313aa0574143876f0e322dda001c98b103200044c3840315661bfc31480030051002e000898712aa16f44c48035006e34d40008987144629c401c898d131e0f54005897b00822752005c0011832261c0178ba10d6e2c743258425176209941578019194616ec583898d1a16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80400088060000040a0000000000004000804004000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80400088060000040a0000000000004000804004000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80400088060000040a0000000000004000804004000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 98, 107, 122, 173, 175, 182, 205, 206, 215, 219, 234, 243] 0x80400088060000040a0000000000004000804004000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
