import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e25c4781f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea35462895)) (.fork (leaf 0x19a2744688b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1d439855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1131a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a228448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43685d) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x108139) (leaf 0x1de39c71867)) (.fork (leaf 0x14227c4e821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x107151) (leaf 0x87)) (.fork (leaf 0x1722dc4b837) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1141dd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1722d44c839) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1aa34c62855)) (.fork (leaf 0x19224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ba354668c5)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10f1c5)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1722644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xda19426845)) (.fork (leaf 0x1f62ec5983b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1cc31833) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622b454831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce39471863)) (.fork (leaf 0x1ba2744d895) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c22844f821) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x6a054)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e234467851)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1762744d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x121892))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830))) (.fork (.fork (leaf 0x10915f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e62d459893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1ea3a472865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1b235c6a8d3)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d432855) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x114197) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec598ab) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b63346588b)) (.fork (leaf 0xee1d439863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1141a1) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14620c11803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043f841) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1da1b42682d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x11018f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c64851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x109147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b4558a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd219422825) (leaf 0x2023e440879)) (.fork (leaf 0x1822f45d89d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6589b)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x11e23445883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ee39c6b8c7)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c4e899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x11718d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10c177) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1aa2744a893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822e45a839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622b448831) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x118a2f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(conC h 11 (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10e1d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b62744d81b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45689d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778b1)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xda19416825)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba35462895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da39462865)) (.fork (leaf 0x14227c4781f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1f63cc6d8d3)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa3144a855)) (.fork (leaf 0x15a2744888d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c434831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b899)) (.fork (leaf 0x340580a012223846010) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844f899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc59897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e434839) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10f1ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf61cc35863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61ec39833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16a2744a815) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a2540e815)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1ea3946a8c5)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x10f18d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644a889) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61d439833) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c64869)) (.fork (leaf 0x1662ac51883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1101d9)) (.fork (leaf 0x1aa2644a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844e899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1422741081d)) (.fork (leaf 0x17e2ec598ab) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b23544a855)) (.fork (leaf 0x19623c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239462865)) (.fork (leaf 0x17e2844f897) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1be36c6b8d3)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43584d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15a2744680d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13225c4a889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619431843) (leaf 0x20230440841)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61d439833) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23a473869)) (.fork (leaf 0x15629451883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235464859)) (.fork (leaf 0x16625c49883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0x20220438841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c48821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11318f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5b036)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12589a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1762744d893) (leaf 0x133836))) (.fork (.fork (leaf 0xda19422825) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b452825) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13e2644b893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15623445883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a472865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0x1ba36c668cb)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1822844f89d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e2444788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x85)) (.fork (leaf 0x1722dc53897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43a869) (leaf 0x124818))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1762b45588b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x10f1dd)) (.fork (leaf 0x1b22844c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16a2744c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722d454839) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d236464889)) (.fork (leaf 0x1021c437869) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227448821) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4d893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2d45683d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d439855) (leaf 0x122814))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1101a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746a855)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17e27c4d88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44688b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1722d452895) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc32855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1161a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c436831) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c64859)) (.fork (leaf 0x1a22c448889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822e45b8b5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134838))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844f899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4e01c)) (.fork (leaf 0x17e2dc598a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e434859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1e634c59873)) (.fork (leaf 0x10d1ab) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1181dd)) (.fork (leaf 0x13e2744d893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea19431845) (leaf 0xde1ac33863)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61ec39853) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15226444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2744681d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1da394668c5)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1131c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644b889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1942a845)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61d439863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a473869)) (.fork (leaf 0x16629c51883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x10e1d9)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b635c69893)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c456891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ba2844e895) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x72064)) (.fork (leaf 0x16e29c4b837) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62744d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16e27c4c897) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3646a855)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4d897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x1ba36c6a8d3)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe21b435865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x115197) (leaf 0x105603262))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762cc5583b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1d439853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14e29451883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13625c49883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x1722dc5a839) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x2022043c841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3582f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1c22844f891) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x11218f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x103153) (leaf 0x5a034)) (.fork (leaf 0x17e2dc53837) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12581a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b45588d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1131ed)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6589b)) (.fork (leaf 0x111195) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x13623445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1a233c668cb)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4e891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x13e2444788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x17e2e45b837) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b869) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1722844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xee1cc31853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1341680d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x18628c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c456831) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1ea3cc5a8b3)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1101d1)) (.fork (leaf 0x102a03) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6785f)) (.fork (leaf 0x17627c4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d45689d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d439865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x10d1a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x15a29416825)) (.fork (leaf 0x17e2ec5983b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba35462855)) (.fork (leaf 0x13a2444688b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1d239c728e3)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17e27c4781f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10d197) (leaf 0x131832))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762cc5589b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61dc3a873) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1101a1) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0x12e25449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a899) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4c821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x10d18f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x5602c)) (.fork (leaf 0x17e2dc53897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e42c839) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x107147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1161ab) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d8b5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346288d)) (.fork (leaf 0xe618c29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1141b9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1922a444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1de39c678c7)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 27 1 3 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c69897)) (.fork (leaf 0x11318d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1722644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61dc39853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c54869)) (.fork (leaf 0x1c62ac51883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1141d9)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639471863)) (.fork (leaf 0x1422744681d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1161bf) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744c821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2c45682d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1762744d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822f45a89d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x15626c45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x17e2844f88f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x10e1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2744680d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f4768dd)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39837) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1422644b889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba15426845)) (.fork (leaf 0x1762cc4d83b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c629451883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b23544c859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1322240c809)) (.fork (leaf 0x1822e45b899) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x20220430841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422744d895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1822844f821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11518f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215429815) (leaf 0x5d03a)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62744d893) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10815f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235462855)) (.fork (leaf 0x19623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x104169) (leaf 0x1be36c678cb)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b43584d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844f89d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4888f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x104151) (leaf 0x7)) (.fork (leaf 0x1722dc53837) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43a859) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1121dd)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xda1ac32863)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61ec39863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x15224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13a2544681d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1f63cc5d8b3)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c437851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b859)) (.fork (leaf 0x16228448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43d875) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0x17627c4d88b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be35c4f897)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d439865) (leaf 0x122894))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748d1)) (.fork (leaf 0x1111a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xde19c17827)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba3544a855)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2e45a895) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1ee3cc738e3)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x389a1efc2fd1c490f7617e8e2287b70bf471043cd85fa387a155c2ab1a750f2e1558d3887930aac69b43a5855634d21d1c2ab1a650abe1578d2c87430abc695439f855e34a21c9c2af1a4d0dfe1578d2485670acc687437d856634321bdc2b31a150de61598d0886ef0acc6834375801633fa1b5c2df194d0da616f8ca486cf0b7c651434b85be328219cc2b519090b061608c74866f0b0463942d585aa319a179c2d518c90ac662b82f305623122198c2f318890cb658e880a86572c742b443299642149218bcb1d0a250a8e58f82a282ab2c6c0aa40a3963e028a04acb1b0129011e58d8046862725bc5f78972861b263c4d5897286172b6c4138a3286132344183c9ab12d90c16314862b16850c0613a855b1196153a17fc11516490bf670d80011c390bee688866d1a250bbe0dc8b2882e72c7c0b8817285b70234043404b85c6012c17542b998fa31fc15bc56516550ace68182771a090abe6908d2302e32ca40b8867716590ab66888b7b1a250aae697827b1a610a862db8b2e820b33bc6768cc116ea330a080ccd702023362005c00b19d2335c66c814d00160b7416f8ce9020a325c6538cb900160b7c15a8ce9020a33ac6678cd11982330c65a8ca505f632520a6ccab16e632b2082ccd919ae32345b48c8e80170bf408282df19520b7464d82db19160b0463d814d05560ab415782b30542002c7eb8fd51815002e0058c1885430a8461342b3856e30c2157c2b3187d0ab61578c4e85570aac62f414d857231b2082c2df05ba0ad416082d5197a32fc6558cad194e325c64c8c8d191e321c63a8c67020a0ac41568c471892310c61b814d1869041662b8c5118a6041417742fd85be0b7415a8cd319aa330466182f51972329c64c82fb990a31f45b28c7e85eb330c6608cab16de32b2179c2f3186609cc61a42f3855a30da177c5fb16490b7e64e8279193d0b7615a82db19110ad616e82df056a0ac41568c5918b6314c6238c49188630dc0a18c3485bf0b5463442dd858231da16dc2db05aa0ae463542db858231e216acc610006318a160cc6f04ea31c215cc2ab056a3172155c2af05563132157c2b3055e30f2159c2b7056630ba15bc2b705723f547e98c088573002c60b42b78542309215ac2ab0562312a155c2af055630ea157c2b3055e30b2159c2b3056a3f4c7e88c06856b002c60a42b38542308a158c2ab055a30e2155c2af055630aa157c2af05623f447e78c048563002c60942af85423082156c2ab18520ab41578fcd1f963002157c00b181d0ab61508c1c85570aac1568fcf1f9a300a156c00b18210aae60f82a1963e306a005cb1b181900260048bad00150a760048bab00150a5e0048ba900150a4e0048ba7001509f60048b9d0015001e0048b8d001500160028b53000d09ee0028b51000d09e60028b4f000d000e0028b4d000d00060008b4b000509de0008b49000509d60008b47000509ce0008b450005099e5908b1d167d099658f8b1b1679098e58e8b211675098658d8b1f1671097e589800a84b72c3400542599616002a12bcaf10015094653e800a849b29dc00542459392002a121c9c3001509064e0800a847f20ec003423d9072001a11dc835000d08e64178006846f20b400342359056001a119c7f1000508c63f78002845f1fb4001422d8fd2000a115c7e5001508a63f0800a844f1f7c00542258fba002a111c697000d088634a8006843f1a4c00341f58d22001a0f6c68f000d07ae346800683d31a2400341e38d0e001a0f0c685000d077e32b800283bb194400141d98c9e000a0ebc59f000d06ee2ce8006836f166400341b38b2e001a0d8c595000d06be2c980068347164400341938b1e001a0c7c54d0005062e2a580028313152400141878a8e000a0c2c541000d060e29e8006830314dc003417f8a6a001a0bec533000d05ee298800682f313d4001417589e6000a0abc4f1000505362758002828713a40014141800e139c002413f800e1394002413d800e138c002413b800e13840024139800e137c0024137800e137400241358006136c000412f80061364000412d8006135c000412780061354000410f8006134c00041098006134400041078012133c0054103898a002207fc4a7001103ee252800881db128c00440eb89420022074c49d0011039e24d800881c3111400440df8886002206bc43f0011035621e800881a70dec00440d186f20022067c3750011033615c800481970adc00240c9856a0012062c2b3000902f6158800481770abc00240b9855a001205bc2ab000902d613e8000816709ec00040b184ea0022057c273001102b60c580048157062400240a7830e0012052c185000902160c1800481070604002408182fe001203fc17b000901f60bc800480f7050c00040798276000203bc139000101d605e800480e302e4002406f816e0012036c0b5000901ae058800480d302bc0024067815a0012032c0ab0009018e03c800080c301dc000405b80ea0002028c0710009013e0378004809701b4002402d80d60012015c069000900a60338004804f01940024025805a0002011c02b000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1d1438881e10e7918a676e89391dbd189617180bd05c9188e00282648c3f38041378dfe8c3b37446e98dc31b8a36dc5c48dae8c373a2c4518e8c8c2b1cd459645fd964603c45b580ee8bf7213c4b645f985d62d5c17345f780ee0bba2fac2910679148e1488b3080bf017c2918b248be72cd41ca85cf885e0dd20e0c1c1165113e613787c916522c9421b805d05dd11260b58b2887fb2afc5618b3105220eda1bac405172a0ff21b4c44112e50ce649a893116850bd62248b3685bf2c8c07c8b5701e90b761488483076d09be59782dd04de2ca216ec7cf16490ad62bf860a85670d4449c8b30855f0e1420983b6855b09cc27c42ab96561c445e8870c8203198c38440fd9196231c13140d992e22fcc4b6400b855a17d415582af0582347c15983690672002c15a82dd05be33fc6768d0119560bd407e8cad195633bc6768c7d18fe03642e78b2281fb321464c8101195a32ac6778ced191a323c07e85f3164904066538c95194a32ec667810119c90ce619c8cb506ea0414665436986ea04141b48ccf19ce002c68045f59a7a351a156cd5b1ab217d46a482ad1a9517d61608d1b07420f2c1becd3d1a890b061be85f506ce339c160836919a117d667e836719c2335c66c8cfb19de2ddc67643678582333466582f505ab0ac465842c185620ce465b42b186ce17d42fb82c105aa17bc15845f78572320a2fac5c5192517be2f78b2518a2148c62945ef98a2017c62945ed9c1a001c70745eb9c8e001472445e59caa213c72b45df9e1a26c478544d99eda105c7b7448589b23e642428f9689b3136459b45db9f720a747dd436b9f8200247e14369867232ec1b585c505ba325a19cc3690bb60ae419c45db8b8a325215ccc7d165631fc15c84a31645176671c88291c7508161028b2c8baf12b4131884b12d917565958abd0ba719ac38445d19652072c02984688b8b32340508c8e8b7333b4677863d0c6e099a2dbce851d323a6c7458e8d1cfe2e6473b41bd89fe179a0dccb29037201fc0de45b384ce16ae13c82648b4b1d1c3a284508b4722bc5a145a1911a225c28f859b04ce229c5a1459b914a166a2cfc70f1655167652a8a3c87c33d441f08f528b3722ac133459982e2028439982048b2f16543ab84c08b2b1d6c3af84508b270c6c18882648b2300f418d82e48b1f370c6e287631655083e1078b2c88e711cc59b458d8d862c9a2c5cb250c1e064c2c4c61b04cd161e175804b077e0edc06580a504c916163d687ab0f622c8c593804101e5160e413892c80bf017c59443d7882a0e1c1db42bb87aa0f5c13240ff873a0e6c13040fb800a03fc07d82ba8b032cc44868be5121d064e592860f0326182a2b6c909166115a67a88a491ea5159e4ba8bcb12ed105e20b8b348acb2cd42028b9707fd15664d389b31685155658088dd0b9225b22a6cdc3043a37122a5ceb311d63ad22a4c6d50db62d0a256c8dd0959151e597869b0df21e6a26ccf971f3213645608b308a8b2cbc3e486f50f3d150e3d9879a8a8325244a182668a7f2df40df453d9aee363229ac6750a69046608c8b24831315ec0c4849a8a772cd41c8842f0a4d14e64968bc1125512ce2a884b289e3262c27845379652070c5bf84688a6b2b742298533946e2f9c51d45318cc21962295cb3507fa2e7c200452787fa2cd2292cf8105263e0a263c98b098d146e1c28476864f0c9c28cc84312e9144e7a88f5314aa295c13344e1904e2b6c2704511964a09a408d450f82362c92283c9af093504565928b67022902860508581164914067578ec484fb3c5c13e8f1889df3e8c27744fb973611d227bc73f165913d61c2846e854f10ec15344c78b52210c4ba8bf9098d13ce59785b516021e7a278c5b51602210c4b844d589aa3eb2277c4d51f55137626e8b3089db290c5208b4289d716a42f444e98e8a1cfa271c4e3164d139e51a8bff1471134e2698b2689cb168c2a744e3844207d435f44e18992248a26fc5b5160225ca26ec34117260d0a26dcb29086611a21eccf5107b23d4a26ccf97091a3e6226bc945168513567d382971f51134e0f081e30d7d134637d86f904c5132646c84c8899f1e745ef87a2899b210c25744cb935624aa264c8d704c5070e0e18b28898f16a4262c9b512e1130644e889f168512fe410888c89730eec5c983bc896f370c10a8dc4838b05bc21781c4896b223c5f5888c880f101c59844b391ba1bdc2d7854e895f23444d58976895b236c13144a9852e12a2050c0a10b062cb2238c471166d129e591898b0b6a179a051cb2d0b06028a252c26708a2206c44a44a38126159c59844a1876e0efc05283d504c9127e594816f085e0bba21cc2c50871023e046808f157e2cc211cc923047224a224ec8251245126e4958be91251121e0f38b2c88f329c4234c1bd1651119e3aa845088bb22445f3889488b72afc561833c88ab2cdc5568bf91551114e4ec89db04c51146450889b04cd112e2f58b228893124c2364447934a26b45a14445892a2bac596444395fe110221fc933087d11064c1897b1685101e203890d087f24dc133443d8bde2c8a21cc2c304c1023e0478708886b2cb42498429813e081220cc11d023e0992207c8bf1186098a206c09f15be2cb2203cb31121208ec48643f1890e1c221f7c32506460982183c8bd060d0fb645e897287cf3f247ec42fd85fa) (ReplayFast.packedGroup 6 0x29cc40944bd94e614b225dca7314d510ee576856a86e72c244aa4271961214a20aec27102b90dc61b9837085530dcc15440a986e602a2190c43b0641056621d8158863f12f418f4177897a05da04bc4bb012d0ac615886f685e70ac466e82f30bb633d21bfc2b106fe149466f448589b2121236bc4d90dad17be2f786d68eaf3d3c7af47559e9a3d7a3a9cf4f1eb91d467a68f5c8e9f3cb479f474d9e5a3cf239fcefb07bd1cf676d8eee8e773b6477747399db63bb239bced91dd91cd67578ec68e673ac476247239d0e3a7238fce891d391c467448e9e8e1f0f2473942fd9bd60bf2386cded05f91c2e6e08dd48e0f36fc6ea47059b82375a381cd951b51002e0058d848dfb002c6c146f799ba0dfa158c6f7056232ca37bccaf19910dae7d8836a87973ebc1b543a19f623ed21becfaf1f6905360a68d6c866305346b5400b829a002c6b742c18662354a0a6c6f706fa0f2c1d0814d0582347237bc3311aad1b961988d5486d73ecc1b544d59f4a1352242cf9509091b5e7c984848c733e4431c46d59f1e18e226ccf6b09b117be7b484d88bbf3d942f745c59ec617121efcf0907bd0f7678383dc84fb3c1413e85df1e2109f613e8f1c8da73b2c367ceb70d9b3a94365ce8f0c3f39e42f5c5d91cc90f2671b83c8874b38d41d2439f9c660e7a2f2ce2f072517661e685e50bd638b42ec8e3c8bd717ac72545e58bca396217ecdfd05f90de66fd8378869737e41a545ed9bea0cda1e6c6c9079a17b46f9861f1c0517b62f68e108d933774363cdc70d8b36c4361cd9b0d83362c35fcd750d7b35841d1c3771a990dfe67982f286ef176c35e83a306fe345467883768d7b34f469f45db99b614966578cc48573310c15c43e798820ae21b5c3e706d6176c7df436b86d63f1a1f3c3e70a4a176c7de452586d63f1226cc5251efe13647ba45258a4a3e222f7c5ef1efa13647b945ef8a4a3e1a2e2c5c51ef613647b845c58a4a3e121efc3df0bbe3c521efc27d1e410f761ee85df1e250f7613e8f1e87b70f6c2ef8f0e87b709f478d43c987920f6c2ec8e4487b717ac72943c98bca39821d2c3a50792176472143c98bd639421d2c5e51cbd0e7e1cf83a50bb239021d2c5eb1c9d0e7e2f28e5c87270e4c1cf85d91c7d0e7e2f58e4c8727179472d42fd85fa0e4c30f8e0a872717b470c437987be0de430f8e0886f317b470b434b87ba0d2c30f8e06869717b470a433787b60cdc30f8e04866f17b4709433186620f240a68d19073d0cc669e8d4285e70bcc1d2839306f2345a179cd3d1a810ae61a585c505720cdc17983310bdd19be3378b2a8a1b14340218b228d773ddc5388f788b473c0477f85a31dfe0d7c78045a3930e2cc22d0c7430e8e1d243a285a1103a099c28f88910b36168a24ac4950b05051613b81690289167640e859c8d73000442588230fe51ade55e8ac3157e148c1df408784ea030404f808687fb2af41fe451b966e120c28d453184ee14c2163c2c70611121e13787d488db2b6c59b8ae715ca121c236437586ea2cd2180c5c90dd20c0208dcb25009e00a408d46b596561c445dd870e822b045408c44cf899e2cba05fc279017d11d623a8b368d6711b459b447788ee2cda356c73d16591aae39c8b2c8d4f1c3459546a38e162caa350c71116551a6639d8b2c8d2f1cdc5964007800e1f9a34ac6c9164d0cf619e8b308d2700043f9429385262a12261c29715ed0016002883e853b0a7426140f581ea2c8a2f3c5e7164517a62f48b228d231e7c597468f8f362cba346c90b166109fe000827e8d172434598468984ee051219dc33b16610cfe19f8b3086830d045984345868a2cc21a1c34316611a1e13d86988d0b09d404340ef81de2c8a07cc0f9164503c60788b2281e703cc59140f781ee2c8a017c273005d06fe0df8b28835b06b459341a7834e2c9a039c00300e506a60d48b26835706ac5934405880a2cd21ffc3ff1669100e2018b348803100459a465984ee1962104c2091659082e1058b2c840f081c596420d841a2cb2341c6c5164d1a0635f8b268cff1b1c593467d8d822c9a33dc29d162119e65568b368013002458b4677954a2cda333c7a1165d195e3848b2a8cab2abc59b465395562cda319caa7166d044e0898b2482230444592446f88de2cda308c6111649153e13a854e8c17182c59246138c262c92306c60d1649183e3d18b2e86f7183c59243678f3a2cba16ac799165d05361bd814d19ee33e46778ced020a0d9c0a68cf7020a33b46778cf90c42336466e8cc705aa32ac1508cac86cf2c8c0928b2519ae337466382d51956171c656414d8c660d9c66c8cd7029a0d9c66b86550c66194c16a8cc9195e0d2c2e282b9066e0bcc2f7833118822d64621465586ce335c3198b231986331c32982d4829b3304663814d05a9194e65580c71959194676e85411dbd193e59787b30a8d19365958563157e19b438441a5834a2c9a325c9850b6a0c4a164c2c905960982323c6d9087d190e594816905dd19064b68bed12e517ee59a840508062c142fd463f965205940e381c28c7726d4421889487130e2413041c580a200ac0e24117822e2c922f7c5ef18a90d9e1b38ce0890b12147ce4639890a3e6a319c36719c50ae615c8c808b8b1714648463196561584317cb2b0e8e1c32187ce8b061e3a32315cdc30e9637120f0cb2b165a))) (q (q (ReplayFast.packedGroup 6 0xcde15c82fb10ce0cda363c2fb05721b1a2b5c2fb057215aa2f5c2b910ce0bec2f543cd85720bec43383cd1d4d1afe15c82fb0d7d176e17d82b90bb516ce15c82fb0b66377a297c2fb057214ba1d1c2fb05720e8a1bfc2fb05720dfa082c2fb0572041229ac2fb057214d46dc470380161c0a3adc2fb10ce0ae43ad45ef8d7617ba242c6bb09091b5e35d86d68bbf1aec2ef474f87ce1d3a3a6c3e70e990f762d183dc87bf168c77e83de93470f9c794499787ce3caa2d6c5ad0b62098a0b6c16d0d1126560d2802d0355264e0b7820c8ec318746cb8da08ebb1d843ae8266931f2cac36e8747055525e613387d5103a28e24b5ca710a4d03d607b8b5501e91fe641187f892d310bc0b582ee8b1b2c9c34a8bcf0b192596745852d1d19258e59a84330a4d13764c284dc8947128c595495f966e1bd456f867692bb33bc3108cec92b71f544e585328f332cbc37a8b2f0a8a1f245ea879892b32c9c27f89558f7619f24a9c2b905f6357c297494f8f0a25d24a1c9ab12f12126424898112dd24ce59a841d080524ae0b781c0923f1aec7a588e10eae1b5c2ef891189aa1b542778910923b1a5c5eb8614923714cc41384ed14de28ca487c841108a098a37ec7ab1655002e17d86fd12363574489890f0015246e198800a922722fc6a443e7966a3c8c1c58f2485f7344468983e705f62caa1f3c153164d0ae648982b90a1a0f9a489cb2707ce011415c49119f6e0daa487c2c102991ee60e387b8906733bc0928cec8b8316f42e08262846f08f411b8924847720cc596405980b200ca11ac23b046a24b2486cadf15d611da019c033005d13762b1856c856f0adc2b184dc921724245db87e28b172c94133851f0b151f8e59587450fc5242659587450cd2167a0f6c65703da1a9a14fc29f04fd0d7e1af89971661241e066890586aa0992481c41507fd24062058b4090b7248c42d892d035e099a47bc57f124523be7a58757107a23867ac8f5b07b23d047a248df86360b8246ecd7103b635ca466c1710d591ed66af86bc884310841794489891212a2245cb2b0f6a1d0c35a42f389160a72158cb2b0d462f3435341058562041417948cb9cd639fa462cd710da235ca45fcd71039e35ca0d6cb2704ca1e6c01c81ac91772c9c33286d10cfd22e66cc8da0916f047c592468b83ae06cc34548b58d3207a430a47f98ff21a4a05fc09d017d224628f8890915f07a411184e687a71d846e243d187a60f42455c92d035e248a444cdc30eba3712440c41901e5196e32d865890f71d0c43d4805965a1d14402413399de33b4098813304c907d60fa859e90f71d245a148739daa3ba2438c0890d0921ae2be826290cf38a414a8e2a90b7206c496823d112d20c6418843f1251035606a8b4090b3114413388559036225a418cbc10aee20c2429cf3910a33d247ac483f8566099241ec5ef0bbe135436a837d09de0f2a1e8c3d1168120ee3a38266907336846db48378db21a0241acb35085e149a419c7470aee1a62418c43f04ce206c496482f8aae153a416cb250c3215d4308482b8af6153a40cc4330a4d1236568848d166120560c281830bd1204e32b81b30b3d15ce45888ad168507ee2b98b2c83f307e40fd82ee902329c4200480f92fe2634276480d94e210cc446480b80e201b407b47ff8ffe1ae2404c41d00820b8a403c20916fa082a402c6730d5920060e3852c8f9f120c3e741ad964e069c5bc81ac8feb2c9c312879b034d1fce16a8bd50d211fc63e287cd09d91fbe0c9837b030a1f523f6c69d0d36098a3f5c50305591fa61728b9105d114c634d853089d32cb433984e88fcf099c228881d112d1f964be898909d91f8e33486a286572cc4049832a8fc327344e782628fbf1fec34945738ae61d1c3eec4f717a61a623edc9cd07111f6624684830ca51f565228a4704cd024e04987d3856e2c8a3e8c26f0d2114fe594853f08d11f3e246863287131ff435c4387870e0e223e3cadd16591efe142827e8f7305440d547b78d661ea60f381e504c100de01b87968f4b0a2413f47a38f8a1e9c34847a184961a423cfc28704c2052c1c781e50f3b05a4344479b838e072c1324797852210941714795965a059410b82088f272c9c01e81cb03511e4601a802e8f1f16ec2a7436386c62654598478d93a62754131478b93a620843494785930e0d7c5984783930e26044c28b23083a01041724781964603e45b180f28ef7104c15f84028ee73ccc7a3476d9e663d0a1edcf271e060f6a3afcee11de51d6e2ec8ed28def3ae476946d39d723b32367ce911d4d0cde19b8e7a8d9b399c73d45ed9cce3a022f2c5ed0bc91b2e6e48dde8d9337246f246c78a6a36ca362cd9d1b651b0e6ce8db88a5f14bc6c6437786ee35a2360cd4f1ad11afe1bb8d628d7b353c6b1461f8bd61b4c77145eb8bb21b3c76745d98bb21b3475d45d9879a1b2c75443cd8726187c7494393866e17ac73e43378bb20cdc1c983cd1c6117662ec8e68866f176c19b86c91bed176e2d986c71bc116ce2b586c51b9515ae29a86c31b6914d629a86c11b3d14d629786bf1b1d14be1d186bd1af10e8e1bb83a31ac90b6e13a801107de0b6a1bbc37f06ee35421b6c9bb06d914b618d88a911660c442d944e591b2155c13a86f10af61392294c12d021e14d2259c2750ade12ca292c9bf0a5d145e539851689b3) (ReplayFast.packedGroup 6 0x1f4a4f4c7ad16551f4e59780a902962cac2ad87f9164d128e25187d281632cc434488c9165e16740588b2889672c9c20e84b293bb2cbc2ce884981622ca23fcc7ab0fda1a3a2cec6eb157e2ac2049c0931651160e37a8add156111262248688896701040d2412f81a22cbc582812f04ee274a253c8c9045a0ccc4b788f9015103460138b31165e2c142e585c908a603445954333852a0aba068c277165e1bac55f89de8153053c0a58b2716561eac375803f957e195a015c00304cd009e13b8b2f095612c4227845f08c600fc209858307f6009c2e385b50b961724591826300562cbc2e582770b92170c59285c701a100ae1ae83330e7e212c3c540278b060fec209803f165e2c14227845f08c602a42c183fb082600fc13b8b2f160a113c22f846508c6000c015803d007600b40138b271646129c37d89d2894f2cbc3d988d114e21a443478b2904de10bc56d81c302e201dc2598827146628d44ee82dc80572344015835d11a227444d5864080572c8c2538b29061a00ac5938793029502a64f480a9165e2344186864b067a0a42054cb2306ba2cac468827708b6167405489ea8b3b099406280c9019a0cf41df89c51092167239fc2910b0d03b6412869281a309dc1318847165210ac4118453132a1fe439f83bf067a0edc06680ed01a201dc0528b4104ca0754594805304ba070a4f9cabd156127ae0a482dc93d309dc37d89d2805723440018277165e2ca4217830913a6192c42186fb067a0b94348868f052a0144015826f0966070a253c4a7165d274e18489ab12b721342eb44b3965205c403b816901620b74596895b139612cc35c87ec8b07104c01f8b2f160a113c22f84650b051f1e3d58b2a8b9b16d42e681e101e5160e2018b2b109e0c2459786eb0b0609dc2da85cd0b86172c5918b250f8e099420c80f2932b274c16c4209965a08345b382088f8f031406689e1077e2af44ef4585965206fc5ae81c08b07033c3448148894f1eb4595433586ba2022199c2950b0e0a543fe833c85b3211c3ef40f3964600ec1ae80f681c70d744e840dd9356160a06dcb2f154612b434e868e819f057c59440b180ee05143e340a9957a2cbc37588d115b6272c558403f807e104a051c9e91655024e029807f84d20bba027c5c3164900fe19a8093165e2c14227845f01b627cc5978b0500fe0ccc25584b1089e117c01f8b2f160a01fc06d844f07f60b64427833504ee2cbc02780a303962ca2051cb270dfa2ca40ed84af13560b1c468886d10d221bc2aa85cb0d02098c3c585851655013e0278093165e1bf45978b2b0baa0abc03b866d0cae2a3c4cc8b251652014c0df404f964e06a40a5403f807e1bf45938b2b0f5a2c8c01c89eb009e037406388d11356190201fcb2f01b60cd404980a302960edc2ea8995015200fc07184a6815306a40e58b2881472cbc06d833501262c9c2ea83b7029e01dc32b8a8f151a2a1c06780a3009e078412a40a3866a2c9c06780930baa0edc0a78077077e2cbc07985cd13ee024c19a8b270baa0edc0a786a100ee0efc001801101622c9405180a9037d27de2da87810d422c9c0018b2f005a009c20181c3015209bc59285c30fe527ce4fb8b2f01b60cd44f98b2a93ef2c9c37e85d5076e0efc0a489c093e7052c1db8abd13962b6c4688ab093df272c45bcadb156116764e589de84ab1a4413781c283c316d42e188b7164503ce4218308819f2ca40298b2501632cbc2e189b50c8102a65388b2b1652070c217826f04d20784596859d1075028e076802901c202c45a0824f019e095408a81190152028a06ecb230f561ec4593803901e5036e3758b2a80ff0ccc19a8093165e2c14227845f08ca036c1fd807f165e2c142da82c680ff2c8c06e8a8d15422cac03f89e104ca00ec170805113d6195c4f989ee81bb036c1998335012609dc5978b23165601fc4fb803b05c2014401580dd07fa01dc0df40dd965e2cac37582c70b8e2ac456f80dc93ef1bac13280cd058e1adc2e589de93e717542c249ef964e054c0d449eb8f561ec40d349e1819a272c1df45858cda0aba06ec53f165901fe59586eb01ba01fc3d587b10b0a2c9a03fcb2b157a175432b8b2702a60104344807f0351161602089c881bb052415740db86660cd40498b2f0b0e0bac02582e3019209944f08b230082037406d8b27165616144f4c6eb0ba9278659789e10dd62caa4f0cb2f13c22c9c3d985d493c3051c344815f1651058e0b1868891c7238c25183408b8f172c25640c7818e171c59249df95b6132455849d79cee3a5474b861b1cc61b3230cc23d04cd16f62de882a8b1318642c4445b88b60a424e8c29108260b8a4e4c1a50106069a4e3c843131625c24e2c28b05d5270e0908123168127060668264937f298c15f840089eb2cdc24184f4936304141bf883319ad1fae2df869d0a421faa4d6c2e1172a0ba24ccc9b50b8625b2057c0b1015e11a24c8c27b04cd23be3338bcb0c1d20f64c8899916851cfe14a890f0d251aee35d88ee85830bec6af8b29164e352c45f82c11ace35ea2d1c6bb10790f9e2d1873e87b70f9c2d183da8b8b1aec2e2427d8b4609f2372c2fb0dc9179643385e4873f219c1cf43a590ce0e92387c8670e1d0cc617d8330934b0bec160437785720bec1bb414d85f605322ecc2b910ce0bec2ec8ecc87270bec43382b90725)) (q (ReplayFast.packedGroup 6 0x2652015c3eb0055108637085530ade153a1adc35b08411fce3f98b2e944b1b9c32f869b0cb11f6e46387da865b0a54196409589460252360c6e50d81045e592809d022d0fb637083ec923b2474596465595b6195250ecadf0ca5286e375863294332c042ce4a1781fe09fa50ac65f0cad284e59a8439141b104c1ff4a0b9dee0f72213c42705392826591803501ed281e285850d05c5281633186589407291440f8a36871b0e341c7826087db156c15e42a1930a0fb2063c0c705422c8a08ccb25022e2d7408c474d87ce1d32019c0c3006528064d88319168127fe1d1852f0a7a22fc6ae49f793ee18a459849a39dca09f64d18ef504f918863d989de8a9335c42a48d72825304a43108b24900f201c59646479ae235cc462864693fb1e144c28b3105220cea4fbcedd06aa3b7a099c01f003a33bc676813302522c8c4ae8b2493d723544d7896c93d323544d5864093bf0d9c5ee868e86333a2c18c8e8c93633a3418a8e8a92b73a2c5cc8e8c8ebf1d7c1ed49559e6e247a4a6c8d512d921564d5885492032c145974637964a26d43054125824a18dc591448d891a2caa45bc6e10afa20ba429c5af0aae1b8415e40f581ea2c8a3ffc0c904c91fe65968dad0c561f4e6db8dcc8f8f2c9c28589548f632c8c66189b08f27177c336c99710a518be1848bc5095d18764bb8bc512d9137655f84dc8c2b153425b8b40817f106405f45f5919e234c13142bd91a615f42a7429f86460a1415e829e8b8f00d417144498b861122273c4111201129e6e9861d1b5a36da224c8d1135e1902172c4ff05590ade4c2896e845b370c3ae8dc482a7256c4b6412f85ce2e3c17240db88a622da068c785130a17d459840b182a619b459340a98182030c130402788c6119422f844f165e009c09782b701622c1406d80d10152172413b85cb04c6114c116402b87d2099452a802a87130d645a040d1965e03443758b2a81a3036c2098389165e2cac0688113029e2ac42518a1308922cbc3e984a710961a4a224cb3106ba0d021c4c2af077a0b7414683eb166209945268a5316522cbc0a28793165a1fcc3e187cb08820c4a089cabf0c29036e13b8b2f0b8e036a058c463089e2cbc5828027025e0adc0898bfb09ce1fe413b8b2f016209dc2e585c9015218ba058c0b113be1124268838913c118be35c826289cf09dc5978aa3095a171c27344b98f0a25ca0afc9971e71044e231844f004e0adc0978b2f160a119422f8b290ff205143448b2d02be1bd45fd858311922cc44f0835d0516238c132800316561f5431787ab0f6212ca06dc277165e2324598811309721f1c06d467b8f5e297433d47f99576185215bc46308be2cbc0138b23089e2c1415b85b504ee1bec4e944498ffe02c426843ad971e0d0215bcb2f164616d422482b7151e0eb43fc444988922cbc4a68b2293bb10cc3bd494d855e0a4459888c9130a2772224c449157a2caa224c449129927762da8312929b234456d8ab088932a34550894d056d04be013844f08c604bc5468aa10892253415bcb23165e2cac0a784a30ac60adc5988b8f067d25365918a9f151a272c157829505222cc426e8b2a91f3172c2e4826282272cc414789e0822304445b5811290930284491464d965e172c067414f9656052c0a78b270f56195a224c12f1542009c5978b05089e118c3268277165e2c1422481090b96274a326cb2f01a2172c2e4845281a327643e98b3105220342273c14b1656033c5934449825e2cbc582845f08ca114c3448171165e172422482c70826100c538882709cd175e4d58922825f118c0138b2f04ee04bc2e385cb0b92098c2278b05015208b2199cadf156108b642588210d2502a62e582770b92098c2da8b23052a08b44f087fd066602a447c84ae825f175c5918277025e12b40138b2f160a113c23187f90bae009c22f846508c621244a683ad165e2c8c4f4814f16561bac326865716622e3c15b494d964e052a424c689089205c442485328ff30c4c325878506890eb61d483ad0d6e2caa2ebc7f91356175a490c84b13311fe613b812f095a009c5978b05089e117c232846313c225344f587f9025e009c5978b05089e118c0688b2b124219b459787ab0dd609dc25689dd12d927ae593814a929b253459549e196620d145b1833e92432cbc375866d0f5609dc256859d0cae156c131884b12de23e4490869293bb195c2ad884b04c525364ee86888baf2cbc5828277025e253437d85d6929b2cbc5828277025e12b44b682911662212c3e98b2f160a117c232868913ba2caa3fcc44f08c6009c30a8abf165512e65938415029612e4344808104ca00e40d4879b1651185659880d10521150e59787ed0a8504be5978b0504ee02c2068cb3106ba0d12067c12702121fe459740c58f921852058c10913a5009e13b8b2f160a034401386fb13a5009e0138b3111922cbc58289f7018a2cbc58280d108ca117c2278027025e27ac05887f3166223244fe82950d12033c132800316562afc3d58b290d1e05143f68b2d0ab60c042b7868d0e2e25344f0871293fb2cbc582846508be113c01389eb1662232415786891396277459549f78c962c8a4f0c66504cd03165978b05089e009c4f58b31119203141578abb13962b6c55840b1964e010420e81a9165602c4594879b018a27824f5c12f01a2009c5988b2f160a) (ReplayFast.packedGroup 6 0x3a2c2b98e8c8093012418f831c82c30efc1dd848d02c1295652a8a3496732074454888e966709bc10647598eb22d0a590cad516852c7e52b8a3a963b16d45974b1b936a25d2080cacd02012c664b28e94962f2bd41324a77918229da4dec9bd0011162e09d858a962b1ff4411869296271f5451e8533103a2bf63398266889709e413342e3957e2caa111c22305c6112a026c03100990cde19b86ce95af2b5c5a14af9949a294c5a14af3816206aa2bcc57909d12ade4498bb5112d2946454826693ff22f44d5897492ab209c4aa48a78e8e1d1443d88a704cd25564dc857f15ca28fa3b6cf411e8a1db236ac6d509dd219e59b847b091e11d2336c47b08fe2d0230fcaf915fa19b2240cafd09010f6e5798ab713fd0bee57e895485732be455b8af314a20f6c43382b905f6187c779491f95fa247a4a9caf3156e254a2d1cafd0b451b3e57c86ce8e6b2be439a450195f214021bbcab706ed176657c8ab715e629442ec4337956e2bcc19b46c7956e2bcc363456b956e2bcc2b545eb95f22bcc55b8a510bd51afe55b86be8bb72adc57985da8b672adc57985b28a5f2adc579852e87472adc1d14105956e041229ecaf30a7914d65798ab70a691c0e579870280172bcc0058d951b551d6e57c8af3156e29443ad44d595fa1352277cafd09dd2c4657c8eaa961f2bcc6c94b0d95e63642585caf91d59165e4dc84778a422232233c59708ce1302026c04d005d11be59b8477170a11ba41dcae7147d1a263a2883a85c70d7c17143cd82961a220b0c0b10cad03a60b0868881ab0eec06a83b701d20eea073cb3708f611dc07383be87272bcc57c8ab707261b3c58183cc92232bf436b891096132af459546c98d920d2a583c42505c12c0e4ad8e7695fb3e7c5738fa095f33a8446a8ea295ef36f425347cf89062cdc24687cf17fe194a111c44b176210f20fac22303e92bd63a5821b16591e760a5879c95e7361c2df8d8895e32cd420e83fe8ec32cb46d78dbb0ec12a667728a9895df057c7a44aed909621341314acf827e04ec3ea8a5508262b3a2e3c35d0b8d0bb61ae82ec95d70a441574ae38d9a2b6636585e495a70a4456940458a1a01145934ad389060efa568c29105d50bb601d82ec959f120c1488385077d2b266e182171b892b16591809106ba03d2561cab7164a336441983a2924f249c5fa89249583107c2004aa98b6a2aa23d8c2630bea1a4a1bfcab706fe1ec255bccab195a031a53ecda31b6e29f22dfc5bf165d2ace3de8e82955f120c1c284f5170a11da556c8d509e91e4e505879295571b9c374826286ff0dfc082895d19b12aa63d98366954f15fc4974aa5883a100251dca3917d228ea26ec29505221372551ce8b0b263a3254fce990b6e3a2c7468a7f1cd622a41168a9d869637346f14a9b9d161b8474640a7814e099254cc27d1e69137626e8b30952f052c1db4a93867a01bc1a2434b94a20d2a2f2ca510bc90de652883788e1b294438642fd94a20bf21c9ca5107250cde5288336879b29441e64a8f89060e0c1df48819646272444046bb88262cd2240cf4107923d2435d87571e6a168c79885691eb111f623e848114890a76240829c95172cd41c88402866723441994a8991a22ac2542cb350702080620a840283fb08040fe82ee879f05bc1e744c7936a131a399c4330a5519b67358e850b6e1c4475687331d821cdc76a874d1dd21d44505866d0b452a0e59b8b0111a219da45ccdd1094e18ac45c438b87162cd2222c445092628d2540c75d16551b666b886d91ae529fe74588b31d1929f66e78d970d8929ee5198bfb146929e64c088430acd1db67aa8f570ad23cc43b64a4f9ea23d4c52b8a4e94ef2aec4f7467f8d2a2ecc33f40b181622caa53acb2b0ab61bc432b4a738f0a26044044a6b9602043c08485cb13a5126e21f89970aee126a534c2af0826299605283be94bb2c0426889ee857b2b7c4d5831313a615f452e82bc8b072c042c1444996021122531c9ab0a31297647489288ddf1bbc378826294b31234241867894a337c41258dee829b05346af8d66949f3d440158f528c5b2cac3758abf0ac602c43d686568abf291c59887d50abe101a313c6270c5a099a14dc29b04fd292e209828705c51bb6591835d008217f216dc0a905b516fe3768b2a8b7716ec2df8262948b07340e48b40947f248c5f889249433352c3608b271af635f445f8d5d0d790ade07e82b693bb2b8c004499584fa24f63148ee48a0b2c9c282899489af24f426b4997887e099c40f892c932b05fc2c6480191a226bc4b6470b958e130a382c70b0e0a370c6e28dbb1b5e2e246d647f196562af440947ef86ce24023a7c1850302184a337c66b164e19bc334880103510f9e59287f10fdd0f7e1f3874e873f0f7c3a7434b86960e7a198c3311afd05360a68d808e9f265c3a743c9932e3cea1d2c3a510ce0f2473a47c1874a39c23dec3a51cdd0f7677c83dc84971ef459587c104962c8a3decb270f7a2caa05fc01f017d2646591811f015203da2dec8bd0ab616f2485c8c9143123be4ee8b3491af23bc5974113891a044a0b1c14702c51ee63dc8b2680b3030c02c47a392162caa3c8c7a3165d1e2e46b878a8f1f1ba42ad878e8ef71dec59a4397858a1e4216dc00d05b500ce02b8032853f0e5c14f48db91a616f2370c8a90b2622cc4c8456f91b6)))) (q (q (ReplayFast.packedGroup 6 0x14f629e85ec8c4f032c593884f15e117e64258b0b15d917b63628ae28b6f1fe41a543f799de189c67643db820a1af2190ce9916190bc676486d2823300cc1304103860a2e2453f86cd045a2b6206bc3dd073d032e0658bb7165d032e5938b3516562cbc1fd8901064229cc0658f8d05c61bac18985cb0b92036a065ce63166a37640658daf1a9626940a68b2707e604646cb8da51b76040c25583fb064217e406b8b2d10120d6430a8dd116ee1ef419a8eb314e6002c38284d516563cc45978f611de224041ed8b3507e60bc419043db9cee192c1898e831986170c388837f15862c9466c85010d8211fc41983db1b4229f436286c306962b6454f8e6b0d9a17b45868b891d7a3b5c39e874d07ee3b2476843f79dd6282c0af891f1e6a24f413e4321965e24043258b228233046459789ab14f10c763af82fa823304640658daf165a2cd46ec8b2f1ec23bc425583f307f6040c4808d4b134a05340058b271cc60c7453988090bf20cd41ac80d71d66185438384d50c960bc43ed8313198639dc2e185cb06fe2c9466c8ac31652357c2d786c1106611fc45f8a7d0d8e369c3b0834b15b22ddc3e08e6b0d9a17b474185b717121c4439a8b0d1d7a3b5c39e8b27117e15a47a08d4b0c523ba450583df0ea224447a486cf07921bdc4ca431d965e24043258b2282332cd42178b2881ab272c2c140cb965e032c4d58a7881972cd459383f707e62ecc4808b2f171a2ca459183fb14e610cc18985c3164a040c255842b01aa031c5ba8a71101217e4020835908f60ee453480cb15ca26ac4138b4b147e20c429680a100060c7408c832106de0db25dbc9ab14f12ece5ba8b35165e29c41fd8901164e2e345918a730fb60c4c47c867517632b944138a7a973b1a1c1334b8d8c962cba5bacb35085e2ca25a7ced71dd11c360f3870c961723e41f6470d965a09a421a462d889e18b41db42db8cd21a1a009c01100260b6a15bc109056d0e9638683a485fb0bf41d2470f8e1a1c3a26ac2fd0e1d0e8626a83a086fb13541be473596161cd2587cb0b1d852c365858ec086630cc4587414d829a2c3a1bccde906f111fe6be8b0c88f711fc23d4a5d91a2297258acb9d166d2bce1588af2955f2dd45974845939a2c5231ccaaf166d02fe00e80be83df16fc0f7424f8496093a2cac639165d0e3e1c785948fd7273c5a74395908a1faa0b1c39502c525a64b48b288de71bcc4e786750a610a8e41482a282ab02c40aa40398072047c0e5805300e517965c685e487cb0f8c1f2841896db05c451a449b9d7a3b5c77486f716d90ce659686dd165a2b9429c849b06721f0c4024baf8b2e2d1206ac1210246270c06a866d07c60ee2062c67501892be657c8f52818b2cb42bf80c4975b291c3388a3a85330a6413f4bab88320bfa58cc24b0d1d04060808b2a96232c6458848df807a237a5d0cba104f916ce2d985e48ae715cc17d4b5796ae3d4253bca4d1ea524462b48a771eb23e344884ba99bb20d2a5d3c20500d20832528ca51103d2e8e6e686c896b72d6c53e4ba19dca2e7e7648ed0903f10fc3ea881f04cd29de2688a76973b120c1f7846e973721ec35a4b998faa28f236fcb2d0cea1b7c3554b599dd22d625cbc17504c51d662bb892e8b1f370c6e2858f0eb108861108a3490a31d444284b93966e120c2378b8b076d2e4629e86c2971f3b447748b6c967b04f459e4b8d9b2e16ca5c5c14b07dd13be2ef84ee903f207c401800496ab28a4511891c835706ac5aa81a885830b045864a1994322c325c4ce97162118e62d387c916e90f461e886388d9f365c59586cf07263a2c7468a7f115208b25adcb5b1b992de65948d5f117e0e4a31cc66d077104ae677812b19d913be24285c509aa18e41d084ef06d50ade09682b687730efc5bc83b8934f25ec4d3897681ab048409180d508312e1e08f81cb00e52e160fd880504cd2d6e3158dae8b573d447a9851307d60fa42d54b179b86371410bc217162d1b2e2f286150d9504ee0a0813b027e25e210dcdc31b8a08b410d82170c451d5e7a4891f0eae3cd4798856916b52d460e48b5097070f247a445e7808a179a194c05f06512d3e36f8b4e876b0eec5d083b496ff3a2c7468a7f14a103560a880d48057295c01549d79652357c45f856a8b5f352c5938b291abe22fc2d7495b9622256c4eb4b7b9cfe0c125bbcde706f12dd636e87ad0d212dce6bd8b0c860b3a5458842f7860a1f52178c2f105ee17e22d7c6bd0a790ade2d782b68c3f3acc30f4b5796ae3d4a5b6ca0b1dca2db25b8c673148e19a43a2868696b3282c5ac4b6f8a7a368a5b6c27d09012dae29e86c496d318e42774ae395c61b3a5b3c6cb0bca2d963668a9b0d9d2d8e74a8b111d792d760af8f8d16b92d7e79a8ed113450d2e6f1834a96bb3d245adcf591223177c48845db8bb617925acc75102be214642885a296af0fa41f5826496a722a442a447b964e11ec3368a4516a3091c0d34b4f8cea28125a6c05701860e5a2ddc5bb04c614841564af38d4e1a8c1258af28b2b07943ce44678b2a119a28ac2710a292d2e3398a5714692d264e18510968f2b5451e4b4584c61e3e2bd878e967f1b343674b3d826e10fc2ba850696772c8c2fc82df01961062088c1111649286e59b8abf1435174e5958acd0ba529566e18af51b8917ae40f8a548ae717ac314875e863f) (q (ReplayFast.packedGroup 6 0x84e549858683c30b0c4808ba5089e118c1718b2b04262cbc13f88290dd62cc446889ab15b6086449188ab077202841e180bb03c22a4c3c2835d09be2c8a0f0c3b907ae029420a802b04ca078418986410f0a161a0f0c001018e170c47c81e1164a14a459480530a222cb24f7c4330401086655e89ee84270b8c1428b30817f02fc1098219168127be46889ee923b2cbc3d387c30d21204e0df81710a7e2cb43e4891c88bf1bec37c89d280ab2ca4219805485c70a1c1618b2f00020b8c52e841d15b62324597890108be2cac591859d14e6276c47c83128edb10bc49944ef9e823cdc7a2876d1eb613ba0fac81303ea099a5dbcbb7166d300e4b988eb125930064808b0108dd2ffe594843300ba2f3a376c24b0f561eb43768b26875b2bd405f42f386c20bca071c0430a06038a19fcb31075a0cfa5fccb3100ea0eb45f847b58dca2ca46af8d670f692fce6d087611b7a22e25f8c07500da0cfa3dcc4150f710d1e148834696b70dfc3728d6716e6368c29a8b5b16552d465a88b2697db1ba42a745b39b5e16ca57ccaf91ea106ae0d58b2697d7015c1304afd95fa1d025f4cb2519b220cc35f4381966a0e04217840491bb15c42a747df90461f7a056cd711ae62ca446e81d2810302b4040820697cf01f4041858497cb2cdc56d8a82979b26ec32040558396015429f483b904e20ea211c82713722232179c42305e5082e1058b3492ef0c4c4bb81b3909623e20d8c1b10366001a5dbc49308e1286e5e68bb7166e2cac5f2838b1182286a5f2c4330ef52f8e3f68a9e976f0e14219877a908b1b7459684b109222112532ca65076d29365268292976722f45db46cf8cca1b3a4dbc7b3136d030e1378bb2805f030c0174b7582ca2dd25f0c8bd0c9526f657089bc97bf01641304bd7917a2d125e6cb01166e2f341c24bd38ab6174a40fc8c50db2099a3accae5087e1d6440f4bd18ac21c4a5e7c2690c852f3615f8b050866149a512c67514492f264ac8262978f2cdc3758bc5957e29fa17bc37b03260bda306c613178e183250ecb370dea28720e9c1d304c910a61348428932f231436c899683a307445a04bc387b23d525e0c9b515da03625dec269093d2eee2e1840f046203621f6c5c907d92ee65768306968b26bc2e186408d1b10fc251868c942b1b9c50a440f881e2d125d9c17105dd2ebe3d588d697572cb41348b1e8f6b1ed45c9c91316e52e367b085de96eb074c0e146978d2e1aac5ee8b2c948315ec49143f987f22bb217bca4114860bda58fcb2d092605bc10243cf89260f3a4c9cb2d0926264a58ec7ab15561a3a58dcda116171f4c1a547b58d821ed423f42b58f920ad2571cb2503722eaa32dc6710cb52b0e219852694ef29dc7a84a9f8dd61eac53e491f9b2e368448f8b2a94ff194c5ff8632822f2c9408e811694fb1a3c5e3866694f31eb44dbc5b50d1d18b66e6837888bf117c31648a7820a0dfc66c85951985229651e8bd31471032e0658b34818b2cb457280c48a2b145419447e78ce62c7a3eec7dd1659032e06588bd01351c3e4218b2d0dba1f9a065cb3711822cb459b8b2f1602032a364cb2319862b0a30fc59b10f506b600c8017003606b2253ce990e6911ee56c862b16550dae59586c706d50e8630d8e6286d718ac56c420b870a284a0d4c8a5114d03ae6d087f881972cdc37a8add05c6194a055c3a106d5026e0658b27070a10541ff884f0352032c5938b29136e03ac217838508f60e3c50988bf1a9610541ff884f0866082c3608b7305860b147318f611e82365c5958a7100822cbc05588271356225c406856700be06043c282e116a60c4418d8593045a16ac04d8a791d9218a46a589a5029a002c6d287051b4236f4253870f04163bc47988b2712aa26642d78daf16021b1453e8f8d17261b241bc861e94f32c941348a78835306a45914a7981521064287447b964e032c20a838507fe213c53c8b2d01d62ca421789b701962c9c20a838507fe213c2198431085629c40208b2f0156209c4d58ae5112e159c3c282e10a5a0c545a5847b077129e65978b23130a16d44ff49dd80be20324dbcbb7165d0eee22985828353261458e89fe81572c9c0a883bb015606a2488c1e703ca284a105c10506fe336466189850415220658080db0b9225ca422c5bf0dd61aca30fc7c10c3d1f9e4da87c903f619be22887e70a3e1172313c9e3147903ae0758bb7165d13de3e08e82810f079c043429d84920a721fcc27501fd0f2e57f89b713b90ce65e084f6848f1f8416c8262841716a458d40eb966a29c40658627165e0f2c595891107f22ca4217842b086203ac5938041083a0b844c389ab0acd03ae15f8845164e2b344d588270ace223444b8983130a060452e80eb04ee1ff41838aff1162209c19c81e50f3903ae15f89ab104e225c18a8311164e1074020866f111a06045a982cf058610e413a8a79164e02a4440824b048e09245a08995165a09a404f81e7091e082c075847494f32c944d58827112e22340c088450a422cf45d787e1175a294252eca6b14b9265636e86890d69247e3618b5a8fc724243f1824b094617f2488cb27166a0f2c597862714e626ac2b34831939209923fec5cb0b9223e43f087fd01d91b3e36e86890e25197632e865887972c8c59785b5130a189c4ff437d86fa0f2a313cb350c4e0e122f6c67515d9) (ReplayFast.packedGroup 6 0xd745a68161152a2344231844f174a240412a827504c210e4142827f067a20a44d58c0284ab058422981611542046459389010c9a2caa118c4a30dfa026405880a315d508be018835d08c6113c12a803101222d340b08a9511a2118c22c8465174a240418988eb045e01d403588070026134416389ab04c224b4118425595260a42118c8290f4908be1ae8463089e0d1a018c90111a20c4c5918785052200c4480844f08c6046459388d102c22e94144822f1526009c21c841313961cfa117cb2f154226dc34e87b3151a09d43c6854315d608c4058896f01a2128c32b4031965e08bc0188843135629ac2aa8452845f26ac05888d1089e24043208aeb165e0464593866111f220842b742159092143a104c9ab097d061e773827c82c304645938031089e02c4575866b165502be5768998814b2604189403195b600c204cc4a30dfa195a03ecb23050a0a2c0548265083203ca018c44f00622bac4688b2f12022cac026c6eb13e500c64808b2f00622c8c2da804d174a104c163840280630264013804d12022e94227846302322c9c4688161042a02940c3807d165e2cac3d586eb0152082413280310b6a13cc594826f00a62b8c4dd84130bf500c604c807d089e118c08c8b2711a208545958b2f0dd60294026820904ca10640b08027015205540ac82530f5612ac079808f1652098402b80310f0202bc1274209851627841a88adb01b9054e4d589288133113c2318161042a029403e809900ea01b419f4099965e2344231844f12020264480846508b204645938b2b16522cbc37588d108c6113c048835d068201ac009880704aa2b7c1174099964616d41488a930f0a0c4a026c46508c6058410a80a500fa2cbc0a985b5018e2c8c026809904a901364d58b2f02a616d459180c707e60fec052807d12022cac10a816111a2118c2278465174a009c1048265009a098400982e30142209c49142559646024400f8463089e1164232835d068201ac03a8b29100e134425742098dd60a2c4f080cd04320efa0a9c9ab11a224045978b2b0dd6046459387ab16520c4c3c2842f0fe6151c53880a5042a0584231844f08b211940a98275041205c4185420984122c8c5a68261004e2a4c148420984de2cac417855701421a8438b8204830f2cbc59587ab0dd619342e185470fe6182430284e0814b04645938b2f16561eac48086eb0c9a11642328b250b86151c2a28b2904aa046410a8b2b165e2c9c59287ab1202170c37587f30a8e19344688ba5014a2cbc2e188d108c6113c5d28901030e0fec1f989b506260ea41d586410f0a2fc42c3418784120e9a052c72907e602943018153030e1adc32b4729965e2c944688ba50412104a12ac807014226d427042098b8626bc2fd40a5936a138203ec119164e2cbc59587ab0dd61164232890100fa02143948459174a01f40528119164e2cac2328901010a2cbc3758b29003a009c04187ab0c9a0584468844f0412160c5128abd04aa0fcc5f34255877e0a5435c8bf904ea0952394cb250b861fcc2a28b3284ab2fac12a4693852229a2268cadf165e29ac4d588d104ee009c1aa85391252208443544af964610641ae80a914120982117c35513562cbc2da861d125224b4117857d0a8512764d7849c842b085459784af14d6134210ac4af042900fe01f8b2a895f2084468890110961a4c47d84ae88bf104c39f42898a462cba10ac119164e240410a87f311a22cbc144868f0f562caa144c769062623fc47e8656842b058408c8b2708b2119459784ab0b6a170c2e488f916462c943f682770cb205c459587ab157e242c46b82e30e5209845968209010a1c242cf8155094608540ac8253049e2c8c1ae80350bf9058608c8b27165e2404000816105122cbc3758b2a85131fcc2e487ed0cce1eac595416192022cbc46881610512117c4808b2f11a20584144877715b62ac222fc45f15b62ac22a7c40d16550a2655f8b2a82c30a245948c0b152200044688119164e118c227845908ca2cbc5d2890102c2302c5488a870002234408c8b2708c6113c22c8465165e16d42e488f916461fb432c817106ba0cf425186fd11ae1a841378715040a02844d58827124505863f983130f0a0cf454984a30dfa1a3c3f6854f0142128c1378a91150e2c24350871703462cb458f85990a6600ac35d816098172344597890118162b6c5584c0b8dd62caa08cc11916553026594879b04ca059c2c24bf98b96172435cc45304c612b435c45239192192a26ec06d17f1046608c8b2f120229ac59484dd0b92148a603c09101e9148e59786eb11a2036c55f852289bb301c5928a6b13562344375896d109e13741488b23166200cc55f80db04ea0fb43cf8b2c980f29ac46886eb05222cc455f85bd01b5301604e820497bf2eec4854a5d85922f7a438c1c710e1220621982bf126521c60b281c08133026443845d5882a2a5a294c14b055d103637587ab0ba90b8e206801283c31034342411992022cbc08c88c90c962c8c0f08a730626172c55f86eb135622020f0c901165e04644648abf0dd6213c4d58a6b0aaa036a08cc9010232213c3178b23089e118c08c8b3106ba0cf4549808d004e10e208ccb3116522cbc37581e108c6113c5d2890111a2086420a83b7029604644d588d10b6a13c4186821282332c8c19a835d168a0cf4592808d0231))) (q (q (ReplayFast.packedGroup 6 0x2ca4217892a808b011421e4037858a00da354cb2702a2071c0d543f7827e04f441983f716491a1628587b30be106ee228845c835f06ec0d7855083af075c3ea4331866235c40a689a51a9635245c08d728a1b2cc4591835d1335125e5968ae9092d105e20b8a66808f2c9c2868046862f2c8c02183168cf31e8c3f1452f917a1ff2111c223164500fe297803e8cc32b0c59a4655932a2caa051c6fd014518ce3b68b348c272ef4594460d93de2cd2304c871165118164e687de814b27340524603885e2a12100c201166917665e78b288ba72dd459442b5856a2c921ccca79165d0d865528b34853b0d8414e416d873207940b644fb966e13ec35945c5966e19e45fb863285ab0b545974087864a021a179c24905e515be3dc8b268aab220459a4339965a0ce435645518c1a2c922a7c9df165d151653e8b2e80b30b2c02c452391861e3a1d3c3a71db913be32a8b368037006c00b80ac89c3008400e80ac89a309bc3e48204809f09a402787d081132c8c08e808901e912fe260855908b912be2a888dc8943104c025446587ba3b9477386291d6a1b4a231ca7f166d117e58e8b2e88b32b9447b445584f61942053c1c10052029a227ca7f166d103656d892c87e7213c35d83fe8797213c57843bd965e0eb63f68b1c875707745cb43a9904e203203ac06d00ca081a035c07500d6081a1d3cedf13ee20fa175c81b096a223c45482ea873b2c942c482670aea184a1b9c6eb157a19e2078c19b032e03c21b8c28305350da620e812e86a30dcc4a84347965e1eb45558a7c867f01d403582108053070401482ee85c7170c4da80d885ab0d9c5ec82d485bf05c417742bd966e2c044688a1d17fa257a15ccb35073a0dd2157cb3508260e141ff428996561bac595866b0f561fc2140ca1704c1021e046808684ab0e2c1ba425393562b6c41388d11155028e25180a2849f1f2453783ca8463104c568422f960a2cba0f0cb2d10f61b743ee41619dae1cf43a687510bde02ac36a85df02b33d647a4815f1416046e5cf8eea82332f4c59540ed891a2af423740b7837211a408d8264815f24fc4a38b42814b1fec0764035966e1b8c56e8454806302dc4e2402782b204645938901165e00c459285c30f322344227845908ca2e9459586eb0f5619343f98547165209bc0138993041a05c437585c3100226bc2248219109e25cc3c2841308061cfc5388b3117760c2a013c119164e24045978031164a170c59586eb02b2009c468844f08b211945d28801135e112442789730f0a00d410c845f166100d659785c316561bac3f987cd16521eac2a38791153e1e640528abf05122c8c4cc89b5015e0c4c171884f04ea0c042ad8a750f0a098405080a30d4e02c435486af006a1e543b187e908260da42c983bd14da29320acc119164e24045978031164a170c3cc8463089e11642328b2b0dd61eac32685471652056403a806d135e2b6c5ef833e82b3201c05089af09c1009e08c8b2712022cbc0188b250b861e6422c8465004e2cac5968b2f0dd61fcc594826f02d22e9a0a9c5d90ebe0ae43148eb4806300c4594408f85020a6a037c265051a128201fcb5b069500c64808b2f00622cc408c8b270a462c8c231844f169a00fc251806f011e2cb40a9808704620982083c9ab0a71023e0188b3111a2240408c8b27165e01bc535830710962cbc37a82bd0d362c74595406f80de00fc0188b3111a22cbc41385c90b962b7c4d5892d11e20eea037cb2f0b92172c01f84a300de24040188b31174a04642918b23169a2344231844f095612c4596808702a60984000808f02c22cbc29185c90b9623e413b810715761e3456d8ab0820f2c8c596808708722d3413080b1165e170c0638a1b08260a1c1df827f14d202ec20c82df04962cac0aa86b502b605641d6837104a609941278053020e0db408a4161845e2aec3c68adb1561054e596826908b211940138169180900fe480803116620464593844f02c200fa089cb6909de1dcc5e185c4811f1bec37c88f913a500fe08c8b27165e153c59780311662046459381e1089e00fc4808b2f00622cc42918b2300de118c04781131655023e480803116620464593808f052a078422c8465165e2cac15887ab0c9a2bd432b865f0d722fe418087f30142095201fc2af01622cac3d5803e811f0a544808b2f00622cc408c8b270a462c8c5a681e100de118c013826104ea023c2918b2302262caa047cb2b0f56193432b865f0d7101be4808b2f00622cc408c8b270a462c8c5a6844f02a6128c0378027011e054c251890100622cc408c8b27089e0582047c1e104c209d4595840d0f56023c32680b10cbe0abc14a86b882c300045978b2b04621bac3d588f90cbe00fa0a9c901165e00c45988119164e148c59188d108c6113c232816102a608c44808161165e00c4598852316462d340f088d108b211941308277004e01d403582bd100d0b8e0008b2f0dd61eac3268abf0a8e098c2ad8709016219ac11742558e2e201a118c001165e2cac37587ab0c9a2afc2a382630ab629d42e980b1045f0a1c15741538182054a0f0cb2f0dd62caa0b0cb2f02c21bac595416180622cc40b08abf165505864688b2f0b92172c48080da82a71a140f080a11272054a018cb2f02c200c42e585c908a500c60b08aa1151a0464593844f165e08c411780270062) (ReplayFast.packedGroup 6 0x10de594805d086e01fa40cc81916691a0e5728aa6869f23ac3414349869e0d245224519936a14620e0cb29038627740e044db80ba136a4cac021003a00642178c088c432cbc2da8620806b1234241803508a62cda411c08701fd1fe62198a1b05720fbc5984503964e049c0848a610a061bd23e6cae715b613ea092ccef19da04cc0928a9a8e3f050454047118722274a2ebca6f0f9a2bfc4de456d9662026c14a856c8b532fcc5bb4473920225ca238c473174a11c22a6cb3506c22e942aa430380be0c0c25a44cb8142132a17ac7a905e913fe5208b28896f2874593445595822cd21c4c455074d096e59384ff0b1907ce4ca8edc8373209c2eb404d939601320b9c7110e3e2c0c741407b80f6335c0828a190b5e096a03dc07b19b2041450c85af04b501ee03d8cc306fe28642d7825a80f705cc1608b2f0f92169c548807b164e2cac6cb8da10ff206e20f8c9b510462bb444641b9966a10e454a4173953e2cb459582c103e22b2452a8b2d0b520b042d7837f198206e40f381e51652365c6d0826900ba05cc2198b3483732c9c5968b29058207c42a684b700f607cc02f805304ca06e40758b3483732cd40dc842b071107ce59385a9165a079c0f28b2b165237641a58d97058236840f981f10a9a12dc13481730386072c0e6879b131e147c1c44a9f8582096a1c4ca7100f62c9c59a843108460f2c3b184ab07111af61bf86bc8b532cac2d4807b164e2cd40dc842f165116a62d48b2d03ca079c21c8b348b532a841bf8cc3020a336459385a916522cbc3d687c9153e2a9659a841d0d752a8650c85af04b52a7e2df89010d212a5659a841d07fe240455740eb85860b140754a91801e00540754a8d8b6a2aba543cb35083a100a387c5b51356271a0dccb35083a100a03fcb2902de01fa03dc07b03720b0412d85af020a335c1bf870f19811f4e06285f48e1f2c9c5948033001a10e459a4579965a15e438741f19b5e365c6ec8b1a83df17d450a41b9966a0e6c16080eb97521ea407541779ace2dca0b9c2ef1bb20d2c0f981b905de07e40b981ef02ee07c20f9cb2d1b5e07cc3e94a8596ee37623e9cdc30fa51fe60f387f91751096e48f834b1bb1095e12d824104ae2d0a2d4c10506fe33642d48cc284ff0b0c13f4a7f94e2149a2e3c2c50b8d29f63e5887a949317242e581b30fa122ce1338451116608c2254cb41149212a22c4cadb11822ac2275cb230b1213aa263c10506fe33642638cc2904323e418448179356208449147f7902e1fdc3d849ff930a27fa53ccdbb1ba129d673b861b16f5112e36c844a8b1704dc2c54a67850a20222f8c5630be1162e09c858a86c32cd421982bf06c10f1e1c58a71078e28f2526c7d511490bde17b8b24948305940e387e8834b02c40d248018f662cac555866b0aae195a3b6c51f0ed9059e580880080d32cb40b7802913262c7c0348166943b00f40e581a6942f017c24f8b3489df13bc59b4a159316298a285c50b164d28360c08896847315fc4d782388ee71eb43b94a0984ce1a242bb8740916b2cb43e4857f116927ce538843313df273c4d5882713be1f84576859689e326ac27849df91a629024e9cb37092613ea14cc28305311976338865c8da3073c3688b26902b203c40a49c58f362c9a4dfc1b7124d26de02f8a7105dd25be4b88bf512dd26ce21989be93370e2c5f2406b96521fa4035879a85bf0b7c5024995815e3b7a4c7cac90c4608b22eec6950bba1a824b1c42507f9257e53884048f8f2c9c3f68a610cd61f1a42ec85f10ba19f2174c98b176626ac5318b3109e22ab20eac1d5168100b601682e8826304c404880ee88130d7402087968447104c2198408808b0114111494788a613ba46dc55711b5131642184c48a17142c33e493f942a2caa0a4ca0d166903a60a480e892730afc59484330a4d24b659587ab023124ae084810f0f6f2bb44d5888c843f2b9c56d87b7166d07ae0f5821f0e25064e0c9837b030a099a494ce7f02070c140818e8c8e670afc399490b9b2e2cac6db86c31b5e23ee45385ae90d72954435407580ea1e6a47bcbe3165d23c6427899891d72f54340424d911a093444a48dd8f0a25da461cb2900ae184a448c901165e170c3f94881818e25b2104c84b041121c659285c3136a064a435c62b045a2cb40018ac904c9216602b8b28907f15dc49b892e90532cb438787c91009206e59a82c90a4d1ff657287f1904e28d23f4cb2903822d840e1449d8afe2b9424e47e38dba2eba308cb250afe26bc3e485c30c21112e462844b01591f7e46884ee87cb0f944e140eb9656365c07547d184c620843d847b99646047456247a58ca2000c1d34167814e059c13247a3847611423ccc23b10b11e565738bf70a351e3e20a83808f1b10ac2188b408ee72cac2ae898e8edb228422e47698d7610145388a328ec7213c421841d0082189227ec8a111210a3e14782b306750e0e59b848307062eda156c4fd0a3a0ab233bc67716022cba2d1c4e112c9056675e8ed70e7a1d343a881590b4519de33b810f0212274a033c067100d19de2e58b2e89df2b6c2778bdb0ced040e182810311523a2a394c6650da21a5237ec27d05e30bc477346fb88720aba37cc5b515fe26cc4e346f5964e1fb433e46e3966a0b2c4b146bb966a10bc1c884048d732cd450d46b39646106460382648d5f)) (q (ReplayFast.packedGroup 6 0x264c2df844d0f52033c1a0837100ea2c9a17ac07f164a289c51186ab166227344e7807f164a17044da89cb166e288c510838b037227bc46a85f504e6148459782b5165a0a7c17a46ab937228fa34bcb2b0cd627344ac87b50fc101fe03f8b2e8c431af45b544f98fda188203fcb29139e288c46e8aed00fe09bc1348b5516550ab648080d880ff2cd451089cf1446289c27c82ad118226ac5948a29071606e42fa86ab00be147403f869716561a2411b855510a91aae5948555125513e65968613086e06e402f892b0be90ab659389cd144623945938b29139a273c47c88c1144e28a45118a2107162f740dc88dd0bea1fb415684f902de1aac59589ab166a1a2411b8855057e104c20144f985de13e402f892a91cb23743f68733165506a60d4868891bb234c0dc48d99356234c4b648c1966a10bc59448b98afa06e245bc84f057e26ac4ad485b95a629944e047039b6e18b2212ce63064221044b28e7f09c22b247358b6f161507c659a8b37070a109424182910c722a5c192820a801b07c442d8b35057e003459b8b05055d0416082847f1abe0f6a366c6c116de1b346a445a98e0616a2371c7e30fee1c142c186e290df1f8c3fb87050ec21b8a16fc9cf05bd0dde2ce837690833a6c58648179d362c3a39ace9b0e691f0674c8b0e82e71f040b948018f823a123dec7bd02e50de66e783788697373c1a543318662369a005c331001505360a68da48fef05346d347e3829a002a361c9530d851b164a986c48d83254c6d1437f86fe1b02372c37f0dc9041608286c08fbf1fdc131406980d22ca217ac2f5166d1f464a38b368f6b04244004223857e088a147c28f16611cce3f18b2e8df71bec59a471f960a237233dcaed0fa1136e26d8b288cdf233c40b465d951a2cba1b9c373166d18163998b348c072b2c33d437b8fbe2cda181ca710605043602f826f021a0dea300c995165111c62388b368af3273c32e4519935e277a274c8410c0913663018b3485fb04e438f41f183e2357c19841f183e2376417e8d971b410bf626c8da705fa2bdc5bb41f18582216c3308e63001a07c466c81050f6907c659b8b0517962cd43da851911aa07c431c8bb3166107c63d584e9166a07c41c244e999ae04143da41f1965a1b743e4860f165a1f2436e81fb136a210c160869b06ea29c4337857909d21fb430081f08a3304141bf8cd91986262c28c486d90de21b433e485b90b6330c1bf87b510b6330c1bf86e5029a369c6ec84d905fa2ddc6cb8bf2914f2c9466c88330a69216e2da86611cc626ac4e3467f8bea2d12266c847014b233c05244c79086250a006cd5f0662198473184c70f6a13646d384cd160219fc2e585c9001a114c3ef467f960219847318843061113366ed82fd16ee365c5f944479bb2357c1988b2d1b5a111c45382fd0f6a13322c4cd5f06620b0426c8dd905fa2ddc33f88fb0b111c1e46c88b68b531c142d446e396ee0bf22d4c5a905f913362668b768cff369c3b046618cc2357c19846618016365c6d2870509aa37622d9c4391495167608286e48b13369c6d18af68b072cb46d6862b14f115ae52a801b0db2263a26cc00b1b4e1c12266cda71b7622e223dcb2519b220cc1bb44479b5a2cb400587070e0a18ac6cc8da4869f0d3c593432f904e1032196cb050dc62c5217fc16903850ace182836512ca13842f240118ad6004212ece771cfe109a0d9c98b0b6a25ba079c67f164d036e2c98b06814700342da8b22809b13045a18a6d112d003659a802715b6031c1c282ff001a29ac58085c30b9216d446889ab01ba06e40d98bf912ee028411a878511ca2cc424180a3018e16d44688adb01ba170c17f8bf9160226ac4bb878511ca2cc4120823504a617245358b3516561bac02680db156a03cc197895112ae1364434832c814723945988241052a209c4f0833d15260acc1a683531656028c37580db1572111c12e8b28888f0cb428684d9134109765928857088e159402e843304b9111e592889708ba29c44af805f04bb097405b40f391ca2cc42418295070a0a3c19d83550d262c94132841901e500364688b27166a105417f8385104e009c0068adb1602170c2e485cb1356037447c81b317f22c942298001052a257c22386eb1655111e22380db13f623b42ea8b3104c229741ae8037112e215c26642ff966a003456d8b2904ee23444d58385004e0fcc21c8385104e009c17f847b070a009c4b5447b8cc2116e4ad885a8617286c59842ff93b60e14013867114fe14ec185421585fe26ec10a4447891a29642c48b30802311ec2d9400d801a2cc42e58adb04ea114c4608b010b3a2caa006c2750b96114c46885c3164a021c046800d00220fbc5958b2d0b060d7422d44418882111c2b34623826604ac31185b882273cc479a88e10bbe121408980aa89cf1aa420c426d8d121a8212ec25d04da139a49ec6f71279287622085669433009c5828bc68347068c3ea4a0d84de1fca48fc84f12e9208658088208b5f357c198800b0582369c3828cc306fe16bc6d18af716ee0e9439187351d323a0c3e0891f069527764d7856690632c9c145841d10611c463888b368ccf199c5e5860e85e33ad437b82f0937b05c45d8495b941a2232475c38b06e907ee59686dd0f9207ea366c8bf1651109e4ad830486cb0c145c48b030d9909261b28249084d) (ReplayFast.packedGroup 6 0x3e3457c84d51b422fcc22d8b77118a2d2c3de8b911b5e12620aec5b513fe2cc4241829114d2104c16e83091602300428d84f501ce125c03c815c861327fc59888770612034427a80790ff5242e580862e893314045b5890a82bb05540ae849884db09b4596490b9d6a0d2c735880112520562400c80108ed20f66cb88390d0918d67a88f5314ee18d4529883c8e0f2cdc084870708a5240e6d78db7165a18b41bc856b1153365c5b5488b842e1a82342c34b0ad62a720acceb502b117de10983b707f617dc21c463595f2144c2ae86350d09221e15782d70f150dfe1bf8b26910b19cc03a472d910a229212acb351116221c21982551149177611282270bb91cae398872b14f51b1e7318cd9164a3524593830502063a2c74681250d8e0c44454844a8e4f1cb43938a7a910b017c538888514da030c56b8a3691fb398c66c8105164a11dc1908e6b024a1b042db45cf966a0e442e7437f8cd60dfa47dcb35070a240a2f3c17d02f6179a476c42f15150e1e1488037070d23961c58af090ef21d443b8970919b1f245d348c182f610f244cc43915e120d659b8b3516620a44241878b070a13d4294806314251fa64088ba508051c5638a87e8904b2cc4148848306891fee1fd843900c613d23f4c7190d12207453d47b5939e2812298c9cf0a6109c613883288f6718fc596478b96620a44241833c823b2c9404e811d0a1d1a2e598868b17a10e361c683be834b2cac56682ab05620694351453b91a214ea3c3c6c515b2398c59f85a3072506be0878127035d035e76486291da23ba477280d68ee72cfc5648a5515451d765988eb30c523af45c74757887e132a3a7c8d514c50c3e18783208e4b36dc1a542e788260b9a355c38b17c91a366ec8b29164e22fc1608b6f12160d2a214c4291659182e1c2899a80e32c9c20a86a880cf01c403345f1909e26ec4b645e78f5a17c22eac77316550b6613185f5104a0b62111c38504451706480896c863b2cfc178827d07923ad436985c100360e9c18e45c19d6a2cfc17886d304fa0f2417d875f02a622243d245ad8f121e1c4b645558d7a2dac56c8e77167e04941c940f796462cc420c826501ee000c346400f801e1ea40a244599372116229dc98b098d149e56c856b0bc9142e49e82f089f33af475f8b3f1d6a260473144ef960a25b226ecb3508062e9420044d18ff61e2a264cb771bb1130e25384370e6911fe59485d1039609bc466858488ef0c844208437960639fa216ceb311fa3ad20b3c5c302cd04be2098231025e1e142f3438784c20e1c2ea42e7851a0b9a1fac0b10cd6120c575437f964e2984285437186fe11fc6af86bc8697365c5958a9d069618ac6d78b6a86830d243cd41a5849606920ebcae705ea075c49241a383460bd20decee503790be64d5845a85eb2b9c2498a3c837b09f40ab41619daa1cf43a6811b1da205845058f511ea6055c52b827d0f4a3b920c7cb2519ae257435f418b96e6244c082415787921d5a084c4c909dd029e5b589130d8901ae5978b35165201ac0de818b031e055c08480a113962cdc1c580a71652055c1c587ab0c662c9a053c633164e0bd4480869104de15f42178b2d1756124c0b788c308c211343d48207011e24b426e80a685eb14ec59b41bd9652055c1c58835166a10bc0de8b2d0fc2273c0ab89cd0716240459788f90dba033c5438b26837b288451387e1037a042459a892b00be184a0abca27037a288442789ab111a017c59a8157165a184c0844157966a0bd45978b2b0dba27344e788f907ea24040ab8b31109e06f4084806b144e28844d5857d12de223444b87e116521e144308175019e153c1cc8b2704961bb45918601008212dc0488593106226b217ac9cb166e2cd45948b950d750a7e59687a91755055e5108a2700d606f40ab884f13560ab459a8b9513962cdc35d8b2882af062c3f08157125506f60de82bf166906f60de838b106a2ca20dec1bd086e04220dec1bd0fc227344e789cb166e2cbc47c8901021201ac050838b165a0a7c17a8b2f06162ca217acb3105ea0d042df801316460be4593855516510d0648087f31652155459342f592021c9459482f50c9a2caa17ac555164d0a7e17a829f04de2cb44e689cf165e23e4480838b06821b745954341966a10b43f98933164d0c2e59a8a1a85f313e459742f5857e2cd214fc1bd0fc209cc4e58b37166a2cbc0848b2900ba25a41308b35053e0c2a0dec06b037a10dc08441bd8afa2cb2084ca2714462c9408485190fc104265928a27139e288417c8b25166a272c17a81bd139a273c035838b02110be64da820c82132cd415f8b37120209cc0848b2f0b8202845438b270fda2ca450d8b31053e15fc59684930f5205bc26882d516550bd6592806b177e28844e78a27164a083459a81bd07162cd415f8526841b04245768476837b10bc59441af8b5a1ecc0de407f8fee1d8203ac4c3128a2504133406b966a272c59b8a271452288c4e78a21139a2fec1c5807f164a0bd44808b2f136a170459481b9124e237435589ef0bea2354576852112e2182c44c82b5035e1e1413782370e9e2cb4133849302de01ac17c849e80d72cac334820d16622cb45958b2902de124c13989010b7e1ea406783710fd22c9c0358074841b08343ae86870da21fa203ac6d1165a05bc249827316622404334868705fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c39188270a02225c4ad889d113e119c2608af903e61cdc07583211daa3ba4505839f10a2057c7988a7b09da2b1c44240eb81d613da1eac00b03d613c42a68b3683d7002c2da8a15119e234c3e38f311de2186c5d98eb502ba357c2ce8d67031613c459b8b3113161d3c4d589c71bb22c9c59a86390662160c5428b2d081e39dc1ea83210dc61c8c2808ec91daa1cf43a687c31ec22bec7c688430df2209c2278a71085e225c4ad8f41113e18d40f5444f80162cd42788b37070a0dd21eac4f707aa16da207cb35057e0aba203cb37070a190c58a43fd818e1a3a1e2c3c5151d0fc6735804887ab365c6d0438186ae1b046db43799b5e36dc454837886e70a442418a9286b72cc41ae808d0f150c3e27b830e86af2a742b5834a861b36bc41e8b2c80db2cb46d7806d164d0126731804884db39ac40040d39b5e2cb47318ab3084a11dc462834b1cd501b67598e631d92365c6d08db70d0a39ac4008ed50eba01260248929118a2daa024ce631cfe24a418285a316d5011e290840e80172cd4005806d160a011c1c58ba506b60dca023c06d160a002c1c08b3500da2c142da800b0f5a26ac1508b31008e235422b8461129a0c34427887f10ea21f4425804911aa0e640ba826f00be19ac2a1855711b6214c41784af165a0284384849f0b32081453d816904be24641f7826d06521f542928a3b0fae27942438005044a089c5ce4049964e18cc1ab8b2d006e1e741f74047966a01b458285b513560a8425884ab001609bc3d6805f07aa2cd40368b050b6a26ac1508b31073205d4005826f0f5a017c335869b0bea1704186884f10ea21f44418aed0aae214c25783f1165a011c31f8236808f011c13687d51662104c1488825046e281c13d85d304ce150434089f90009011e598841305221e2c4e888250462137425080e5008e0324069842b00910f5659383d5109e0fec4b8846906be0d021eacb35073218cc4998a7113560a84598817504de017c241840907aa233c46985f507561f843318bb1147604ec59689f10c7e08dc0fa835f02fa05ec2f443d593560a84598848304de0c341ab87b3046d0e0659b8abd139617121adcadb166d075676e8edf07120d4c1a681d486832cc41488483104a2a4c1a0423796620a44412823109422a4c3ff421f96de1c920f5c1f316b1075e59387ed179101b6005823700162cd4036821f03ae07ac3054237966e2c0455e89cb15b62a220f5c5cf06c2209c4d58b35083a2c041ff83cb12be0b1416188b7112e0e0446a81eb06b62cb457287270ce608dc2ea826687030d5c596829286b72cd431c4293871e2c520ebc00b0f5a087c3bf850516022bec57f85cf00da2cd4137805f03ae259c149860b11aa209c4d58b2704de1eb41ba8a71112e0d6c3e18ae517621c9c3798673124a08dc0b885f504ce070c1c0825a83af2cd430583f3001626ac3d6821f0efe141403685b512ea075c59389e313ce1a5a0ebc37514e2173c41389ab03ae2cb418487cd12210e0636d84d686b72cd4596863886af209c57287270371056673b8eb51de2398c6cb8da11b6e1a1473588011cfe056418281031d162dac5a9831108950c264558b98843f2cd410f860a8527233c4698b270fda19ac21989b305be25642fa41d792fe26343e187cb101e1cb20d1c1a303ad09b628f8b25169a094e0be88c0843f002c2e78b3506ea29c410f88d5119e234c1298af1058a0b0c0f583ab0731094e46988cf0b6a2c9c2a1421f935616d44b683f283d7209c5d88a7b043e2cb20b0c5d51499039e0bf817b0d0101b62da8b350f5a2cc42b18985159a22f42f384070abe160433481eb126a24c4389822500da2bfc57d8b430c162cc445e89850b6a2cd41ba8a710ada296c4ff8875052501b645e864a8017002c5828b35082609bc3d6805f01ce16d430589ab104e0a84598829100da002c58285b5166a182c47789ab05422cc41488eb51cee017c13780e71de2104c7988f6102ba357c013848315a629a41cc8f8d02ea094c0ef869b164e352c45f83db0b12398c6ec82c11abe0cc46cb8bf316ee1ef42808f411d921a347358e7f1002058475e8929060a2dac74689651b5e21e43f34253960a16d459a860b13560a84598841305ba02c424182910f5a17d425c85fb12da0fec57682130b0e155c429882f08ae1184050880715ea1a82036cb3717ca094c56d862f14d6234416389db08a6146443f89730972113c3ec832f0942161c3838557156a1adc1fe8a65120e02c44fe809100da1a840228225115e05f43b28329097a1d9a005c26d0c0e335c005426d99b2002a0aeccd90c0e335a073cb050b6a2cd430589ab05422cc414884130a6e127c2178b2d0bf6100c42988d511a2233c4278b3712e2120c569835f0a860f5454989c48017357c2ce8d6703162cd420983810c0a09bc3d6805f0b6a182c1f9814912be0dd44ff82c508622cc4148890b166e120c56982dd0162002c59a8149058a26ac209895f104e256c0b8807714260fbc2368a350bd6295c17c826711a2157431c826c8017070c0058529039206341f7835b01ce20d41ab878c8017242c59b800b06621c146a483db164e16d44ff8eb516622cd416288271356225c3058ef11e8239dc2098f311ec2398c3d683f515a60b740ae88d507de253448f807915fe2bec3bf8b0112fe17746ec8d970f9a) (q (ReplayFast.packedGroup 6 0x15fc572849d0472080c3448afc83030e141c780371629037e0a18515062d009659a8bb3004a2c9c42187ab14c219ac28184c716622c8c02f81591356209c0ae8aab036e2c94134860b09ea219c3e684fb03020c8c46a84910ace0bcc29f85d9080a02a406f841109310bce538817908b6217c1ea41b7804a2c9c33587ab0a0605745558827166205642e1860b09ea1f3446a851903721fb42ff860e830310cc5ff8087103500962638b311646017c42189ab104e00940c0851f02f22c9404385d906ea0e6c07f80a9072d00961c285cf104e05642638b311646017c3e684fb091e1244012815d104e26ac42185210a322aac3f082630cc60dd45388179092e2eb40d1845111aa15d40768925036e1a8a012cb2504d20dd421582f309ea075c47d89c311aa009410a44c7965a131c59387ab0cd61bcc28184ce898f131c4218a71165a1b7459885cf13560ccc413815d176205e40b886750ce623e4228820304e6182c1e6c4f5079a0fba267cb2d1356209c0ae8ae50bea098c2be8922898f0dd41c244bd9b5a2dac6af86be8933270c10a449794e227cc184440f8fca180c2764365881e1302101c5f506c907fe0ff820305dd11de2eb85c3165a1f4c3e4857f15ca131c414898912fa078653681e088db22f44ee40078f4e1f0c3a180068667210c268846d06650b6651282d888db275441044699b2e0cda210c5c911b10cce36e8abd16020cca203c13902821b3a1e3c05f14e20bba1c6c5cf005503362e7802b819a2ecc01543658842098a174cb9106950b5e1b28ebc84672cb45728804844321ec19c41c380be05c40e141e383c60882031cae500c60b620bcca710866225a0aec8cf09d100ae066800b0f5a16d40158b05036605e44238aab0d2100ae066898b0b6a00ac4698a6280c719d4299402b819a2cd42da8b3100161eb4148841302ba209c50a89ab05d20f1c59b88d50b7e2cb41578483110e1e5416b82c51526018c11d88050cce08cc128802b0faa0e32200c6eb166d0f1e59a85b502ba28541bcc8d50c71087e6d7821e86bf19cc3a042938d82244c5b7425b8296051211ac59d00fe018445f8b271a921b044814219878e100207ec8a915b100b6028802c819b002c0668b370dd61eb427940cd8b6a002c3d680cd04322c143f7869102ea1b9c07e864a843303342da8985135622f448f82ae819b002c0668b2d04322c1432e40d5895a2af406a421980162cd40668b2d0dba2cc44d5882715ca214c402823b043208d4133841304a1095643f884b07562ec2128c38504460fcc4af895a846b2b3c11a8b27083a08ce572882713560e1411183f312be1ff4452845b04660eaa11ac17515ca209c4d5869b04aa2bb42fa845b046a29c4475867a8433033459687ad00161b7433341cb969a208a066c5b500161eb44d580cd160a1fbc34881750dce17d40e540cd819a2cc459a82af109e0b1448581d7870a0a4a0e5c6e915da16b20acc6eb16020862066c5b500161eb459381d71a92357c00585b5164e3d846ec882713562cc459a87ad00be05640ba869b0bea0abc42782c5123e242c2d680cd0396162c45b826914e2101a0e5c84f166a26ac593869b02ea17d416182c50f522cc42d68b9507ea209c3d681cb12be0e120e5c1cb070903367c682c3058a1ea415f8b95109e26946b38b3107ea209c4d58eb51cc63d04798838515a6257c3e688b7112e22ac22d8d970a2622244628a57169605345b98a351b5e29e443781e916ee1a843de85e10a0203320ebc9ab160a1fbc34881750d361ba42fa8aed09dd072e15f884f0bea1f3453d81cb08b607a42ab86a082b3357c00585b51bb2209c4d58b31166a1eb4267860f0b7e1b7437386e91b5e2bb415782c5172a0afc0ac850503ae0c9446a80ff0f9a257c53d81cb08b6078c12d41d78f5a16d459a800b099e2cc431c41cb8bea1f841844159857e2e541628f8d1a9226946b38f610fc62cc459383f5104e26ac75a8e631e823cc41c284f50f9a2c5456988d511560ae44ba8d9714e2053445b889708b61c142898889118a295c26a8a7916e628d45bb81e30f7a1a5428085e3019b056466086bc81870184315862c80c32dbc1bc405b8dd2236a005c05f04de002c36e8b2d166a127c005805b0dd21b9c48787790365016e02d800b0eee1de437486e71771016e59a800b0dd62cdc36e87770ef21ba4373826f00be2bb44d5896f129a0d7c02d80c316621bac59b85bf070a13d442284ab07f60182061cb2d0c7e11b202dc00b0eea1eb459a86e70dd22bb43bc89ab0c3a17d40a184130a42233c3bb896f12fe26341af86eb166e253436e8b31165a16fc137805f164e0fd40eb869504a2089c2e9825f00b611b427a89e307f6030c48d40b7904e3b7c1c48651122a072c52381c308f22db2030c34108d1016e1af8b31166e0e14241829109ea0dcc068882508da2b4c2fb805b07f6033403080b684bf097c590446d9662120c11b40eb9b6e0d5a005c00b01d62c14387444f8e522c9a1eacb270cca134c27186810da214dc2348a710fe107ae2da815d960214ea075c15d0b3a357c6b3818b06623b240058ef109e21be44d5884317662cc475a85b5142a262c3a789c715f637640f583d501d5103e563807481d739dc59a8f611f1a2cdc30d88fb070a105431c84f50f2a101435d8b2d0b061b8c5428a711e82) (ReplayFast.packedGroup 6 0x2e1c1c48ee481b32c8c020835d1de23b5c39e811b166a173c413841d13563d84505838507e60a44128839f09021014583827d02f23b9418d8388800b2cb403d80070b7e04443ed86f311f22b3433587ab0c62122c49686b515da098c3a481430a3a1bd432a87d514b6297c401881d0ab2036457f887b0352252c00240d58de611ac4e5828915ba03544af851d162504ce07f889882232cd42e787db0de6107433587ab0b7e24b435a82630fda14741c2895f0e2a199a03dce77000e33646618b230dca11ec0c587f70b062a1403d84f7026605d430d817b1d6a0c843f18705074a05cc2538b27117e352c596862b1b5a2c944198f611de20ccc7c68d5f022239b473f83051d7a3b5c08d873d14160e7c2e7848104fa0bc46cb8dd9066d05ee0038133176605d673b8cd919862c8c372847b03161fdc2c18a8500f613dc3f18705074a05cc59388bf1a962cb43158dad164a20cc7b085bf1cc6173c7358e7f0986365c6ec81591abe2de436289291f1a3afc40b8ed70e7a05ec6cb8b2d0c5636b47b08acd0c5218c44848ee916fe1d6c77283dd073e05d20bdc2f102360f741cf817589023bc413e41339cee001c66c8cc316461b9423d818b0fee160c542807b09ee1f8c38283a502e6092c099861b094e2cd459388bf1a962cb43158dad164a20cc7b08ef106662ecc7c68eb50642357c0888e6d1cfe0c1475e8ed702361cf4505839f0b9e12042b781ad04fa0e9c7728ec91da104ce73b8cd919862c8c372847b03161fdc2c18a8500f613dc3f18705074a05cc59a8b27117e352c596862b1b5a2c944198e630082107425985cf096e39ac0d389c91cfe130c0e78b7112ca0c1440b83a702b2357c39c8f8d02222cfc7788ebf1dae3ba47b08b3514160e7c24d838507663ad406583748263262430141119b2e176a076c5710aa62fb206dc0410d520a4406d40d79abe330c59186bd16f22dac09983f716cd01b645a8798808f04c45914025827a04dc328401d959a3a2c00e82cf0cf100764b2801d1d162a6c16885610e8e0692003c0470a3e011c0bf817b01da2c8c592806d19861b94591847b19b2062c3fb8b25008e05fc6b9813702722dfc0768025001a398c6ec8b351ec2068c5a6841d1cee1aec3918d5f17d22dbc57b8b771566129c06b80470a3a03b43ed8b35083a1aec0bf817d000e0fb413187eb0cea22f457289ab176209545378a6d01ba24d450e40d7965a087c7358e7f060a205c08880871d663af476b8ef10e7a3b2406b81591f1a1d72088cb35083a03fc578895f022101b659387ab0cd6039c2c68b35083e05d434d8b4d0fb6098c13a80ff07fe257c0884047966a0e1407680250fb601b42908aab04322c8c45e8243164e1eac29180470fc21fb432d843f0a0e17fc3334243965a22f45da85210b861f6c59a8041083a2bc41e586bb12be23c44a78b01167a148c41380470faa1f8417a8bad08ea29441d882e080db2cd41c28b23004a0034731821919b22c944198cc30dca11ec0c582431a921b2411a87bd1b5e1b046db8b270cd61eac0ac8f8d01da1ae431487db1cee3d842e7837514e209643f68d5f01be19f47788dd91cc62acc59388271d9236bc59683571cd6130c73f87370d8e205c76a8ee914160e7c03687cd13da189a12ccacd0dd2156c3844243966a0e1401280ed043226ac5968b35083a209c45e8b2504d2017c57883cb080a159c0bc87850c7e096c161841d1646010459284390152027c04485110b261064170828c843303b44aa85cf0dba2cd40768acd004a1f6c10c8b270f5619ac37988f9117a0fb44d587ed0486037c1c5867d08260ffc52d8a5f123e2ee44bd8aff10f6167a10cc0ed0b9e2cd41b0841d117a2b9441389ab107e1f5410c884f04860e2c4af8bb10ce6116a121c82715ca20fc3ea8b130a6621e43398758847b1c5c389418196de357c35f40ed81da2cc45918181166a147c59281cb047a2cd40e5841d15e2257c088423d964e1eac33580e7083e0ffc4af811083472cd41b08433057e2c9c3d5866b08aa039a0c0cb35165a03b40bf817b16622c8c0c08b2d01da2cc428f8b250479060659387ab0cd61bcc073858d083e05d428f8b25169a060407f801315ca26ac41385f5109106061ff895f0223209c45b40ed804a060459387ab166a2cc4591805f02b226ac41381a30e22044459a81a301da0e12088cb25169a09a40e587cd072e23541f787f9037209dc15c8169136e028453d83090222070c4e680df05e623e4427891f0be205e422d825904861434227899d02ea09c21cbcb31166a18e2179cb3507fe104a076c52102b22cd45988711104e26ac3e680ed11aa125c1ba40ed966226ac1ba8a7101d9068e59a8385164606045938b2d0de6068c5928b35169a2cc41798b2d15ca1b7441389ab02b20e5c46a83ef037217cc15c857d14e22bb422d872704650e5e59a84f485e724e459a41a3965a1b742e185210f9206da076c82702b2173c59a83750f9a03b427d89f3092e068c17a88cf0bea1f5455586630aea26fc3514181804a2cc4591835d05e62cd40ac818085e72cc459682f3166a0d8420e81fb0a422ed43ea823885e72c9411ecb23166a2d342e7841d02b20e141e6895f137908e659687c9049e1b744138ae50afe1f4c5c28683127608f410c884f11e2215457d81e0843308641ff41b78bea))) (q (q (ReplayFast.packedGroup 6 0x193401884210fc23d046ec8f610cd61eac41389ab1cee3e3473186611de22b3445e86290fb608f410c82e30ace098c3f68b2d1b5e330c5928cd90cb219c46af804f0dca11ec5f4883302e2036411a80eb0f7a2acc7358e7f098602fc75984250e723b2476a8ee914160f7c0ab827d1dca3b4475e86c7060a25940e381c0817f23fc38440319e8202fc425884f1e82056459b8309174a24044d588bd07ce2cb42058b25169a00c46a4825b0496051c34d87ed0e3e09d43cf8808828f398c3308dd907ce056448088bd0c96330c372884b0816336423d818b0fee1d845bb87bd1d66140473b8ab3164a20cc3d58b2d1b5e18a45668f610cd63e34778868f11f225844e786590ce2357c3458b7f01d60c8473587391cfe0c1475e8ed71dd2282c1ef815704fa3b947648ed0806339dc7318159061237641f38901117a192c66186e51096102c66c847b03161fdc3b08b77156619843de8b2510661eac5968daf0c523d047c683a30d8236dc1ab8e6b1cfe130c0188eb301a61ce415981190fd902fe05f8ae50de62bb42be88dc817f213c4258411169a2cc41ae8159166e0c24480864d174a12ac25887ab104e26ac596804f010e012c6a4804112660cd41b48763049629c4215828504ee05a40f28145028e17d40c882ff00be014c4478265062a02445d380bf015b0d5424a404b9662056459b8b2d1b5e0d7475a83091bb224047b089ab1cee3e3473186611de2269420982310522012c0c48cd9053a041476487f70ec22ddc3de85011b2e0c34735826d00923b5475e873d02363b4450583df02ae09f477282f11dba3b7c4fb83a70192252454d80ad159214f20c4c9010c9a170c1de88d3031220aa208c159166e0c24480864d13562c942e182b7077a2cb4469882b0313128c598835d174a104c3c5848304620a441d8804b08c20fbc19d818901d20324482425b83ca096a159ceb30c96330c4258dd91ec219ac3d58e631de21a3c47c89cf0cb219c46af82b31d7a3b5c7748a0b07be055c13e8ee51d923b42018ce630cc2056459b83091bb20f9c48088bd0c96330c372884b0816336423d818b0fee1d845bb87bd1cee2acc5968b2510660e8c6d786c11b6e0d5c73584c31cfe2d345668f610cd61eac1ae8087013200c408c87ec8063056459b8901165a22f43258cc31b5e18a4425884f1bb22e9473b8f8d1cc63bc434785cd11f209dc4e786590ce2357c1f7826105661efc40b87391d923b547748a0b07be055c13e8ee51da23afc2098031162e365c3c3440b8c9a170c2de83bc8613056459b85cf06110fde2aa88c50f0d0ad659285c305690f9e37985f887b72cdc0e5837486130c2441389ab02b22cdc1ed884f101a0dd41c243db82b22cdc1574245964a09142cd85750aa10f5659287c507ce097c51e43798b6a1c3c5d98a15160a0de459843d1960a16521d4c02b07510f365968dad0c561c0a0d6ce7719b22c940d6855487630a442e3439b911e2fbc44940098f9629bc0044397881610ac20243618f3a091a18cc62d0c56240a172c69d05c90c2601580fc86031e1426242fd8fda199a17ac4670c75084659b87a904c211c40b4848d04221d2c2cf423d8cd61b7432687ab159a1f6c37988f9077a1fcc2ad823d06010bce592883319b22fa405342b78dba0bca10cc5b5056e086432542f38f922242168cb050d750b3e427863285733a2c4d88319059a0f4214eccd91abe0f6a098cafb02610a2620d829c84e326c418c86ca84bb365c58d42598dba1f243d042559202210c1714251819a03f2125c08706ba10e45338260848f10e420442439abe00fa10dccd9164a050c092830481d71b946b380d90d7e0a4c0754125824a17920bfc17f043508e62da83bd0fda21341724219918e0ef20d6cb3f02722b244b241a98e1612fa0a3c26101fe051c0a241a5935225f44b841a38f8210dc40b417f99de18f467640d79cee2cfc06b801910d505f673b84f7022105ee593835d01b505d666183710d7a2dbc2db8b23165a18ac6d68b2519b220cc003836b04b9050e7368e7f084d05061d083368273371417e8dc28043008400f8aa2826704dc09c8b7e803304fc0a08b7e802f005c00c8aa2816f1e9409c80b682230c841d0826c81fb001459b8abd0dd62c044688462800f03f47364005800e00140f281e70df503665c98370800b181400280070b7e147c29080d9164e2cb43e485c30de606da06cc005176a148428f81fb0faa2cd420e8238800b001c00281e503ce1bea06accc31646357c5f440a5966a2d340994005966a001415f82ae80f726ac379882715ca17d4491857d048d0016002807b0cd61eac73b8cc30dca3364591847b03161fdc2c187e30e0a2a141d28b2d0c5636b4592883301aa352436486c11b6e173c379815915ca3e347648d9701b2210c28180a50bea22e413140d99d6a398c3de85011de2398c75a8f610d8a2e8c1368e6b1daa1cf46ec8ad900923af408d8ed114160e7c240827d1dca0bc476e8edf13ee2cfc4a48a9a81ab2c8c0028b31164a2cd475a807b19861b9466c847b03161fdc2c187e30e0a001c54283a5165a18ac6d6805f117e10742e780d51b2e3e346d08d5f1b6e2fa45b58ba302e614046ec8ad91cda09744008ebd1d923b4406c8ef11dae1cf408d8b350b9e209c20e804113563d8450588fb04a20e7c24082d304fa) (ReplayFast.packedGroup 6 0x1ce46d683c907be15ca04cc8f90bf5012e2178b2d02de09a454582c308721ea421a40358b8617ea016c8bd00262c9c20e89ab02b22cdc01a86dd07da00b40098035164e107441389ab02b22cdc5828251009626ac5938b0517962b9436e88bd083a209c4e786750fd6198c5d88a370ee229b44088a43123e110c3a186b4809717e4446895f070900b601686750fd6198c5d88a7114da29bc3f4884f060e269c2b3876f13062e6a01ac7db117a004c59389ab02b22cdc596803501322d3406f8b2d006a012c7598e630cc2004c6a589a5117a192c66183710fee1d8459381591bb22ddc3de85011b5e3d0431488bf1cee3e347788d5f0d7a087c735826d1cfe1ce407189cf0dce09dc009803501322d345938b2d02b22cdc02588bd0c962b3402089ab0b8623c44b98a730f061e1414a80bd0c1601c41008a4b0f3e29c40548bad011203da071c21b1d7a3b5c7748a0b07be036413e8f6102ad037e016897711f209d446c884f14e61e7a06ccee51d923b4204cc8bd164e107441389ab02b22cdc59285c30bae148c4788bc112e629cc37389cf12f6260c04c8ba50bf61e4453884ed147207741d98b19096502660ac8b37055d012e45e8013164e056459b804b164a23c4204408387f20f2a025cb4d0396096c125403580262c9c0ac8b37160a094420e8827135600d45828159166e213c1574035911a257c1c24031969a092a009c9ab02b22cdc1848901002616fc37386e90dba2bb4596802d166200c401a8b31135605642e1894d070500d65928bab04d2028401a85cb129a0e0a01ac6dd165a1b9c3748aed104e26ac555866f145a285c44640319d923d040188cd90b3a056459b83091202004c37386e9005a2cc436e8b2d1ec216fc01a808710663ad46d78dd9174a39dc7c68e630cc23bc402581271abe359c0c587f70ec22ddc3de85011b2e020c01582388107330c07582f31cd609b44948ed51d7a1cf41b0811b1da23524505852707be0262025c03102b22cdc184890100261b9c374802d16621b745968f610b7e00d40438269169a20cc5768dd9174a1eac41389ab1f1a3bc455585f50fc219ec00085ad0c3a09840b481451d6a398c3308cd90b3a365c0a68cc308f603643b08b770f7a14046d78b2d1cee357c0e080eb17d20bcc04181911cd609b405f8d491daa3af4293873d13f2046c45d8a0b12ca012a034c42f051601a204cc15704fa0bc409a8017167d012e1ef831c8063004c36e8159061216fc37386e9166e2404016803515da209c4d585c3133206244a688cf0d3a14842dd889500862cc4596808706ba2e940188b31052100c64d6831b062200c201acaed166e240441389ab164a170c4cc8189129a233c34e85210b7622540218b3106ba2cb45d2835b052226b418d83110063038c1b9843901d20992016caed0a5e2ee2009c159166e0c246ec89011ec219ac41389ab1cee3e3473186611de21934018806b085e012c5988eb506ba00b43158ae50de60adc6af85f512ee2c9466c8833169a16746b3818b0fee037c21087b10c3a220413187df052a330c0008be905262bdc5bb87bd0a0204646d685b71cd609b405f8ebd1dae046c39e8a0b07be3b2429c8923115600d476880a104de004c402826105f22dfc133816b1b2e29b45378a2f00061b642c282f30d5a2b643a1813504ae09f404c83c901e206f417d40359de2012c75a8159166e0c246ec802d056e33642ce89011abe359c0c587f71356193437985f50cd600c42178b3106ba037c30e8cc3164a20cc5f4829315ee2ddc73181190b6e09b433087bd0a0236b473580bf1d7a3b5c39e811b14160f7c2108263000201ac41387b1052a1f7c4408b4d15ca18ac7b087ab1cee3e347648539124622ac76880a1002609840b585850052365c1798ad9026a09f41e482fb006a27ec04c890901e20a3c5bf8d490896054a0decd4902a504d61788ee5167e04cc1c44013966202340098325089a0cf208cc309005a24044d5864d0de617d4335803101be108403588270f622b943d589230e42167c4fd40df95ca2bb42be81b8805b012c598835d006201ac0ac8b37061224043268ba50cd61eac41389ab165a013c016803102b22cdc42788ed082500b62108189164a2d340438119119e17d446a83bd0fda09dc32c80c70b6a092c1308439145e0a1414d888d12b6017c0e180df023a00b40e9858c82332cb45a6804f02de10bc41389ab02321a6c32c8671145e28c417c411984c6000414f80a10cde28b4446805f05dd012e018806b06122404326866b104e22f43ed804b0f560462025c2630fda1964338804b02b22cdc1848ba5006210bc42784130805012e5178a3105f100c618489010c9a19ac3d58827006210843f0804b15ca1bcc2fa87b113ea27ec51b81b90e3a167a05fce771b2e0122025c159166e0c24480864d0062062466c859d164a2d3405f8b311d6a10843f08f411bb22e947b0866b104e26ac73b8f8d1cc619847788b2d1b5e021c0de80bf1662056459b8b2d06122404326803103122c940438b4d1e8204d413b824b0872352402541bd8bea098c3d8861d12da000466182610f5211ec76480d90fee1d845bb87bd0a02365c6d08db701aa0d5c0698e6b1daa012439e89fb01d23af404c811b1da2173450583a707be06f20c4c4210b8626640a3c8cf077902fe0ac83091202)) (q (ReplayFast.packedGroup 6 0x2360ac8b3680f7017421982de805f003c0098b270f5619ac28186f3099a17d447c89ab0c81007602e82cb005d005600780131086108459387ab0cd6140c2668aab0fda151459387ab0cd6004c0078843084213343f680f30a062aac53087e10dea098c3da82d911ae089c4d58827002a15e4098801d14de219444b401d904e210c4d584870fae14941948895049a223425284bf08ce283c51584d70e15005645080e71129003e580808d166a00745968b37070a2c145808b3700f600540078565075d01ee5808b3514362cc4196401d80f62c9c59a808d08662c0459b8bcb00261eac335850314c21b7400e87c90afe017457286f3102603240db407b966a023450d8b3108662c0459b8b05164a01ec5968bff010e0b24295407b964e1eac009866b0a0601ea064cb270a1220da05ecd49164e04cc36c807d167d02365808b37160a2bfc5e58b3500262c9c3d5866b14c204c44d58843017a023405e8013108626ac5808b37160a2bfc5e58b270f5619ac28181310dba1f242bf8ae50de60574413876d04a2080c17a835f09490236596815d104e02343f6877f11a615ec1288a6308ba185c42f86810456130456a8922817b004c5d98b31108626ac5808b37160a2cd459280bd0026210c4d58b0517962c9c3d5866b0a061b7457286f302ba209c0f785f50406098c07e8a630afa22542d2885d08a21dfc1af40bd965a209c128880d07b5023659387ab0cd6209c5d98b31108626ac5808b37160a2f2c1bf80fd112a2174193863880fb2c944198cd91b2e176a035c36b0285004e0098b3480d32cb40b7870c80972cc41ae82c3083a010421c80a9009602344c8404b80822cc41ae87b907de0234359807d05c203241a140359cee398c1fb402d8e2e1c64491401d964a26bc15a82b7000b0e340024013802610cc0ac8b37003a2e943bd401d8c0a004e0ac8b37104e004c593801d166200b41c88035008e012c05e8069010602640098b2702b22cdc016804b169a0074598824b02da02c40f281630082107400a808704d2124c0b782d10722011c05e80690dba10bc035835d104e26ac30980930b0a017c0e7818d112a2dc429689ad052a20c45248091013a2534376821081333ad459b8dd91a96269466c81050fee2c9c20e82d1053a22fc5b78af716ee398c2db826d1b5a18046af86610f7a14043158833166239dc7c68ef11ec2026406385b50f72330c0ba8d9715460dac19b8ebd05e23b5c08d83dd0e7a0f7c764831c81332c9c217841d166e2a2c1688391008e12ac2588b3106ba26ac4a6809902d616141a040999356253421c809880d32d341c8804706ba010441389ab165a092c0f28163165a124c0b78269174e184c034805f135a164c44a40bd80962d340ac8b3700262c9c016841d085e0074598827707de2a2c21c835a81332cdc1ad404b82b22cdc0098b27005a0e44023841d05a210bc00e8b3113562c942e18999129a012c59285c300262c9c20e8159166e00b41688391008e26ac4a6842f003a09dc59b841d151610e41ad404b8bea09cc2908a8b056a0b0c59687a90705011e4278632806b05645528b36805b00745988013104e05647c68b371e8200b401a8ae5008e012c04c89ab109a2bb42fa857d124502660418099164e2d34125838e81333d8475a8dd91a96269416087f7164e22fc480829d16de2bdc5bb8e630b6e09b46d686610f7a140466c8d5f0c563bc404c85b5198605d46cb85551d7a0bc476b811b04fa0f7439e83df02ad02665938901095612c4598835d083a01044d5894d0f2e0d041ad83fb0872161403b81aa8097056459b8013003a2cc40168035008e2d34593841d00960e12041c90106ba2c9c20e80411356170c1e88259133212dc0d385fd0bea024429088310f36225418889ac808f0d74593841d008226ac59282b50c22170c290802b000a17d448088f104b2011c3fa4035803a2cc40098b2702b22cdc5968035169a092c1c74035805a0074598835d00262c9c20e88271356056459b8b250b8600d4041884f0811020e4cc894d0bea148444a837301b5012e41389ab02b22cdc1288083007f257c4464035802600b400e8b31164e010441389ab02b22cdc5828afb04a200d44068375070900d659285c3083a209c4d5884f15da0da440888e50af6223c31b88b1115a0f52016c01d1662004c593841d02b22cdc13b802d169a0fbc1258b2d0cea2ec453887e908720d6a016c013164a170c016801d02b22cdc13b8b31135600d44278439129a0d6a01acb27081100c65008297063d00b600989cf0dce00745988b27083a209c4d58159166e2f2c57f8b0515f609440168ae50cea1fac15a8bb1146e1da43bf8a7114da1fa452381cb0476213c356861f112900b613b8b31166e2cb40188b2d1662010459b802d058a075a016c9cf083a209c1b4881116722eb4447824511620f540c9401d80262c9c20e89ab02b22cdc45e87db005a10bc1c880991356004c593841d117a00b42178159166e0e4401a8b25169a20cc66c8d4b134a0b443258cc306e21fdc3148041117e209c73b8f8d1cc6198477882770dce198c6af86bd16de2bdc45380c30f7a2acc025862b15ca1fac4998f610bf6213c3b78dd90ace00fc7358d970202007435a8e7f0986004447f88e9167e0c1427c8eb3125e1bdc28588171dae1c84775827d07ba) (ReplayFast.packedGroup 6 0x2ce087820c815f019429a408d8b620b9203dc4ab051101d60d78b2280db01943614067861e05f2032c3710d81018e66c8d49020a2c9c66186c90701016659687a5074e1d1423f4055964a047c0298214809f33642ce847b031636842db8e6b1cfe36b40818d5f05e5013627e806c80670ddc5b9402384de233200ec067101603d40328806802711744db8896801f2cb457282330f45001e59686dd0441001600780050026001c59284490a9a2cda002cb35000e2c942e1801d0026210c0d28b4511a6233c4d78131104e175c0028a71085e165c55587e10f2201342078b46800b004c00e8007164a2d1446788d30b86210c0d284c5004609bc16a8033009e008c5be8013003a001c5928b45000a09bc59285d7104e210c2e189af0262017c086824d08460bd417b863700b228b448b822b035100160df8013003a001c5928bd7001e2d142e1804f08922cdc011826f11aa09ac18081cf00b200142558340806701541d5803280b3210c59289af0eda175c41385c30262108c17a82f710e228bc16d84a48047004c00e8007164a003c5a288cf11a6170c0278843034a131402c8b25168a170c5eb8b3111aa112459b816f0722127c01484d90706008c0f3807480b30154019817100be0bba02acb250bae209c42185c3135e04c4019852115561f843c8891b15aa0132019cb25108626bc430845c800f2cd400980af001e013c134801d0026056459b8087000e015427f843300b22ffc26d82c914ba03fc1f7829904ca1064048870f1086100c0cc819501de03e41b1808c800f003c0278159166e021c00984cd04d226ac5d98843104e001c2e180c711f209dc031880d060605e4002863f023a228c1fd8039006609941f7826105060a0405c848313c1018e007804f02b22cdc6ec8063117e357c009801d0e1e330c3728d6716e6001c2e18be9043e133447c8277108610842e587e115563364063808700f63d045d98eb513563e3413488331de218242e883a7016e352c3f6865b0a620b7c0b8805f10b2161422e801501fe09840e6819d0336065c4518279080610143c0879b016602d425884ab13860d2424783e301f6122205bce770c361b9445f8d5f1ace2dcc43787230a0201fc5bb817d0e7236bc7b085e51cda29d475e8ed70236282c1ef815701b209f2057cbb316610236063896e800f004c007801d009e056459b808700c601ec7a08bb31d6a39dc30d8dd90e1e330c37288bf1abe359c5b9886f0e46140403f8b771b5e133442184211ec2209c4d58f8d04d23bc432080af043e05f406d8a71060605e44ad863f016e226c116808d000e032206dc00f009e056459b8dd9002600743878cc30dca22fc6af8d6716e6018c03f8b7717663ad42668843084202bc10f817d12de25f4043807b1e8239dc30d886f0e4614046d78f61104e26ac7c6826902623bc430485d101b60e9c02f808d096a093475e8a6f0b1e001c53a40db809e003c0098843003a25bc3c28159166e27a45d989ab0a7e036c00284b109560d0206dc86108b9032653a8ebc815f1af45f48d4b0fda0e5422f408d8e720232049c64d0759023676b811b14160f7c5d0815680f7209c2668843176626ac0ac8b3704d204c40b788c3085e1abc30983910126073c02f845d096a093444e8a6f142228bc23380750b9623e455586630f6a1a1c3b7877d002a167c3508ac703622d0a03ac84312de27a43c2838f09b2120c13080b501660f3c54982ba80c7209c00e8013108610844d58159166e1334007804f04d204c436e8ae500f601d42e180c70b9623e43f087eb0cea018c5198a030efa291c5388a09026e005402f8005078e047423c81ff03fa12c425581f70f3607340e485110692048c23e84a880eb004c098800f009e26ac421807b003a1084266882713d202340098843003a25bc3c2897d001e056459b86dd123a27a44d5864115ca209c098805f08ba12d412688a10b4a29bc2078b43158e1c2c03a80af16e2073c20a848311c62bca046c08d14e220343958bb107560b52046c159166e07fc0fc8471090501ee57286dd104e09a43578613039e017c5b8845d096a228444d85a514de28445178a090f860d92027c00f165a0af42a68b2d0dba007400989ab00f6004c00e870f19861b9400788bf1abe359c5b987f70b062ecc75a8b2d0666210c210861b1cee1b743158dad02623bc459a84cd15ca37642238b770e4614040278d4b0d7a2dbc2db817d000e29d475e8ed702361cf450583df00ba33642e181a50afe1f2412781e1105101ee59282b50a4211da02eccc30dca22fc6af8d6716e61fdc2c18b771d6a352c35e8b6f0b6e05f4596862b1b5a001c53a8ebd1dae046c5058f6110663e3430d802f05e209f41e4815705f63d0403884d91d6a0b4c76480390da60e9c3af404f8dba1bcc32687ed11f2117a017ccc31cee11a200ecb01166e2c1400e8b35002626ac4218827101a00ba021c5b71bb100be59a8375070900765808b37160a001200ac9ab108606ea007c08d164e003c00987ab0cd6140c26680c9001e2c9c3d580130cd6140c26680150d3617d447c89ab0c8100565938b35002a286c598802f165a021c5ff82c900ba003c3d580130cd6140c2668aab009e2984079867d07fa174c021801d01fe0fbc1308299083201ec33f85f511f22f3408a40c9964a170c5a288d30779)))) (q (q (ReplayFast.packedGroup 6 0x3d8459a88a3114200e42d5838910e6282c07c80ef0156039c2ef8f5915de3d0421c84d880df213c421840880970ec4025814b15d5014e37b874d020d00ee06385fa8007000c002805311a22cc458086eb0f9e0a441ae89ab166a19dc05b841300760efc53282c709421cfc048833b120e0cba01dc8d11602172401d40538006234458089ab108619dc026c42112da00ee05187d08047104c35b4003966e2cd4209800308660afc26e4003800a2cc459a80030076104c1d8804d166e0e14241869305220fd41ae85c30f5601bc582802311aa234c467823706b6036c41287ed05860fec130885b06ce05a40294023960a2cc41c284830d26104c4d785c311e2170449082370e7e2134555846108ae0fbc4488169004501be59b8b31070a104c56989af0b8618e40eb8b1507e623544a681e50ace2bec168840509f629c41d48ae7092a209c059895b05f20904455851903c6295c2868445133e26840f4843b0a2e0cac18b86a10f121a52029c26f005101364d78b37070a1eac59686dd0f920adc4778375029229c44278827156e256c0fd823300a61864341403b966a00ec026405391a6233c17e404d966e0e14219877a8077000c5988b3709062cd41c28395108600ec02688d50b8626bc19385c1104e014a026cc01031100ee59b8b3109062cb401d88d5104e116201dcb2d166e0adc3e486dd108626bc1c2890d009a29c41ba4003966e2cd41c2800308661dea009cf5901de01e2003c0f711c2177c07381090155000e5928b3516622cdc24189ab000609a400388d506460d741488b4d07de1ea40b480130122054c056833a8027336459a800516622cdc24189ab000e0d745928003010e0c8c03b83871a9204142ce8b4d1b2e05345f98da107de05a41c284130d260a440068e631d9209a40378f41104e39dc4198ef11d6a3cc439f8aa3109e1c8c00985010b2626b401d8b5710b60e9c19d873701ca1d3466186c90ea201b418c8ab3064221cc5058aef1eb203a403c80ab01ce3d842ef4079960a3d8408d4077966a2cdc5928b310006001c4d588d5104e210c2b38269169a21841f78169002501ce6ec824280a721840bc8374800f2c940018269166e2cc404389ab104e001459a83850906001c1ae841305221a4c41280db0426216c4278439007605a44d68593002501461b68116800f210c001800516622cdc2418b35070a2c9413480871356209c3d5835d07ea104c148882501b6216c08f805300760a44209838500a205a41c780131146218c432800680a310e420182ed114605e2003c07303b61a02001c06f1e8226ac4138e7719b216745928833166e001459a83851de22cc42418eb51e622cb46d68ae50c56014446a832506460d744918ec90afa000c4d58b31166e014446a8b35164a210c2b3898912fa210c5968ae51356209c46a89230afa00141c287ab082604d443088690d361a740bc88970cf617ec5378a6d143e1df400340039cc60e1c006841315d62d345698d4907de041413b80770fee2bb46cb85831b420f3407f8ab30a0201e4538895f0bf616147b08d5f160a12c425585b501c237646618003009e00d447e873710e63af436986f70e9a282c0c3875f15de1d5408940799696116a028cb25166e001459a83851662120c03c8051166e2cc407e8091024d03f675a8cd90b3a2c944198079160a1c3c66180330fee160c5968d5f17d21b341e6813102fa39dc223861b0e46140436e8f610c9a37643158dad00de3d044d58827000a3bc47988d9705e62b640a18ebd01f901461ae841305222bac412835b01b6084c42d83fb0872014c01d8077135a01440df4079966e001459a8b3100f213d2086c91302ed03f65968ae51d92047452785770e8e22ac36f85f480f32cc42418aeb00f203f2083ca0b021903f61ad86fa80df2c9459b8005166a0e145988483020e021c134816f092603f446a832306ba01bc46187a880df274c582806f02de09a44d5882710861904009856710ae26ac41388c30c26098402f827702ae12d2037c41305221a4c0a9815f00dd03f659a8005085e03f20afc03b038a26b20a9cb3101220cfc19d4107904e2cdc5988483165a054c46a835d020e057c048835505220cea0afc00516622cdc59a838506ba10bc592848302be26ac5988b3702a6235459a8b251086159c0b185c1108626ac41387ab000a04d443088690d36055c44b41638b9e2cda0afc41305221a4c03783c5007626b4028858482bb039c0554157944229220a9cb35085e001407ecb37070a2cc4241841315d60d6c5698403078210e403c84708007075400180fc826b120c1fa8aeb169a2e2c43641319b5a36dc596862b164a20cc66c8ba31b2e029a08ec0f31da21d3407a811c824f2cc41ae878a80670414489803282331d441908118823b1d445058b5c82370df42ef80e6823303bc43981190155043654c810c82331e4c07341159416043e75e8b5f021b3cc407b88e10bbe039c1be8109890a1d5407c83d91e8104064d185df1e6a238207fce770e460e843de40fd9dba3b7c1d38353069a074207dc3c90ea503e60af875281ef057c7a540f59dae3baa079ced50e7503c63f1870481df3e342f740e99f1a1b5a073cf8d0da9038e53887e881bf042459b40db86e62cc206cc7ab080d03261868b2a817323b459a40b7870a1aaa05acaa9165d) (q (ReplayFast.packedGroup 6 0x3d640048af8805b2c9c59686dd166a0e144d58003117a25dc18985670cea1dac427806f0672080438086ff0ad900560028ef11e62000c3148b350616003466c859d0072352c08287f70b06365c6d083cd01fe39dc5d98e6315662c9c45f8dad1b6e00ec6ec8b2d0dba2c1414e834b1cd6130c45e864b1986013c0d18071006a3d0403d882713562b947b0802d0e721d34764853900fa152c00a8f50805b2c145938415165a25dc2b38675109e038c51981df03b2235c01686b4808739dc6d684f91d7e008406b403b966a00141c28003061639dc5d98e6319b2167401c8d4b020a1fdc2c18d971b420f34559800d01fe3bc45928b27117e00d4596807b0c5626ac7b088330c523cc41f982af06ea010c06583a91cd60a441668cc3098639fc6ec84bd1d663a2c420830515b23af45a78b3f0e72014a01cc039117e33642ce8b251066000c45e80050076192c66180330fee160c5d98e631de22cd4209800d143639dc01a8f41165a01ec41389ab15ca20fc1f686dd1b5a0e147b086291e623b2403b84ab09623764040818116ee16dc6af80ff156639ac35f805d098639fc39c88730e9a282c577875501de02ac07385df1eb23d447a983e1149e144c1f283eb158a04cc0078eb316c5020606388811096024a01cccd90b3a2c944198003117a001401d864b198600cc3fb85831a9201941e6800d166a1b240988173143639dc27b8bb31cc639ac2618ef1006a3d04596807b104e26ac572883f0c5636b47b086291e623b244cb87370e9a00e46af81a310e6282c577875501de02ac07385df1eb23d447a9851307d602f475f800e80ef22f441389ab0a72286c57283f30ace23a447380d912be0be201dcb350826000c59688bd13560e1458283f30ace2c1450d8ae5104e26ac45e853911d2239c06c895f05f100d60018b2d00f622f441389ab15ca20fc3158dad166a00141c28f6119b2167459288330c523cc41ec842f00ee3bc45d9864b1cc6330c006830b082600cc73b803b0fee160c040800500062cd403b8ef11e6218a41c28bb30616003466c859d164a20cc45e864b198600cc3fb85831bb22ddc07f8e771cc62acc5968d5f0d7e1b340988e6b098636b402e87390e9a39fc1ec882713563d84764853910e6282c07c80ef0156039c2ef8f5901ee3cd44d18ed1006a011c30085670a9623a44738ebd01b22c42040cb271a9622fc26c878f0082011c36480651b2e12ac2588b510ace04c41e680a71bb213dc735817312522b6426181a30e721d340408ebd09f23acc3dc8a9a81032d3c50580f901de02ac07385df1eb203dc79a89a30572357c3ad407d9d9214e4439854b14163af407c8ed101de268c0558f3501ce03dc47085de80f70fb445e8abf0cee0eea01ace7719862cb43158dad164a20cc66c8d490d8e3afc6cb803480ef2c142e7406b8e5e1cc4491403b9356000c45e803a80bb398c7358e77156602fc0d1405984d209ec0b282f90eae2b9c102820701021ea404282870769013603487a9053e0984265814511ce23a40a7404b89061cfa01ccd491bb201cc6af806a8007000c59a80b7070a100200acebd001f03cc3a68ed101ea282c5778755023a03bc7a980ab14ae039c3d281008007000c59a84330ef5000e001800f002a2cc4593806f02cd005600785c31662000c593806f166a26ac59b8015071e00e44a6804b1662000c593806f001e2cd459b80150072120c4d585c3129a11bc258896f0f0a01ec413804d0b862cc40018b2700de21844b7404d88ba05e402f83410a7d012e1ad82468073000c59380151662001458281f0802b003c2eb8b3100062c9c0378b35082a209c4d58b2d03f61b743e4857f15ca03141198699005e26643e985210b2e0ad400a808312bd00be57d8b0512be1682007cb3100062c9c03789ab001e2c0446886770099003e0018d4b134a336408287f7164a00145988b2700de2cd420a8827135639dc45f8eb51e622cdc007838f010e3bc46ec82471d92186c1bc8d970d9236845f982e90b522ddc0be84f702e6129c079874d03e22c1403b88970872038a007c039166e3bc4596862b0006352c4d28cd9020a1fdc2c18dad000a2cc424180f1164a20cc5938b3500e210547b08827135639dc45f8eb515f62bfc58282d107e60ffc20283a902f2330c3648065099204c41d280ff02fa357c280807d1cda39fc2138ebd00962c14596862b0dba36b4798861b001e227c3e18dd903e600bc39c8b4f00a500e659b8ef1165a2b9436e80031a96269466c81050fee160c59a8b27166200142418b25106601c420a8f61104e26ac73b88bf1d6a3cc401c8ef1165a2b9436e80031a96269466c81050fee160c59a8b27164a001403888bf1d6a3cc43c7842f00b2376414e86e316ee2dbc07f85b70a0205f439c874d00ba2cd40018b270f1e2cb459281b30131017602e809880733d040488b3700062c9c20a89ab166200e42da81b312de25340bd878501b500e60028b31166e120c5928003164e01c420a80ad1d6a000c6a589a519b204143fb858301e22c944198cc300ca0f341d280ff0a021b24098817d1de22cb43158dad164e22fc0028f311146228401c8d5f0b5601f47368a751d7a3b2408e40ad80961022048ce8d08ba225c0bc802b1abe038c02c8cc30d9202bc0328131018637640be85af0e721d3402e804a80ef) (ReplayFast.packedGroup 6 0x3bc44cc816708da3d0401a850102fa3b2459e873710e6144c3a680128013088c45e8008802b2cdc5808bc6801f00044d785c3000622f40078b050b82212c4268aab0815003e0028b35070a0fcc0018001001e286c73b89af0b8618a445e8f31001a104c4138d5f1de226640b38bb313fe11b47b082af1cc6330c16182c50dca1ea401a8ec9167a255401c80151b5e05dc6a4807f0f1e257c7a08dd912b62ddc28980ff1566140439b874d0ea203bc03c8f5915de282c439817d0642008400b8b1704b9005677880051e623b240018629117a00044d78b35070a003c1f9816708da0abc16282c30f5200d450d800d0b8627fc66183710dca255403f8d5f0d7a00e403080ff0a021cdc3a68daf16de36dc73b8bb31ec2365c5b58dd91cc63cc406980c910e639ac5058929021d003e45e8a1b165a0adc004c38507e62cb42bf87c90dba26bc209899915fe00bc3ee4001800622f4007882713563d8466c859d164a20cc59a8003117a00140048001164e352c45f838f020a37647788bb30fee398c006830b169a092c6cb8eb317e636845bb80ff0a0200545828a190c96330c36482e91cd605f473b8e7f19b218a47988ec90e6e1d344398a0b000e3cd44d18ed11d7a275c0814015964e0e3c20a8385164a0fcc4af84050416223404d80c1013e017c14684e70a21003e59b8b01178d000659a801f005a2c145928b4d0012000c01d8001109e212c426896114e62aac04982750f3d00060028b3500122c945a680031766007c1c780410076261c0218ef11e62286c006802d1bb2005466c859d106622f4582864b198600cc03f8b7701fe092c75985010c523b2439b874d1b5e365c6d08db71cee398c5598a1913563d8415688810b960074555800104c201a40448f41009204dc09f8937045a125454e84291cd605f40b28e7f15460c14007401d964a26ac00188bd005a2c144408005166a00245a68bb3003e0e3c020803b130e010c4c18ef11e62286c0068dd9002a33642ce88330c96330c019807f16ee03fc1258eb30a0218a476487370e9a36bc6cb8da11b6e39dc7318ab31432104c3d58385104e3d8400e882715ce125449a88e911ce07b4158865708b61ac45378a6d11ae0894220401d803a261c1c78385104e18a445e8f31058610e4026809f01123d04214880702ca2a8c19088731416001c5778f350eaa268c0778ed101563af407383050bbe39fc7ac8e6b149e0f4c54e401d803a0804071862502f2256c02c859104c9003e75e811d001e3d42024ca9b149e0462021c1e70b661ea201dcec9002a36bc592883319b2000c45e8005005a2c143258cc30066365c6d08db7166a286c0068dd90b3a01fc5bb80ff176600245a6801f071e092c7598501008239dc7318ab3096212ac50c8ef108261eac1c2882713563d8479889770626159c373865f018e213c02386b50402038c7a0842b00762c945a6838f04960104258841304d20e140f387a9089a11843cf827f07ae292c1dc8a6901760a8c0cf8359054a0a9c59d809706de014404a403b80762cd42158b25001209a441389ab000622f4573883b091e015405089c30a1e017c0da839b041e085c18882e6807700ec04e809f09961e7c49b88091536293c1ac8321023a185475e8a9d01aa0fc201dcb2504d2201c102821d036a2d2200fc0051de23cc40018629166a286c006802d1bb2005466c859d164a20cc45e8b050c96330c019807f16ee03fc73b8bb31cc62acc0048daf00c639ac2618d490d92365c02481a30e721d3450c8b4d08261eac1348385104e26ac7b08ec910e6282c0038f3513463b4475e8eb309060d74148808715a60b741fa8693003e3acc2a588f311ea24fc4bb401f892a132c00f842d11fe195c2df8471040a05a41f7401f870a25dc2b38277109e0fbc0aa804b0502056c00f83c305520a8a003cf31000d00b659a8b25169a104c0018a1b00120e1441389ab117a0fcc15782c30f52010c440896d0146219c0168d49071e257c1ba839700760292016c0051de23cc459a8b25001200541c283f3000622f44d5804312da028c76486290ace2d3415782c30f5200d450d800d106633644c28cc300661b2411a80ff0a021cdc3a68039176639dc7b08d97005900e645e864700722b8406e404380122cd45928b4d055e0b0c3d4838507e6104c0018a1b104e26ac5808867008635241c7895f06ea0e5c05280a90075010e0028ef11e622cd45928009002a2c0476480030c52286c006883319b226ac45e838507e6159c4c28cc300661b2411a80ff169a0abc16187a9006a140439b874d15fe00e45d98e771ec2365c016403b911a10c404f805f0a22048409189c30cda0922009ca0b0ea22bbc0094039930625ec45e86470a922b5406e40359d66152c24a84fa805b36bc0328db71cc63cc46ec807301a639ac4398049022900560018015117a2c1436e80091356209c016897715ca1eac29c81b911d2239c39086a6805b1a6c0358732802b000c59a8413070a01da004ccd90b3a00e46a581050fee160c59388bf006a3d040018b2d00f622f44d58ae50c5636b40028f61164a20cc3148f31001a0c2c73b8ef11766365c7318da1079a36dc07f8ab300762c14325829d1bb2330c053834b009e2b6473581a309861ce43a680150f4e1ebc016897b00862d3c5058aef0eaa03bc05580e70bbe))) (q (q (ReplayFast.packedGroup 6 0x29ec09d88cb15c216e40278013005e282c1cf875100a201ac0738053170600c400489f119b207d43c88814800b2c8c008822f008626ac59a82a11d6a271c7318cc11abe012c0018d9717e637646d78839002a005c73b8b77156601342b4800d165222fc7788ba5096212ac01380731a961af401a821f1196013c009802f14160e7c0078011166a37640218b23045e26ac1508eb51982357c001800d165222fc0398d4b0d7a087c73b89c71cc6232c778896f12fe26342e088cf0ad22cbc3d68027083a209c2eb801b001a2cd4594841d008626ac4138273016629b4071858f05862b640028f410c26042c14f40059d92001200dc049068e1f84555827703ba1a443c88607111a0934071825f087201a448d400f801e06b401880fb00a201ac073805317063d041c7863300d210e200ccb2300222cbc3d686dd0556128c11789ab054225344b787850f15005e5978b23164a016c0218011166a2cbc59285d7165200b42b4800d16461eb4117841d104e005c427884b109a2bb407180b9068e1f845558bad005607743c8839b147604ec4bc880f030613aa00bc0431cee2c8c4d58011045e2cd44e38e631bb233046af804b0006365c5f98b7715662c942ca800d165222fc00e821f119601341508eb512ba335c0198015009e12c42558daf003e004c0178ef114160e7c5d2802700e627ac6a5805f006203ec028806b01ce014c5c18f41071e18cc0318382802300640068b35165210740218017002100660238b2e802f01b459740119356209c59a838507e600fa006c00d164616d4597400d965e2c8c038801700e208bc5938b29165e2c8c3dd80431356209c59a801b1d6a01c41178b27165233046a48d5f0d7a376459786e506e21fdc0788b230f76010c4d58e77166a0fd401380411de2398c26a8073109e212c426845f077a2aac34d806f11a6214c25787f3164a336401c871f165a36bc03f8019001a2ca459a842f02de124c5d2822f165e2c8c3dd884f1096213455583bd141a155c00888db093e00a40508b2500ae2eac14f820708c2023c445400d8016232c5bb8f411566019c20982910942013c07182eb001a207c289838900b23b2402a401b966e0dec56d88d102b21bac2a381eb058e0e2c03286530e3e13cc00d8557095e123455c8413052204bc00584030b0e0edc0228a07007629c42178129016208a44bf839b001a0bac32288b3116219240f184bb082e0d3a039c22f165e26ac59185c1084201cc46787ed001602d2039c22f165e26ac59185c1084202340a34071965e011c5948b2f00da010c59a838513560fcc209882712be2232023cb35166e2c04375804680db2c8c2e7802a805b04fc09b813d164616d4016800b16462c944d7839c80872cd45948433008601b45d2877a80df1a745918aab11b61fb2036c06d00862cd41c2406d96522cd415f881880872cbc59b86eb15b62a0c594838b11dd001e3a680430dee001a002ce6305ae00bc7688a0b073e1d44028800500d500065978001165101ae1be822f0155018e0f38438804b2cdc1c2829107060f0c13f87a8800b039c0298b83134600940024061966e2324031867700c1019633b845280c72cdc4648bc480c31bc43e840219356209c5d885ed12b5006639187bd004200642258060801b26ac4138b2312b600342ab8aec807333646af8cc11a921af45938b2900722caa007ccd91b2e2cac660800f1645017e6d78b2d1b2e2cac6608b23164a335c4ae800880272d8c1388012802b2ddc00a405d966a0c4c3e78785070d015676880f514160e7c4d180fb1706015201dcb01164616d41898075095900560be803b0029012e001833080873b24025802f1da21192008c5b50aae234c5f6400d84a6223c0c1800c801f00440078042807336bc5968cc100062c8c10f803901d501666608013024a2d8a009ce770025001673b800480ab014c02a815c809f3b2402740038dca000c59440559eb203a2029cf59171901467b080ee809f1cd4079404b860a3afa019c0331abe1afc366804b165101365bb85a901fd012e5c8891300d901262fa89ab15da25b2023c99b058e0522004ce770bca1dcc004404382fe2b62019c03316510106582870e806b2ca46af803480772b2454e403989c22314311401b965e169c00d401f9abe2ca45918b2512ba007a01ac8bf0c41006e59b84e50c9e23dc06789d901bd003e66c8b250036003a018c6f70df900be5cf80f4805b2c944d7882c803f330466b801d014d001e4808f311ec2001c7788a98803b33040c78b22802f2c145f040159cee2ddc559811106422a7409c89648027050c75e400f82560042006c1850879002673b8141072500164d1818713ee2d943694003821a0dc2000c003117a00540018001135e170c59a8629117a00147988385001e2c9c6a58415134a002458282550b8211cc25584b1004e0a84731884f10962134037804712f6260c6ec8ef119860034020860d1ec22aac7598f4106e2365c5a88e770f22357c2eb87f717e62be435e8b770d1a03fc735817d0a0239fc39c874d0ea203bc05580e70bbe3d645778a0b169e3af401883048013001459a838507e6003c6a589a5164e105445f8001135e000c31488bd1e6200341118d97029a209c4af8d5f0582108c4ad8bf31b42033466186bd1722030c07f80091bb20ba47b0878f1222) (ReplayFast.packedGroup 4 0x77435e80351476087c11f83e914ae232c43589650f4a013c0098ad9167e001a005cb2d15ca214c32e854f001600243db888d0cea077c42780b91465003e59b806106f62b6c4688677058e14ec1c589d91396276c03284b90dde12bc4e8865305221f3c011803d12c62ad45328b2f0732068426f87ad0bf62ca434f840d12fe1a4453886a5120e002c175835080132cd420e82dd0296120c1488b2313560a844e38a7101c617ec427843911aa25bc22e80d10f0a022c46f885b068900165948011166a2cbc591822f000a2cb432e800b0086214c5d2800d1356209c0048011045e2cd45918b2f000a2cb432e800d083a29b4071884f12de00644c6897f14f9002644682cf104e2c8c49580210fc20582002c00d166a2ca45918011045e010c4d582a1138e2cbc3d68ba5083a209c002812d11a603b437488d90e3e17ec348884f14e2002c1cd838f006e08c41f780db0dc100160068b3516520044117841d104e2c8c002865d0e36006442780e301721caa002c0431cee2c8c4d58011045e2cd44e38e631bb233046af804b0006365c5f98b77156601342b4800d165222fc1508eb5165e1eb477884b10956009c20e88271b5e20e400a8005109e212c4268aed01c602e41de87e11556198c5d68f410056352c1cc839b0d7a00d40ee821f1476)) (q (ReplayFast.packedGroup 3 0x10c4d58827165200140058b35001a10740088ba5000a2b4c5948027045e26ac001842f000e213c162894d0049001e0068b3500222e944994003800a003459a8b2900222cbc5d2822f008626ac4138b2300560024495888d04122aac42783990006120c1488b23045e26ac59a82a1138e2cbc5d2841d025a09d4469805d0e3e0c8c10940038092077c0ee800315ca28ca001cb23002208bc02189ab166a0a8475a89c71cc633046af804b00062e9400680051b2e2fcc6ec8daf107200545948b2f005639dc5bb8ab3009a107416e815115a63cc445f8ef1096212ac013882712561edc1cd820915560ef41cc8d4b03be) (ReplayFast.packedGroup 2 0x1656000459180030b6a2cba001c0031662001459b806116022cba002c9ab00062cc445e8b23130a11cc48f82ae80072c8c00185b5165d000e59a800d083a010c4d5882716460044117800f1646004459a8b2f0f5a2e94117800d083a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008808000000040000000000000000020044020000410040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008808000000040000000000000000020044020000410040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008808000000040000000000000000020044020000410040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 58, 77, 86, 90, 101, 174, 207, 215, 219, 231, 234] 0x48008808000000040000000000000000020044020000410040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
