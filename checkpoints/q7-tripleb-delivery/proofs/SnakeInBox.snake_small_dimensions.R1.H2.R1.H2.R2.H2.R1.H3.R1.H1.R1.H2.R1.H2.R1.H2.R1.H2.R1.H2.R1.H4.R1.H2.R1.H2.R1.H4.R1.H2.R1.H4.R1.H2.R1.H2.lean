import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d439865) (leaf 0x1378be))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e2744d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x102dfe3fa)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c53867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbf57723a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a864))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf75e725a)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a626c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdcdb2362)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10e615266)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x102145) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1422744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12b826)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd5da4346)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63bc768eb)) (.fork (leaf 0x18628c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12f8ae)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe37a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x113e2043e)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb255d2b8)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a824)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd259d338)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04406)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f879) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x110e1a432)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba56d236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149862))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12c8a8)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1a224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc214427811) (leaf 0xca58d240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xda1341680d)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1005f925e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe5dc4250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1368bc)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc758e3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762744d88b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe9dcc252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x122894)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e003fe)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc157b2f4)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf95eb25a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdf5b724c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10fe18268)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13a844))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb8569236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a2544681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf15db256)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16224447889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15229c52889) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d264)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63bc758ab)) (.fork (leaf 0x15226444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc8589310)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xff5f725e)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe45c124e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622b45582d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeddd4254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10760740c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a472869)) (.fork (leaf 0x14622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10a163) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12781e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c436)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xf55e3258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023c4778d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d239434865)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1a233c668cb)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x117e2826c)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcf597242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1035ff3fc)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce31c53867)) (.fork (leaf 0x104a07) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc05792f0)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x87)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf85e925a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12681c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2b45582b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x134838)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239462865)) (.fork (leaf 0x1021e43a859) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1422744681d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf05d9256)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x124818)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xba16c2684b)) (.fork (leaf 0x1101a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f63b47586b)) (.fork (leaf 0x15224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758730c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfedf625e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe35bf37c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1121ab) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x114621440)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x112a23)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xecdd2254)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123816)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106e06262)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23a472869)) (.fork (leaf 0x20220430841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xfbdf025c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe0dba24c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11161b434)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126645274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbc5712e0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023f4768bd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf45e1258)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdb5af24a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10ce12266)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13623c45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xde13c1780f)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe65c5388)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2b45282d) (leaf 0x63e))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x11762726c)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d639471863)) (.fork (leaf 0xf21dc39857) (leaf 0x138840))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb155b2b4)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeadce252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd159b244)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2d452825) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x105603262)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x11e88c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x5a034)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb956b236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf25dd256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14224446889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10ae0e264)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x120890)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xffdf825e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x128820)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45588d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x115623444)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2844e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee5d53a8)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd55a3246)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1328b4)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239454869)) (.fork (leaf 0x14624c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xfcdf23e2)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe25bd24e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12d82a)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a625449883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdc5b1360)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10de14266)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1025fd3f8)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe75c738c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x118e2a26c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x129822)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xced96242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1035ff260)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbfd782ee)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf7de825a)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3d479873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xdd5b324a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x154878))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2844e88d) (leaf 0x148860))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141852))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd65a5348)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b414)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3b47586b)) (.fork (leaf 0x13224444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc758723e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xfe5f525e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe35bf24e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x10f1ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x11462126a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12a8a4)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x106605262)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2022043c871) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfb5ef3dc)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62bc558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11161b268)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbbd702de)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf3de0258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c678af)) (.fork (leaf 0x16228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12581a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a452889) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629451883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe65c5250)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da394668c5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x116e2626c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xea5cd252)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd0d9a244)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b452825) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1318b2)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12e82c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdf5b736c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x110619268)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8d6a236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf1ddc256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd85a9248)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10a60d418)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120810)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xff5f73ec)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe45c1380)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15a2ac5282d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11562326a)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744d81d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xee5d5254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd4da2246)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x132834)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239464869)) (.fork (leaf 0x18622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f899) (leaf 0x160eba572))) (.fork (.fork (leaf 0x10c163) (leaf 0xfcdf225c)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x144858))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12789e)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1358ba)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbdd742e6)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf5de4258)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1025fd260)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe75c7250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11862926c)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d432855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe95cb252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x122814)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e00260)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43d875) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf8dea25a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdedb624c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1348b8)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da39452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb7d68236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ba2844e81d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xf0dda256)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x124898)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1111a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x109e0c416)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfedf63ea)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe3dc037e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2b3))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33857) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744d88d) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xed5d3254)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123896)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x107607262)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12622c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f89d) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x103163) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744a815) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba372)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3585b) (leaf 0x126645488))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf4de2258)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdbdb024a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd219c32863)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1d632c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba1540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe6dc6250)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1de39c678c7)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xeb5cf252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x140850))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c244)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105e04262)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10914b) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x6d05a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfadee25c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdfdb836e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x110e1a268)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb9d6c236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12c828)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de3ac678af)) (.fork (leaf 0x16224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xba16c2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e41a)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x11e23445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc9d8c240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1288a0)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13683c)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2844e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xeedd63aa)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd5da4246)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x150870))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x18624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc658523e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12f82e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe2dbe24e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x113e2026a)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11d88a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12d8aa)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a625c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14426)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x102dfe260)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe7dc8250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13783e)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f0606080c31e393efe3cc879d1e353ef614382831e313eee4a7823f1ef53ee66f28df49edb3db46134fb79eda30927dacf6d18453ece7b68c209f633db460f4f5b9eb62cea7d7cf5b16713eb67ad8b369f573d6c59a4fa99eb62cca7a4cf4916593e9e7a48b2a9f4b3d245944fa39e922c9a7d0cf4916493d367a68b0e9f3f3d345864f9d9e9a2c2a7cdcf4d16113e667a68b069f2f3d7457f4f4b9e962aba7cacf4b15593e4e7a58aaa9f233d2c5544f579eae2a3a7a8cf5114fd3e3e7a88a7c9ea73d4c5384f479ea629ba7a1ca611e863d1c5294f8d9e86293a7c5c9450b453e2649f821e9f0f250c0454f85927e01d27c1c8f509aa196a7c0c947010e3dfe19880b29efb1e8c4a7832505f13dee18482fa9ef3252c31289cd0c453dde1478f189eeb189c2c286029ee715842b1895a9ee31bf442687229c7338e478c4f6f816e251a7b6cc1b1e4e30727b5cb110b162c4a7b4c67d0cfe1a043418f1f0f2a1e5c4ad4f6782a2252a7b2c9470166385405c4f63903a207c78d4f619292180c4e186009e7b2a1c5448f3f89ae25327a6cb031e4a2c127a4cb2116463d162d080f312953d06588898716253d3e59e8b3f1eab045409089490b8a252a7adcb2f1e5a2cc27afcaef15da26045624f5d95663d747ac8f4b15d23d7c54f8aaf157e3d747a58f5715d23d7c5758ad115a62b1455d8aad1eb62a727afcadb15b22a544be8a969ebb3d747af8f4b15623d645518f5515263d445428f4f1e823d147a48f4d1e7e3cf46f98df114293cf679e8a229e7f3cfc5184f4d9e9a28ea7a4cf4914913d167a28a589e833d045344f4f9e9e29da7afcab315853d767a58f591eae2b5456b8ac515662afc5578aa11eb72a3c543897915113d0e7a18a3d1e4228fa7a1cf4314813d2e5528f2b154d3d667ab8f5515213d5e7ab8f591e963d1c7a18a6314ca29745288a53149a29047448a3e9eb33d4c5394f579ea22a027aacf551ea63d3c53a4f559ea22a0a7a9ca6b1e5229b27a8ca791e4629ea7a7cf411e96299a7a0cf451e82295a7a2cf491e8a291a7a4cf4d1e9228e27a6cf4d1e9e37c46f78a129e9f3cf45104f4d9e7e28ba7a5cf411e8e29527a0cf451e8229127a2cf491e8a28da7a4cf491e9637bc6f68a109e973cf450f4f499e7e28b27a3cf411e86290a7a0cf451e8228d27a2cf451e8e37b46f58a0e9e8f3cf450e4f459e7e28aa7a1cf4114663d0c7a28de91bce282a7a2cf3d14313d0e79f8a269e833d047a18deb1bd228327a1cf3d14353d065148f3f9286289279ec93f142d3cee00489c100153ce600489bf00153cde00489bd00153cd600489bb00153cce00489b500153cc6004899d00153cbe002896b000d3cb60028969000d3cae0028967000d3ca60028965000d3c9e000896300053c96000896100053c8e000895f00053c86000895d00053c7e4a2894112ad3c764a1893f12a93c6e4a0894512a53c6649f894312a13c5e49d800a9e2b24e40054f13926a002a788c93300153c3e498800a9e1b24740054f0b9236002a784c91900153c1e48b800a9e0b22fc0054f03917a002a780c8bb00153bfe45c800a9dfb1fec0054efb8ff2002a77cc721000d3bde38f80069deb1c740034ef38e36001a778c719000d3bbe38b80069ddb1c540034eeb8dd6000a774c6e900053b9e37380029dcb1b940014ee38dc6000a770c6df00153b7e36e800a9dbb1b6c0054edb8b76001a76cc5b9000d3b5e2db80069dab16d40034ed38b66001a768c5b1000d3b3e2d780069d9b16b40034ecb8b56001a764c5a9000d3b1e2ba80029d8b15cc0014ec38ae2000a760c4fd000d3afe27d80069d7b13e40034ebb89ee001a75cc4f5000d3ade27980069d6b13c40034eb389de001a758c4ed000d3abe26080029d5b12fc0014eab897a000a754c4bb00053a9e25b80069d4b12d40034ea38966001a750c4b1000d3a7e25780069d3b12b40034e9b8956001a74cc4a9000d3a5e25380069d2b12940034e9388f2000a748c47700053a3e23a80029d1b11cc0014e8b88e2000a744c46f00053a1e003846d00093a16003846b00093a0e003846900093a060038467000939fe0038465000939f60038463000939ee0018461000139e6001845f000139de001845d000139d6001845b000139ce0018459000139c60018457000139be0048455001539b60048453001539ae0048451001539a622680089ccf11240044e65888e0022731c425001139861f280089cbf0f8c0044e5d8672002272dc2370009396611a80049caf08cc0024e5584120002729c2070001394610280009c9f080c0004e4d84020002725c1ff000139260fd80089c8f03fc0024e4581fa0012721c0fb0009390607c80049c7f03dc0024e3d81ea001271dc0db000138e606c80009c6f035c0004e3581aa0002719c0d3000138c604d80049c5f02640024e2d812e0012715c095000938a604980049c4f02440024e25811e0012711c0670001388603280009c3f018c0004e1d80be001270dc05d0009386602d80049c2f01640024e1580ae0012709c02b0001384601480009c1f009c0004e0d804a0002705c023000138260028021000d381e002801f000d3816002801d000d380e002801b000d38060028019000d37fe0028017000d37f60008013000537ee0008011000537e6000800f000537de000800d0005) (ReplayFast.packedGroup 6 0xc944a75091a122386c0188e0d1c32382c017803520ba252c0198e0f1e42427c85090a703d6428a853c949214e1ae44a650a7929e26c4830901b209e3e2433c8ea91f0a419c37b8f1aa14300c470c8e0b005e00d482e80331296427c707894921421ae44a650a1929e26c4830901b2142133c4a650a58aaa18f437050a39296409c4c48fdaa1433f3c39387509f133e244a4509f928e079c05e509d8642253a84dc949209e3e2433b50998b0215da84bc5130a3e152283eceb11d72152a849cd9f1e6a3682848c031212200cc01a8e0f2126252444b907d129e26c4830909720d9424e0188949202a382c70c905d212600bc01a8e0f203641844d8894ea12f133c4a65095932e06fa849c94703c602f2848ce1b1c1a382c846502b83c240aa847ccdb05ba3372846c94b01e20784813508b920a242c80f5089929e0bf44d782f8a10f02242758946a10b32c466150838b8622bc3939056a077348c7998d24a0bb383c82e903aa10322bc44250779b7e41da81dc94f05fa26bc17c500d928e079c05b5079929e0a3417c500b8ea21dec811900aa0eb41d47908f291c16383401780351c363864019803120ba252c83c84eb129240348229074a01b40cc44b892d0e4e02bc0f5900d0ea240ec83f876111063d8c264894ca0ff1c9c4a4889720721d8c4418f630992253283ace0f20ba41d44a750799296251c0f380b6a0eb09e417c50658f52408282ec03120ba1fdc832907520922522832c0311292225c832504da09a372283bd04d1b8d41964a58e1b1c1a382c83281eb208d41be425884912b541964a5905d0fee419405884eb006200cc70d80351c1a382c81a906f208e41cc39387511f9e413c0f09076a0eb00c44a4889720e941ee484890312b541d683a906520ba00c401980351e523c844a4907b09d602c483c507d929241ee80a894d0b0a404a83cd07912923e1480a894d20261324267857f1e3e1bbc78d50798a26147c81a89c90a9941d683a8327129d41d67948e0b1c1a00d470d8033006241748328e0f057e41840588949112e252c27587270ea21dec8398f1f20ea07840f5906f209e41da835c9490d6641aa83bc6791da6402a83ac94b204e26247ed5073899e2532838c7650ec61d42837c5110a3a152a836cfcf0e4e1d42835c5cd20d325242ff8ed10bf9418e8318948a0cf25242e485790bf93e2676b8ed30bf540d6289851f0a95413e8278948a0cb00c44a490652092419482e80b109d600c44a4802f006a383470782bf206a418480d86c503821b647c3c7f7093e40e26fdc40712b1406628084c2a0cb419415f82b91296417405884eb203200c44a48033005e386c01a8e0d1c163ca47018dff1bf637dc4a782f1208e078481d8f870fd602341568015055e08847c45065857e41740188949005e00d4707906120361ae44a650639db23b542fd4f89933e1c0c7c450618fde417e17d894ea06b40d44a787ef05f540968089025203541764bd8946a0b70ab44cf82aea0b33c7c7e787250dde1d4a82bc87f141221f282acc831931414e6b4839d1ad541463bc89cd0eed3e163a789f90e9941366e18f371b8940ee4a3901b0d861adc82290491296225c496872703d6078481e874f0ea21df4779903b11061d8c3b09038a0773c846fb8f630a0240dc29b84c30aa2234c81d500d9c1e402280cd019005e3cfc8068947209a00c427589491bfe37dc824894b03c23e1c046801500ee3e1281cd039128d413e7648ecb0bf5413601889491c16383480c8e1b2097411c824cfff129d411e4a5902713123f6a822c43f129d410e44b872720614106487859f0ce140a63d39028a07f249c49e5019a01a251c0178f3f0062252401a901920361ae44a6503d8efe226c3a8503b8cea3b3478f50398a8a27642a350378cf219c4785901d9216256a80cc94f1c1e1fbc15f82faa06b1acc2828530a05f26c417d500d8062252470d8e0d1c1640348179034a01b25ec80687270062252444b802f1e7e386401a8e0d1c1e382c80c901d03ce252c2e188af10fa282443f50359296079c819c94b1fb626248135031925a204c4415009a012253a817cfff129d40b62cf894aa05705fc0de4ff58b86221280ed01d0d663fd2814c7a51e35409e0ad894aa04b1ae44a650239d7e3b4c78f502185f2253a80fc77d0efe256a80ec1c11ede1b1480dc53113b214ba80cc7ef202f0bf44a750158d722532809c9490bfa27a42fd5011929e1fbc14282faa01f1dc44fc876ea01b253c7078279064a10fc17c500b929217ec3a88ed71f9d40263f7900784f20c02802c6ff11e220ba801c38d13460e3a800c90f0ce13ffe21f8443112e170c4578ffd8e4e21f27fdcf37084d3fe60f381c69fef252435985cd1fe53fd64a78f6f05fa14143f785309fe7252424488970bf93fc678f8fcf0e0e1dda7f7c94b01e20f647b34fed922219c27f5cf250afe15da7f4c0f1070d3f9e0c3817f030a3c6448986711e4e167478d4fe59296166c30d4fe39e4a15fc2e485769fc3071c4cc81c09fb33f643704fdf85b60b5c78e4fdd85b210441654fdb82aa252a7ecc68d1faf1a2c7e74fd58ee627dc3bb4fd391ea23dc1544fd19032206c78d4fcf8f021dec78f4fcd8872061409281bc9f971cd4454876e9f93121c3c087529f8f0cfc1fd4fc38f9e3f0a7e2c295052e3c627e1c7d11e3d)) (q (ReplayFast.packedGroup 6 0x2a628bec94d09a645e28bdc61d129545e64a686810ca945de443888d203945d6647826d192145ce5e28685178d45c64a6867f0b0a19628b7c48d0ea945b631d81791e3e3cbc78e516b9802450c5ff516997a62f144cd8bc6a2cf323c3c18c90a2cb421c0428670a2c70be44a7516190ce21ac470515f81e20e3a852d0a50942251a8aec89121e9456e7ef915984f20c24158515785120bfa8aacfcf22163c7a8a9c43b039145460ac894aa29f23bc476895aa29b09e417f514b85fe269417c514989d23fb28a3c72f09061d3a8a2c5c90b9e3c6a8a1c1ef0daa251a8a0c1cf037d44fe0c381851e3144f62748544a277252c2cf908ca27317742ef8f1aa17b0f7485e51379e4211ea89ac5d90ba63c6a899c94f04ce098c17c4f438e4e223c3ab4f5d929a19644f186549f2f25344798f958b0619427a5ce3b1ca63c627a6c5970cfe19ca7a4c9471ede25ec05e4f5b911e203485f4f4185b20b544ac512fa25e3d047ad8f491f3e2c7c7a68f4b15663e5455d8f971ebe2b327a5cf971ebe3d2c5688ae71eba2c027a0cf4f169144be5ae8b5b225e2d2c7a08b4ca25f3e7c58d8fa71f5e3d4e7a78b469f3f3e7c7a98f5115ce44bc7a58ad29ea72bf47a88ae315b22b6c57d8aef13062bb27a8d12f159e2acc898cf93156d44be7c98f9515793e4e7c9912f22623d447a9912d1e8544c679e8a8ca25f445454d512da25a251c52d84a114b944b652d90a514b944ae6068f31181d44a66258f2f1899449e62c872b18b5449689289471a2e0cd468a51259a2a1fdc68b51239b1622646c64f579b6a42d46d951219baa3ce46eb4f599bba3cec6ef4f4b9f2a2b047a591151eb22a7a7cacf9522423cf47ab5121a22a2a7288fcc3f046230f288ec94d11e6446e2c48650a23303a40ae8158a22f252c0b080491fb5445654a9087152d444e5768aef0ad6159c78f51119912326c64e8c8f1922320c4d58c7aa003167c36590009c7b252c0a88e3d02a9443e78f8f2b1e39443647988e6a2171bec3ab51098fd21f944ad51078d0219fc7e750f99e4e08f487c51058f1a256a881c76f0ef212548768f1f0f0e256a880cef91e3d43fe3bc87731de2125478f50ed8f0a43b287ec921112a21ea87dc8a5111621fa87cc213041543de4a68589129a23cc35e8656a1eb22044fe887aa1e7133c32d50f18cae2532877c5890cad43b63c58f1ea1d7201c874c89110fd439e281847f08f543963d084cb0985438e4a3909b21c314042818f1aa1bf1c9c447887ea1bb251c26e85471d7e19d27f2c94b115e3f9486e870d21b54376833876ea1b73f9478d50d98e6a417a86bc94d11ea194a86acd69074235aa869c94d1d9a3b2432950d1929a3a9c78f8ed11dae194a760c94b0c3e3b2c7538f1e9d6f251c75b8ec10a8d433e864868d203d4336327894ca197253432b89cf0ca53b2e4a5908d1d96187a864c68f0d263f3a863c94b0da2166484650c59296251c368908d2072165426e8f1ea18701fc78e50c191be27fc4734f7785163dda85fc87b13da220a72bc2c71cae0b3285ec22f070d42de404880b1e3541662ff8948a177252c7648ed10c3942d6480894ca137251c2a48ea920e7154c78f50678e621ccc78d50a5894601544a550b387320e6c78e50b98fee251a754c9470a923acc2a2504f880a0d141fd500b9ad221446b5507f911e1cb443d508d8c36252a819c1e7208b04147f04e1984520e64858c39113120e2a705c56d0ade256a706c6450c82256a824c6430c92256a848d091006225248248e0d005e00c44a48f211c16383c79480351c3600cc84890b11c32411480a892d1292225c4a590330e4e07ac84681e72012406c3a8907f0ec2220c7b1850109c613142998fcf2016413c33c507f8e4e252444b87511f0a41fc75486f72171411682290909c3300c44a488972122386421f894ea13b3f3c78f86ef0ea941d66dd84211b7938667058e192162428483a803121062522858c0311292225c8589091006242744a4504b8fb61f5c78f4f898e5a207443d509d9ffe253a858c03112924054858909d212200cc4a78e1b00623834705803512962524790904f1f12412c4a590b31291412e21f904b03ba110c0f590a50e4e419c33c84e31e363d8c44188a520e61f9c3f6901d213541ce37b8f84a13b00bc01990910062252470d80351e5238347058f21202a427483987f7129e252485a832512961f9c3f690bb0fda1f9c4a78949216a252c73c872520b2137485181eb087e110c7b18883116222b445281571e8a42dc33c50bba14607ac21f84430e4e42e428084e30a9615542a88f1f1f9e1d4c7768779116222940ab8f45206d41ce80d87270ea241cc7e750b99e363d8c2e4887aa16f1a1c344895aa08722a482150b5929642ce0f0904aa163251c192894ea13f427c33c8eb11d6614ba857cfcf0ea542b640b88151e3542ae396874ea1532dec5c750919c1e4244844506d89ba19d282ec9cb0a9d428605d8946a12300c44a48033006a383c79090912142417444b906d112e1b443fb849f129e0c8419289b11f0e41842718f851e363b8c457900ea14f1b442719040a0db252431385bf0af21802850d0910062252401980351c1e4284368894f064a26c47c3906109ba225c83650a1928e0c944a7501d920a407284fcebf1d7614ba848c0311292225c848505d928e) (q (ReplayFast.packedGroup 6 0x48ec5f05239a46e48e45e65237a46648dc5db5233a46648d45d152339f3248cc5c84f999f423e645be4fa19e9e3e845b34f4f9f523d3c5a952999e4601bc0be8068a21f09dc3c4878f04ea443a8b6c63302ee45b280cc7a709923c8c2729018a52f1aec79c87e9114223f449b5295922a169a7abc92f0b4944860fc818aa2470cdc1274f93888a07da930d2611f2544569308adf222a448c57a4fa9a4c23ea48908ae0a127424c7ab5257a4ae3d5a92dd09324b54a4e92b925aa523359c6bd528f9aca35ea946cd671af14a2e6b28d78a51334fc6a952879a7e3542942cd011e8d4a0e66c8ceea503335c677527f99b233b293eccd719d949ee6588cc4a4f3322c64f5277991a327a93acc8d194149ce7cd8c76a2d745ac63b5271a2d631e27b6cbeb1ed949be5f68f6ca4db2f0c5eb526b97822f5a934cbc317b1499e5cb8baca4cb2e645d74f539ea62e22931cf53170d44be5c3912f16e13e4e56f8fa8a4c349847c98ab8a4c32ad45654fb99b9a3ee27cfcdcb1f713e766e68dd09f4f372c6e8525fa4be2dba7d7d25f16d93d4e92f912f16e53eae7d58b54a4bf497c7a98faf1f4e3e747cf8b1ca4bf3eac5ac525d9f562d5a7dccdcf1f7141366e0904c9eaf36c47ab525b9b5e3d5a8bfcdad22fd49666d5917ea127362484952579b0e424a896cd85225949566c1912c9f1b36047c652539afe3e32928cd43224b493c69a4f479a263d1a7c7cd111f1d40ee687903b224a347281dd03b1a55493e926924f1a12449468c524fa076349a926ccf32497337c924ccc9248f32d4922cca72487324c920cc7d247f449c6344f9b98723e6a8b5cc3b1f353e8e61b8fa2a23f30d47d14fa598663e92894cc2f1f59449e7d89127225230b488f8c40a25344a46275127a24e31727b6cbfd1ed93ede5fd8fb69f6b2fe47da512b97ea3eca7d8d23d1f6244ac5f9916b180544ae8958c10a47b2f7491dcbc924732ecc91bcb9f246b2e34919cb791f332d8c7d0cf4f169d3ea657991149e9f448c7a78fa91f422c545788f989e9f3d3c5a0512395ba448655a8ac69f2329347c84f5994963e427dccfb91eb244846ed4f599eb2378a7dccfb9224644846ec51239eb23782849d0931b3a448c6c95093a126369a896d12d1b36448c6c8512da12636927c6cf8d1b32448c6c74f8da126368a7a3cf47224a34827a3d03b1a5d3e3e7c791251a3d3e3e81d8d2c9e7b3cf48928d1a9e7b40ec6944f9b9f363cf488f8c489e7b44a462b4f9ba24e31927d1cfa31f36447c6234f9ba25231527d1d12718c53e967d28fa3223e31127d1d12918a53e968938c609f5b3eb47d2911f18853e968948c509f5b449c62f4f6d9eda3eb48b58c0a9f5b44ac60c4fb79f6e3eb48b58c089f5b44ac60b4fb59f6a3eb48b58c069f5b44ac60a4fb39f663eb48b58c049f5b44ac6094fab9f563eb47ce8b191f493eae7a78b44a22b44547d58fa31f362c5a88acf4f16853e467c891151e7a3e3c7a38f8d225948c62c6894ca45f20442c191bea20b1fdc19a8946a1db19f434086830cfe440c3848f1f092a1dcc8769104a21719f434086830cfe3c7c884910aa1cf45148338f1b0936439a7eccf311fb148b6792811b01d60372915c94f05220c948a55229929e0c248a64ffd912e3ff285cc2ff065a42e2913cf250686038406e50e59e46140487252259e42439a84ccf252131488e791808500d1488679987df0ff9487e791806f04fe01a281fcf25023203b406e4f3b9e7640fa84bd097128d48763fb9078a4373c8c80c5035a06a251a7c3cf87128d486644588a310fd3dd67ba8948a42f450c0fa4f719e5e3dc290acaef0ab22bb2909c2cd13460b3a908c2d112f60b2a907c53313a214e2906c1bf1322070a905c94d0cb2274c32b52099e5a0e6c074815d01c60402903c4d31e561a4c3f184fea40b1b5c79d88b50fea24f283ed07d128d480e30f894aa40319544a651ff8ca625328fec659129947ee79886e0a3f318844a551f78c46252a8fac605129147ce79386ec9e6b3cd446051f19e6e247a8f7cf2f0e4547b679c844aa3d70c0c4a751e98602253a8f3c2ff129d479679584fe9f173d147c551e39e4e082a8f0cf290971477e79280dca3bb3ccc19d51db9e5a16f28eccf2300d1475e790802ca3ab055c4a551d39e5e08e28e8cf2d0201473e79a83e6a39b054c4a551cb826e25228e4c1311291471e7948060a38b04b44a451c3826625228e0c135129146fe7928576a37b3cc40fe51bb8c0225228dcc5fb129146de3018948a36b17f44a451b39e7224da8d8c651129946be05a8946a35b02cc4a351ab8a96251a8d4cf230985469e2a78946a34b15144a351a38a9a251a8d0c547128d467e2a48946a33b3cec227519b873e0e8c4ac51998cfe19e28cbc9490b86225c30051319e4a16642bb4f518086123c4a44f9d9f3a3d4457b8f5f15da2bbc57c855915b62b7c5648ab322613d467a891971ea22acc8988acb156a3e4488a8f3d1f1e3d1c8968f8d149625bc5265197958a2b245599130a097336c8258cdca32b04bc4a45193921e43028c8c41f01e242f28c7c94703e20134059518d96ea18b45bb518b84f23f7c15951899e7610cc22751878172251a8c2c7df0fc6256a8c1c8ab230322044fd8878a25b44b452f4f579eae36e28bfcf571b6d3d467a88ae49e7b3cf45455115a22a) (ReplayFast.packedGroup 6 0x8c421090b09caf0c948508e571f814f468a293d0a81b2074828540b93460e32a04c85f10c2238284cd2e921323c6aa03c6751d9a19c279dc8ad1e7550167e7901f0ab613748d05403912e21eaa00c92111c14ffe4a585950cf23b5c8bd53fd900e1bfc4479346a7f74dec4ac838b056a3fea9fcc5952331414637a91f29def24444a79349220a0c9416282c3128e45249e784e91e8a19d44a686811e3e1c1c3e68ef71e224e4c828838727ef0f7c4a553f5881e0e5c1c553f383aa073c4a488971ee94fc612382431e314fbe0bd817d1e314fb60ef81c0a7d7388478c53e98ee627d43ba53e7892a1dca9f2c57f1e354f8e0e7810503814d9e3c087731d2a12544a381e726ee252444b9366a76f253433f93b6a44325342698ebb21ae3afc76e90cf12b644249105083912e420a9f0cb750c662dda9efcd5520a64a2c6b08d7526fd4f76614870318554f6e614870118554dee1cb937a9ca322a407888af07be0e1c7288f191c2638447b353d98dfe20e29ebc11f020a04844a48ffd112e233443f53d5900e223c2c39004a7a7074c0e68958a7a315e48df53cf922213a48a48ecd0ce94f364728a0911c54f2e88283251faa12544a353a18cfa4e829e4c9c70ea94f1e19293c3128e4f168839318a78744141928773093e251a989c67f26254f0637f8f42a77f253433f858721e214ac8ff53bd8b1225229ddc8a5115a442a9dcc1cf12920754877894c9e2322a497192f29dbf3b7c788895aa76f25340ea81cf21e216144a453b595de2bb406580d11e394ece8df8f1aa76308b485853af9daa43c29d1d3a3128d4eb60f493ab87b646729d4cf1b0af646fa7e1cf1f1f864e9e38387cca74b3c6c790913ea747079c8d653a18d06256a9cfccd319d14e7603591d89d833a0473e8e9b1d814e6e0f39399823e06f29cbc05125a54e5674e8e9523413c3e4a7831120be090411e913ea6cf25243b98e990b124d9a9a0c781128e12548d08773268215842b188a51e1e256a9c9cfcf1e3e1c1c3bc5391861a417a9c7c68123fd4e3637e87529d3f46d474f91b6a717451443d5197a32e4e264ef9058a70f35846ba53858e2222a43bc538385da3c729c0cd9507be365a9bfd29324aa4df682692591f4e41dc7cf537b872a25629bcce9b1d4a46829a0c94723423a743a8888926814dde0e79032a6eb1e049ad9363129625240e79033128e12548d087731d3a158c2b088a512b644244498750a6e71c2c37b880923e54dc63408f1ea52b178494a85e4a6df1a048f2536d83d225629b5c247048644fa9b4c94f23ce269c82f5367a37246ec0ea8f551fc14d969ad89f526c14d8e243935ea6c3125c4578774a6bf225c9aec75113e21d4a9adc497115e1dca9acc947092a46929abc6810ce94d567e78f1f0dfa3d0a9a9c39507a60e3a9a8c68109c219d29a7c4850ea24c9475289cf0a6d4d3637e87930ea54d2e26491a8a693253c18691e6a68f20bc76a8836a68b06f44c781c2a687121c3a88ea720b14d064498f72a67f165499ec67f0ced4cee76d8ecf0ced4ce644793378dfe4cd63a78ea10ead4cce24285530a6d4cc64a3855109be46aa997c489113e1d3a996c7eb09124cae26a86b90a614ca62e185db22822522993c1cd03ba3f82986c6b326194c967528ea10a653aee8d88ebb21e14c8e2a884cf0a694c8696e92f0a5eb3f5497a531f8322064c7b3531d914a221c441531b8306060495953198cee19d42ca84dd1f9d4c5e2c3885d10594c5648792e3220e3f3c989c5970ced4c460bf92b8a61f22944448882a61b170435452d9880a4b62985c949239226148e5530984320b5c1585307824a049c7bb5305890244da981c5d50ba23c6a980c10f1e314bfe379870523e54bf63b787731dde3b0297dc5cb0b8e3c6a97cc34306823c6297bc5d7115e21e297ac0f1083e46443bb877304620f7c1c352f39e3e3f3c3848778a5e320dc41a86fd0b0e3c7a77ac8351dea20ba977d1071f9e4bb62c391fea5d7200c4028f1aa5d31bdc8f952e78d5a4b962e686a8a5c7137434092e18cf2279c33a52df82ce05b47ef522d82f648b296ec84d109e3c7a96dc8f311c14b6685a88e0a5af17344488884a5ab4b2c962807120b54b4e01b810723ad4b4611691e2a59f038c8e052cd842a478a965c15d02c23f7a964c0eb23bd4b1e1a983511e3147168e2898d23294b160ae81611e394b0e1928304a583173444b90f4a57f0d2495ec40507f54aee3a28749105d4ae60f081cf020a07228aec5cd22b94ade478880711c14ad628591a8a56709241258f18a563203c4088f1aa55f203c956c70b23e54aae8478ce8a553107c0778386a54f35b47c652a59a8a357a951cd451ab13cf669b8d0b1e794a866708cf4a53f32dc668529d996e332a94dcc951951449e8938c7ea46b31ac63f512998d63212895d12b225148ee5e58bdea47b2f2c5f24fb1a4662ed27d6cba117693ece5d08bba9f333e645c74f4f9e9e2daa922cb5116d5492e7a78b64a49f2d445b25251a49a35bc9288d56a49b44949288d5aa24b4494926924f1a7144968928d46a49b492479e924d1a194926924924b19ed4926923924919c5491e92192471999490e92192451971490e92092431955490691f9241192d48fe893923f1901449e8938fb31f5a3ec46185127a24e31b27d9d2391f6648f45fb5239a472)))) (q (q (ReplayFast.packedGroup 6 0x3eac6338b8316d249cc5ca8b7f24f22ea45c99085177a2e9493e8bd317724a145f38bcf250e3edc5f1911f1f6a31cc7d28c8718de326c6418caf193232fc6568cd3197633a46678cfd19ca3e3c67c8d3d2076353469d8d611a924a3c6ae8d7726fe242c482888f100e06140c3942f256635f492a9257209a3e9c7cf907722fe494c6b88d691ad643541d2882312b23ce4a0293daa6ff36a49bf925b1afa41348b083b11f4e47047cf943f20ee35ac92c8d712259515e5ed8bef176225348b98949285a44bc5c58b9b24ce49ac7b6894f27c62d349ee908f1966243c2108911198e3554447936922ce479c1928ad9100e350463d905f1a0a51245598d3119e232945898ef5106a20bc7d78fab0e062e0c5b48b9516fe2ea45c98bbd174a2f4c5dc8be7179e3edc5f1911f1f6a49c47d2927918ea4214643927d19364a146579287197e334c6748cfd1f1e34f46a68d61251e51341f794571aea35dc6b48d5d07520e9c6a493b51a76498481d924f19f242a46728fad199e48ec65d912b195a31c482a54579b524e0483a945722c235f49bf5457929204149c0842120ea4414a17943f1b524dfc6be83d9076247248e0803d1c664acc71082af056a3f7c0748386a8bb4f344748185030e0fbc1f88f0f124225349598d7d278e252c788945d277a4014a2b545d929625348828f3b111e201c63d8bdb28ba253479d888f100e1bfc8029455106e48c42c48f5128be22a4971931521fd517e4a493e3020a472c0a086ff129a223ca2f91070cee19d47a284dd071e4c5c7e7545f8fd64f02a2ed4570b1225249f181051966459c9ee8c6717de2ec44a6917317362e2c5b0894b129250b4897926724d63db49399279210a2d348478dbd1a8234146988d552702515c9188b1128a63eac5ca8b6917522dfc5de8b9317a62e945f38bb91f6e2f3c88f8be318e63ed46438fa5193631bc6578c83197e326493f8cad250a32ec9438cd519d233f47c78d3d1a9a3584947945d211e3504682870310460ac46b582bb1aea331c92a8ccf24ae33948268cf91f4e40ec7cf8d3b20ee35248bf8d5d1ae2494aa2ec837269a3d448e5813b02824b2c1c782ad074e516297ac49525e9516e2ed90569e230c944a391051e224c549e5545980e24b129a6d34d0ea5515e77a8835105e1c0ca2653c7915e4f1aa2ad35d269b1e047e7877d09ba19d4340867f0d0619f478f934d12b5514e5b08faf12962e0c5c2942d16d22d2c7d55295929a3ca478f86b91d75511e26391fea8734dd41d483a71fbe50e29bad0b1071e08a415a80e928733c7403882aea7b71d4c4e28f42a89b253415482b11e7e0ad48ff90b10d020ea478f8f291fbd3b7e4a7942523ce417c9b48807111e4efca28894b200a4ef44478807200a243c210894f284a479c192894726d244144a6858912924f8c76f88af28993b7e4a7942520be223c4039005246225342c48949020a512c9f191730b062e6c37f8837121e10844888cc7121624149df91e7064a2b644a38d4126d231ec8828d05156633c46528bdb16c23b7c1ef93db07be25249f1894d121624144478807284a4da48f391051e1e50e4332910726ea4eeaa1cc949020a243c210894f23ce0c944a38f0f28720e1c1168231227e4ba479094471e354f6e6d488e122c235f49ed8665220e4d049dd53dba2ce2fbc5d88b8b129250b45888b4d1f56497c5c18b9517522ef45e98be71f6e498c933926b1eda4f6c88f927124f22da45bf8b93174a2ee45e78be31f6a3e9463a8c87193632bc93d938120ea3554a248d3118ce50e4637838f070e320c1d483a7056a32649da8cdb195a498493e8cc1249e4a1466990a9250e33a47d68cfd24763e3c8958d3d246a353494d8d61197a4a3c667937f19ca35dc67c8d5d207634ec6a44edf92962524082894d121e1084482890b128e50bc470943f2382472c12a83b11ea2415c9ae8fcf0efe1df488384dd22fa3b7c33c91ab23423e2c7479294a8a3242c4828325128e4414457849f278650bc7e788e109ba24848d0855b203d4ef60e793bd129950164a387632809513e7e7901f0ab61a1c8fd544d893e053c0a594330edd512e12a825723294efe9df88f3129951267ac8f511f21511e27190e4a8733d1409d8679239613747a88fcf26b950fe0ae8161027605041c78387074e08c478e87791e563f3aa17c185030e234495988829d933b244878421276e3cb44a59425285e3864a1f894d0cfe50e2a1fd431287e5102764c94d0cfe19dc76490d30a5643c2a22cb750c7e2ddaa17d1e7285e252aa21c4e31e3551064a48105285150fe4a6867f0b0a1ae4878543da6a64feaa1dc6b91f0550e64a6858709aa435aa1bc87510de2382a1acd6910ba35aaa17d3fd121e10844a6867f285d50ce1188386a86301c416d905aa85f25347418e7f100e223c2c392f1105e47fc42e870300e642c415a82aea85b2dd40b28b76a857336c1738cdca853252478e92c5007a4c2aa13c9491122509a9b2c78126c9509e4a4894d100e43dc2c486811dea3a7c78f5425861a253a9d4cf632751508e6a48d5ca8434dec1c5541f9ca24f5aa0ec8c9118e21ea9c4d3892375506e7d38f9ea8332dd431d8b76a82f108420b93cca82b2e745d251f7929616548fb8ed70cf1504e46a88d110f150464a585950cee3b5c8fb53638f024d8aa07c90f26f6) (ReplayFast.packedGroup 6 0x32cca18908f27ba421493e911f250a31cc6438c9b195e32fc6698ce919fa3e3c69e928925163f246828cf11222331c6598ca5129e4da48b38c7b18ce2f6c4a6917317622e6c5c58f6b115e514c5ca8ba9177a2f4c5f38fb727ba447c6398c87193632bc65f8cd319d233f47c78d3d2702417ca168b7f17262e945dc8bcf17c63ed47d28c6f190632646568cbb199e339467c903b1a76353c9ef88e125b206140c392b321ea17c42f790f12362441c0398753043a0aa27e4cb4b249e2e045c98ba517722f3c5f18fb51f4a31bc6418c99195a32ec6678ce519f240ec69d8d4f1ac24f7c6ba88e1030a061c9598d7d21ea49547aa9257038241347e48fa721523e7c7d69077247645fc8959253246a35c494d8d5d253a352c9508f3ca7bf21ac4688d7d1b524f7a9e3cbdb17de2ec44a6917317362e2c8658f6b2892253ca1291e7064a2b64559926124ba497c7a9926724d63db44039369288e3c448b38c67128e4efc63d910520be32949e39449129e50948f3832515b22acc4a690cb1ed649844039369288e3c448b98b9b22ce319c5d88bef277e31ec882905f171633c46528bdb1222242ca17890528a210849eb8cc71b5223845b09453038224847d78b951ea649945d4926b177a3db45e98be71f6e45ac93c943f16963eac5b4924f17022e4c5d28bb9179e2f8c7da8fa318e6321c64d8caf24f64d649be53c7a79a3cec47493c7030a061c1f8892116c2514c9598b69172a415c5d48f55177a07045e98be71f6e45ac93c93671eaa25342c4943f0bde1a0c87853679696493c5c08b93174a2ee45e78be31f6a3e8c6398c87193632bc93d9367129a515426a85ed22394d9e4a7942520be06140c392b31afa0fc49df9053270241d46aa917326d2459c6338bb118f6479c8828d051a622e2c6788ca517b632cca18908f27ba32fc7e48fa524fe42a463792851f5a320c91d8c99225632b491a8cbb2536335494f8ce919ca33f467c8f8f207634f469d92891a9e4a2c6b08d7524aa495c8268fa71f3e41dc8bf92531ae235746a58f3d25424a7466393671ded4df6829938120ea35546828d31196650c484793dd197e3f2493e8fa519a642a49428c6f19d23eb46418cfd247632647c7912b195a34f491a8cbb25124a6c667928b253a33949508cf91e7a40ec69d8d4f1a9635846ae8d751ae2496c896937ca4c349847af91149f932dd45bb813b028205cc859838ea6b3242c4a685890dfe13549ac88391f9247fc3bd8853221550fe70c894d0b12201c1928947220a50fc79c8f51007a4884a1890b328723c7279cc8071e7225342c484d5289a488279ccf39129a1624a0285e90bde3aeca2790fea80b17bc41c91b10dee13248a24f39a1d60ec409c8e3306ee0dd49598e21055151362fb911ca88f3b2499f941f115e4f5c0e050cb900e25344a7942523ce0c944a3832306364efc9b4905f12924f8c082941f1e22432c45683df288e0f7c45681dd129204144039105120a1084a268f511c1e00f479c9405268220ac3a95447a79a23a41f88921289a3d44707803d28aa511c89f50cb929a3c444a48105100e0c944a39105219625347888949020a201c1928947220a242ca17890528a210844708e191242516c41592310b063b7c7a887531f9e441c80f8f2b09ba156c9628679234247047c5849b078a3d5c82b85e30bc1432e9e68f3b11d20fc449090cb105648c49a68f511dbd432e4a6945b0d06432aa23d43121664ec279ccf3912424dec470938fa76244fa9a0c3df220a50149108753286208749bad0b326e951369858edf027644be1b7838e9dbf4c2c8ca813b02820da41c7545b9c322524082894d220a50fc9858f51007a4884a1890b3288250e68589209056a1a1482d8f3f23fd48869ae8fcf0efe4882a1fce1925aa50fc9ec541f929e50948f38325128e4da48828ec9267e22bc24f814f0296243c3b7823108420e1a9dfc94f284a4da48f38807277e507c0ea81cf277a25344a488f3112243dc88e8ebb1dea20d40398edb1e3e3a7c9948f55129606f40f081e7128e201c4798ef5106a3b6c78f8f29105e44148028f11220e1c0c87f82af07be0adca1c541fa77e201ca12905f241a06fc4a583bd0bb622bc86f52f59d0a4312a2ec8f312994d664a684d521ae46c434086651e3e146c9ac53bf929e50948f38325128e201c9b4910520be223c9df945d02fe265c0bd817d129a4acc47993cd08464bd4a0f894b115e516a97ac1c103aa073c9de89491dea3aec8418fcf1e3e4bd44a5545da8ba23cc4a6545da77e223c4a7942523ce0c944a3880726d2417c6788ca528ba4efc447894f284a479c1928947100e4da4882905f121e1084a28894b1dbe44bc0ea93b9277a3aec4a691071dea20d441790ff1e3e1c0c1ef8f29287144be76f894f284a479c82f9369100e223c9df9451129644bc4878421111e0c944039105129a162477a8835105e1c0c37b944d07de238494a943907b20f7c4a6890b120a251c82b914526821ce4264938f21fd4d064a6894709c64d0478f8681288d44be4a7942523ce417c9b48807111e4efca288b6112962524a16912f27c607740828b4d17de3b7c9ee908f1966243c9c0842120ea24446638d551762459c191831b064a350463d91051a0a34c45c58cf1194a2f6c4a68b9b22e6499c9358f6d28ae48c4588944b1f5e)) (q (ReplayFast.packedGroup 6 0x49ac7b693691e2222bc5b0924f17022e4c5d28bb9179e2f8c7da8fa324e24efc45483df06360c8c0e681d326f64454882905f19e24edca0b93b128820e3c85880ed05860b046638ee30482487c78c4ee39152505c4a3894d22e62ec45cd8bf118f62e2c6528bdb18ce459c7718c7324f21ddc64384950936326c657927b26fa225c4a693bb281a480477b90f0a6fb487c78c8e13037a4af46d4937ca843252c99488af064a0c6c1919421128d3ad675a8ebf234139463138f1e9def13349f24f11929a23cc9ac894f284a479c9b48f11277d500615b82b521613c46192894706460c6c0e78949129a07340e981d5220a4edc788937b282e500477b5115a6b2073c4a493bf129e50949b4905f23ce0c9418d8323222a05ec0be92b32106252c0be817b034a39440ea81cf1292420c0d281a9039a074ca07894d11da42d44778947220a063c0c98195032e50f40c9894d11ea50c485a93091e5a45c478e80731fa6416c7268f4127de05c47089026a87b3bdc26e943d121e3cec9b393850ee61de48528713263e409c1658e611e81503e0bf93cd0846073c4a481cd03a60754882818f03264edca07890f26a61de49e993fb1f9e398c9a65115929e50948f38325128e0c8c18d9359039e25240e681d3277e4da4882911526b250949df90cb1d92253c9b488a907be479c191831b039a074c9bd8325128e073c4a4894d220a417c9db92f51ff63c3c120823d279a10841c7938f1e8a38d48b58f191e463f3c3bb849509363c7c7b18fe3287d3fee0e981cd11524bd49db83df115e251c0d281a9129a07548828ee30eee42947b38f451ff6137434086789ff706a445788a907be06948528f671e8a428c24a81cf1292225c9db9447039a074c9bd894d1e3e3cbc7fd8495276e3c7c79788a907be511c0e681d326f6073c4a4894d03aa241421090b1056a50bc24a8897114a22b48aa93bb0fd21f948848679209214ec8fd542fa862416c78e807302e24804a1793d29ff74f3433b83ef07e21a149dd90b128620ad478e8ffb28a1432e86592d8a22b252c45785c328413d7e8298d74a6cf251c3be9367203e41242ad9027214a468277bcfcf0ee61de424a92f328815156120823d27dd4d9e80f90cf0ab647eaa10c49f0ede4bf489d908d21ba3d142109420a87f3c6c932c6f123e551460b893d2a85f1a1483a4ee3929a1d8c8838fcf2866480296cd35903aa073c4a4894f284a479c0e681d3277e4da49db8325128e0c8c18d894d220a3c449bd92f50ef241b47e7842128014d368b591791e7e416aa00d16b22f242c479f82b520b54bd69bd940f04624f341f890b0a6b3253ca1291e726b24da4906894b26524bd29ffcf450846210ca10c231284150ce75c8eb123414bd64a588af220a0c949e189471d82127c97a92fca6b3253ca12936923ce441482f8325128e4d644cb817b02fa0704959943327c604844a488971ca2415aa19c94b115e4f0c24f85db0f024bd497e4e51883e39429acd35911e62532a0fc4dd20713b26479894ca81335746b853c796ea05cc5bb544781d20e6c80150cb91e625329acc94f284a479c19293bf26d2417c9ac894f284a479c191831b277e4da4882905f21963c3c9e69447278e432c787944728124f344878421129e50944a691e7064a251c9b491051d92507c24f81c10ede05140a39432a78f226412b8897278d4d664a588af2786251c4a5849f115e1dfc3be93591296165476593ff22f6176c2e185d30bb2138c319862f1dae3c6c7b1930b0cee3c9c707901d227e50029accfcf09ba3e1a9f5d18d16c2493a9ebc1412615511e8658f0f279a243c210894f284a417c4a6823f047a09048f3832506460c6c9df9369220a095412b9447278e4f5c45283df27d62414485894d09aa514c340867d0cca44249ac8f1f0df61eec3ee934d20394faea18938f216642649f553d7a78e25349eb90570382077496c84cf099212247e791450a5a1de47718758a5b32534a2991070ef2503c20491eca3a303a48e853df9e823f269bd9075880e3fea8b5c94d0d02134ca2953eba6f6077406681c1015204649f55099881247b29c7d0b1071e0ad471a93eb20b54d364909296a6b3251c24a9038a78f243c210894927c604140ee93c707be4d62865c94d129e432c44b894927c6077408293bf113250948f38325128e0c8c18d910526d2417ca238f11269a50241ef83ef07e24d648f68e0f26f64e3a9a6c1dd278e4f3483683ef07e21de48f6944184624dec85853c783ba252408284211c324f1c8e080e328823cac7e787790462503c9a690b0a6eb32ec94acccf19c9514e4a691ff13be48029acc949261604ec1c7937b079246549a6c36b23d941b67e7910720d94f1e09d8141258a0e1c79582311f9e1de2865c94f284a479c9b4894d288e3c441928947277e201c86593c7115a0f7c9a6894f284a4da49e3894d2196162440391e7288e3c4419293bf220a4d64a29534da79a23a41f8892110d24d3437f9431129a162437e821d252a4dd29a6c589269a20e424189b921620e3c1188f452132138c33854539222331c210894f26d2459c63d8c6717b62fbc5d8894d22e62e6c5c58f6b2892479c1928ad91566498492e925f1ea6499c9358f6d115e514c5ca8ba9177a2f4c5f38fb722d649e45b08b6920a64e0483a8d5520be34146988cf1194a) (q (ReplayFast.packedGroup 6 0x3c4621f8f10a9db1fbc13c91eaa8af09e41909456a9d72dd45bb817702f23c72839c55120e539068ca8e41239153a64a3919f13aa468a72dce5b1e39539e4a48589112246d2a72c03b29c704448ca54e1929e3ef49c854df88764adaa6ec2a7135a0aa2a6dc94b01d205748ea54d9929e401c4d4914ca9af4ac497454d58fce1fb44ad54d38e0651ec8f94faba69a2d844a58949169a50b47d58b6916fd495e9c09256a49b51a47ac8f9127ba4d349265285a8d24a1279ecf5928d23cf2953d381254d494e9c09252a24b4d347ac94691f224f748928d5ea07751a481d525da69a4972895d3dd22553e969ee8fa4a23f4f7488f5273a7ba49ca7d7d34d1f5d53469a68faa9e9f3e449a68f4ea4bf4d3492f52439f224f749a69243199548fe9a693dd1f2248fa893cf91269a4f748934fb1a69a3e447d85237a69a3e4491b52479f224f749a69246a4833e449a693dd248232a2925cf91269a492a91cd34d1f2248e27ccd34d1f223e627d0d34d1f223e827d4d34d1f223ea2930d34d1f224982919d34d1f2248cc5dd5267a4c6499a949d3812525424e9c09092a4b74e0492d512da70244b292ad38124a94a267ac9288a50f3d649434f8fa8d23e3a7a3d4691a063d1aa67cf591a7553367ac8d3ca997141c2848f1aa3671fb48d954c98a0e14247b154c781de477aa62cf191eee08b416354af8d5e52ba70dd1951c364702a61c119023a3c62a60c21b061209e415454bf8a06176489b54bd8a06176498254bb824a049c78c54b98d2a1a4478f54b7877a35f2a5ac321204152ce4a694b18d023d72a57c6cf0bae1aa2a56c70d20a152ae3cf87a11e3552a61ec80ed1ecd445648788f12229529e13c8fdf20b5443e647910f1921529624f88b30edd528e17082e512b15286221892b2419527e11e82411e31527648888dea29b253c186914ca93704348a05499921e167c33b549792564bdaa4ac30d20b5452e8a5894ea9272bbc2ac8aeca6eb32cc8479374a923253c21f8fbaa91f07840e2548d9aea35dc8058d551ab9522e35c91b4a91335a498a8d6aa90f078c0e154859f224d347d090a91f3246345b0548392960784a40c0f122a145d68ba8c8318ce31ba803c94f061a401aa3fd04d24b241dca33547da27221e2a3dc7250e523c6aa3cc897271551de34084dd0ce551d6221843b218151ce393887ea8e3253c11f8311205f40bc80b546f864209e41634f53911e220aa32c6ad129951b637c882ea4c74d34931946d16be51aca328f52a8db3ebc7a9546ba85a2d2a7accd31104234ca9a6cb1124622c4a9c0cd9727024d327c8cf91091a3d62a34cd070fde3412a33cdd31f7151967d5925ea8c7079c9f15461a31a2d329dec1d5277a46c298bceaf1d5a469298ac85d10b63c7a758c94d0d023ac4a29545f87be0f6443e4eb19d6219d282ac11f024221ea967c15d259d4d863c09360a61350c49848f1ca76b421c27482caa2c3243c40988e8a7b70f7c1ec8882a6ff08a416b9210a89725342639178a2633c6c2c191351e3642dc8985457861a0c127abc5871f171bdc4174edf845e0c8416851978b86465a856cf1b215a16747f1545b806e475a744ce991d4646829c8d391129d3a2e7458e8923493a5e8d58e9723494d0678f92f10dfa3be43ab544f92224f32a02cf3f09aa0abaa26c91108420b42999c553090a4ccc4e78532a6af13749ab54398aaa155c4ad5221928e154426e91a69e733cfc26a905aa2174fec4e792eca137251c78f849521354b664a588af093e44d497e5451928e154426e91aaa123424402391d6a2130c848828fcf27964bcaa17c94d1cfe3a0c2c392f11db643c2a1fc3d9077d4e3e0a68149071d3fee3aa8757091a22648ca521b89c6486a97ad3fd111e4ce4a104ec98d72122480d4f3b92163cea865c321115e4f0a9a6c8af12954bb64a6867f25d94fee4a6867f0b0e43c29b3c8971fe93f4e3888846a027252444f8589202545c635a86bf203d50f64a48489112e4514834540f842a4df275fc8af093e1dba779c7511de61d3a77bc94b00a2252c1ee80f1023a3d9a7bac9490b863dd29d4cf1b226a163c9d453bb8d821ae40e0810512913b4e8d88ed324014df611591e29dc7251c24a9270a67b00ec8eb50d3929a434c99e54419d4a3a842975271928e13a481c4ecd9d9a45ea9cec07b2739512620694489f471a14a29544987fa0fea7b5c55d0ab6256a788c1cf0226070290fc497092a252c0f38946a71b3f3c9c68f1e9c8f0e1c1c782291c8e3c729ffc94b0c4e16547bc54219f9e3c7c37e8756a22b20044715359921e4c4a9e4d3c90ead4efe20c83fa9eeb252431385851eea271c8fa539983c24e62a12c94f284a479c82f9369220a4efc9ac81d5039e074c0e6894d12924454a10832506360c8c4a393ff06460c6c0f081bd0232047c7098f55243e204c454889710fd487e20f80f126f60e2c9d882c1243e3c629ffc94b265222bc9e1849f0ede4bf4846920327fe50cc3148f3b1d6a480447788ed203d508688a9359039a074c9df894f284a4da48f3910528424d644a681cd03a64efc4a7942523ce0c6c1918f1111524deca008f6b11ea029c82d4f6ba6b207545f88bdb129a45cc5d88b9b1716073c4a48f6b16963eac92f9449129e2acca1291e7064a2b649309245170a2e545d48bbd17a62f9c7db8f5324ce) (ReplayFast.packedGroup 6 0x58c62cc922eaa7b22bca9e562fabb63bd476d8f1eac5b0b4471482c6ac57105c21088e6ac5322641e28ef32c4f12244a4562591ea1e6c4715623928e014c9d156218a0a1abc354561f9cf639dc4a5849f211958764059570a82b2f4c8b49173282953f60e0909529f9586e7e79155090e4d72b0cc3a707523c72a5cd4b91299585e5ba864716ed58564a5849f0d9e3b2ab09cc8f0f1e3242a86c3a92a19555674f9555236d3de64a591430b323de2b08c6d10b3e19ea8fad1f5138e46dab07d5a5037d58364a684cd2361582e7978f1eaa1b0e9ca864e3f9c7e0e42b04d5a522860712b03ce731cee16fc2c08599276558160789520ac07048481556018b0a19fc31391daabff16748df55fdab6a237aafdd0b5080a239aafcc94b03c2047c7f755f78ad2121429755f58d0619ca92fcbf12b4a2fba944d28924be57cc5b4525fa4be2e0aaf9cb7516ee2d844ca8b5eabe33294ada8ca2abdf253447991b0abdb142498253b3a5624ecaaf5c94d11ea135491886af236157a621b95e7850a4e42af2c55f0aca3c7aaf1c505128d578685a83e911cd577e2748e96abbb08948f155db906227cc41a55d98a16143478d55d782c6057c4ac55d5899646a2ae9c72b20bd574644189eb10f1573e21f811f039157364a688f528a53d964a383251ec942f685e83dd045e26dc1c4558b929a23d435c958aab9717d42fc91b0ab67253c13c83212b6557265a6924512922dfc5c0942d16be493aae3c1cf212b42540e055c5929e0ca49f89088ab67253c11d95b2ab873b4c78f508d929644d4846513b9296127c89d55c18d9a14148d555bf8d0219fc88455bda286078433a52e592561b3428292e4ab7724ac89c86cd2b7314143544ff5915e3fd2adbc9470d9215548d355b58522253a912ce75244956ce18491eaa65f1bdc997513b92961b4489d55b189a2154429b55af928e1fcc93855ad82d205c47ef5225a28a4892ad5c8f111c14e2e448938aa4d323e48f8526da4da49a45e28bc7177a266c5d855a991e620ba7cdc94d11e63aea75cc5331d7214c27d2c50b0a1a3d8aa66cad915664982a5ac94f051652d2a13d5a5284d4bbe977894c9e8f3d1ca6652879e8e4a1a7dacfb51f493ebe7d78b82a513497c5c254cda99a4a22924d4cd1a9d40ee81d8ce119f53cf679e93dd1f224d34924511fa23e4f747cd8c78ab4f447c63a54cfa23e31ca81dd03b299d3e3e67f8f8ea7ef22dc9fb55a58d822532823d083208d55ce73f9572aaf742dcabd51f39cf247caad1ce7b103a534aa6bce7929ad52be28294aea81f090c141940eab1b1facac6538f851a253aa6fc44329bd4b3e9678948a95b1c94a5654a9823652a2727ce4f1c960a6c168510ba2162532a05c149029a502c9c753bb8d5e4eeaa06c72d28194f0e19093c2a7970c849e54f0f93323c3a9b9c72d26e54ca62eb9328ab4314143638555233d4c4621d9310a55f1e9495752b5899a4ad2966c341045a4b328afc41922bd52f639794bca15b39ec856545b809a516aa96cd691ad64354a96559f82fa0a3c91150f986820a2c11690f8a48b4974922559da2861b347f0559b84f23b7aaccc8971de5565e37f888f0e9d565688291e6a26344c44a6559392222392ac8c34d069e3c62ac6c4d52b19563e2428754ab1b1bfc47f87baab1715fc8d85589929a1354ac3c6b92239561667e8f8eab07127c84655818356417aabfc05123ad55f61e691ecaaf73c6c89a85992ae155e644b84890e9d55de3cd88f5289d55b63cd956caaeb3bcc78f5573a5ba161c41855718b0646faa3ac81328e952f624c94bca97f1264a5f556fa2864d12ab6cf632ad94efe0bf93beaadb23d4a8c556b868e0d2478c5569a57a4afc1a38f18aacf0ca418250ad9cee39cc85655658dfe4cba850c947230e25cc8505285a50a4a1aa2dc10728b5558e7d08f99215250b45af52d78ffe22a496b54679a824a946bb925b209a519c83b9259225a35c46b9900b1aaa4a8aab0cce52abf533c67c903aaabb21546b5555b96ea41245bb555996ea05d45bb500d928e014c8064e518c563942aabc6cd0d51555676c8f1eaaa72bbc57680c52926251aaa8cd411a92358c9489293209a519c83b9259291b523492a51f3a16e1be48f9554f991e26ac64852a1a5423cf2aa6c49f0ee5552e21e894eaa931c9c44c8882aa8f1c447e555459292472c4b891c0aa8719d44f28672aa83139c9a5553f821a044478c553da26a21e2a9dc589112220baa9cd37b0192033c8595537976245cc5dc8bcea9172524244948aaa6b0f641c689a32a3d446688c894aaa67253433f9452a2d32f548b48bb1177154c613e841b209d54be8eb8f18aa5b0e944ac552b9292073c8e4552981064762a93cd7519fa35847c79525a99a3532a91c22f242154861ec8386aa3f0f641c7551d84325452a8dd2311059546648888e8aa2f0b344d082caaa2b0ac44bb82aaaa27086478e5511810e0b32a87c6af09aa14c2a86d3151e523c72a85c83113c220da800d087010e4002a84c70f23e5541e47988e8aa0b252c8ea897322a1540e75d9314aa03225c44254ff911e4d027c5cf1b25623e2aa7ed1430ced39267248f40a9f707c47b354f9a462470aa7bc6ad0d6247227b7cf6f1c4e46b2a7ac94f086e3eeaa79d167193153c620c842311cd53be4a7830d05124da280ad0152239))))) (q (q (q (ReplayFast.packedGroup 6 0x5cf68548ba6ae77569479f901aae7342a47d650c384f23f7c8615737864a44ec4a35735864a452a766c4dd1d995cce9299731a2fe41dab97cc711905436e4a5913521b55cb613c91e8ae57421c8d3508d8e62252c833859b211939867d6923a9cbf397c73091c0ae531bfcb3454e5a9ca2522b93cd5d197635246679560a1870b44166822721853ed65f18fb49cb70b44b168e5aae4b2b144a38ad929263ec2b91d25528fd44ae3ff8f52a47348e48955721810646b2b8fc7ff21bd45567e79154ae3b12143a8571b8ffe5c6c45489ef1ea55c6e45490dea05f40bc4a756bd9ad25af46b55719997a333c8478ce4ae2f075c8e455718b3a55c2b8ac07d21415c4eaec8f1b093644dab88c5cd2a014a6e37f888f2535432686490cea2c323d48b0570f851a0c44182570d89ca4ad2b85c6ff111e23fc41757098b0659b294dc587107148d691a929aae0f1c347c857058cbe514ab81c8f511c15c0683396c2a237253447f911aadff2f143428bc6a02f5b9c4d89016a357251c3f984e923555bf60f181bcadf723ac9e652658e0a4992b7cd6f71e3554063939500adef3c8487356f58b3246fa834c9490912225c83456f3a28606f2b77d6ef12995bc6146894eaddf23fcb76c58923615b6e5af96db12954b668828947129644d424f86d11f0e431c26e906725b13a7674e8534add7253426a8f969f2b23fc7ca56e99dce3afa760c94b1d824d6ab73c7ef20bd5b962e985992c39575627395d4adc73f3c3ac5451a20a0c94a2856dba4965b6a80bc7ef202d4ab637c92acadc31fac37f874eadbf44b4953941ba12645fca0d56dd911e1c9c44256dba1525184ab1509b8fd63f3c9e05451a8a2426ab6cce8121355b5e265921aadab56940e24ef19de23e42b69c6330c763c7a766ce851d0641cc8d389cb28a1519e8339466a2ab4d742429154a19b3cac78f4fbb84f23eea85dd0bb219a3b5c7664f8d921e4f32b64d6c91e3d449e893929aa4a348c48e04f918eea272c3bc53dd839607740e2530589364c12a34c7891e3d3d660e5934d83ba07029f6c1cb27d9493684792a09e7b1a0433f93a10f0e3c7aa0dd04d20ee506aa33c49d2609496692c9076a48349044a7556397162accab1569bad36519aaf8d5f115662e2c79e5551ad365542a42cb8b1566521292fcb8b156657c492f924ca70357c45c58ab324be4e049a68f5928d24f747c892511f194496af88b8b1566497c892529babe24a6a93dd5f124f54216af890849e9f2acc7a75243abe22acc5c5925f2485449e5598b8b224d3ec65598b8b1f6148de5598b8b246d491eaf88b8b1566497c923524b9566492a91ccab3171648e27cccab317163e627d0cab31f4149865599260a1532e2c854523397162acc91952679716499a931cb8b24c62e5c5d7504dad36413283bd69b20ed5b46af88cacad9f2e2c5ca56cd97162e4ab65d5f1195d42062eb888f1256201c3939080ad931c2497989cb0ee95b1e4a386cd20e6417682e91aaad8b3f3c9f456c38fe6126c3b74fd7a1da1c244e587f10eea1e1c9d050cfa19e3f5c80f56c1865240829b8c67f26e15afe3f98ebea4830c9483c5331928e14143f99331213548fe5c595f1156648fc94d954f248151feb4d925b28fd5af6b0c8f2b2629546e91888311406546ab5dc6812c5d5ae613e95fcad6f22648e456b5ac320e22b02c41f2c095ace2c195a8ad63127c75492fca307204c8c152039296127c4579202ad5f3eb491ed23d1f695aa64a480412d51464e4099192ad5b23cc47056aba14a3d9ab54c94901c25a9e1e59194ad4b223c403887aad4708b41654e159c2a387485156a1865e4672b4fc37106e60aa2b4ec8071ea5477e07280df23bd553eaa78c7aad3736ec2108dbca2d32efc8b45699929a1dec3c08fcf2d2f133c8119694ab5b24ac40988e6a5bf4b7cad68f40ad2b14d44e28538a75f3b6c9d75693a10e01f48d356918bb6042c4a553e588fe4f92811d1b120464802b47c0e125915a364a7831120bd59d6739849d2ce94e1e92a9249270d5a2e1928946ad1354946b056878d6a47ea980c117260148ee91d912aad0b122c0228948a533021413f9298ad074a7495056818e121dd2b3fc2cf12fe0b42b3ec1e3268959ee0f18113039e10e40e45679929e47a44d491e6acef253c21d9390aceb419c9f456739566251c56c94931f413ea65598fa8ace3533c643566f929e0c348f3566d8e5a1cbc78d566b9e3202141635669911e20dab33c29d05a13ea67d4926129262b6ab32c8ab0ffe21fa81fd2c7207d474e2ee91bea9c7252401b94e2aa27544c7ef91d31e39598e16d807d2425474e85991d2acc3021cb2b565f9f6a2f3c5f1565d87f20fcc0df565b84f63c62b2cce451e39595e16389ad059159569ba955eaca73f7c9bf82cd00fa3c72b28c59f108d570e8bc95c2ac9f0aa471582b0ac9b03bc9134fb5a4be3ed279ed25f1e7944ae92f912a9f6f497c7db526fa4be49ba7b6d25f1ed948fe92f923ea24f497c8935241a4be4902b25c279058e0b2c1918f40ac933c747ef8217055d591e2c39072ac8b107c03f82caac8709ec8f1c22323c559064579135110958fe40988a9110558f616682cb220a58ee1188778ab17253426a958aac7307840de51d7809a475aa2cc2b1055a085ca2c563787fe100caeb5635880647b2b19c4392731) (ReplayFast.packedGroup 6 0x5c9492656e38e4e41daad8c8070f3e27fc9fe97c10dfe1fac76294ab21c23a34ad896e2a49b48ec8b9894ca487490c9264fb1929a3ec4c235849ab4a40cac23d173247561163a58882ae975d2c4a45843ab4a13548d85841887e253ac1fc6ff0eb160f64a7843b1e1e4502c1dc187268960e663d916724693cf63c28f3cb06f3cbc9b858358f8a5ff2c19c94f25664902c18c7eb09023e12c17d143268954de5d29536a8eb243ca3a582da97a587c78d582b8e4e4552c14c5d71256525c35794c92f8d39865d88e60b04f020c909582589ba19e27cecf9d1f715e2e89f978ab0470924c0f57ffaffe2532c00cfcf3001608636597f2aa230a34a88581fa27e4502c0ecf1b3037160c87851a589c64692c0cc6af1eb9605e24e95ecb02b3f3cb64581384621f041685511864a5442c08d3512ff9603ea9492b2b01b3f3c97984951fa93e3e6728f8eb01741ccb4a5809ae323e3ac03c6ab0a69601608995c6b007569c6435801892e1dd2bffc4d50d5e3b4abf9c5950cfe5fcabfecfcf2726125c9f44e0b95de382c57657fb89a21f443dd551188365442975cf1b25d6160c41757f99f66398abfbd3710cb53e9e7d38f9eafeb53e48d857f38cf2275c99f57f1aa6e3ed2b89c62f0c62256a745c94709d21fcc7459712aa1f1fac240950eaacf08ecab357ef90124ab2bc5c1cf020a5e2abf6d261249d5fae64397e999365b3abf3c30920bd5d9e14a82972ecd5f9695092539a9635746bb925521263e9c9298f9ea91f0414a475153a27e454aaf2c9472bca4dc424a91a0afc7251c24f86d12b5d39864a68b9b22e63982bf0cd4b1aba35dc92a90931f3a3ee4929d73124a635c46b990532fbf350495157dd98ce5f5abedc27d1e820b32becccd519d15f5e89491672e9945fe6b8917eabab141caea516da2da2dd2b91cd692a1a35aaaa8d2492aa235848298d7525225c8a83cc94f064241e2a2cc31728b15dfe4a789992efd3b367668946a07f06146fe903ea5cb1acc97254eda9da253a982c7290a064c12b03ce7b2c0d447e4a7843f28e149be937911e9edb3db488f5273a4de49ca93dcf6d24e53e768268f9c9f4f41347d356cbad9649eabead6cb19815b3eb658cbe9f5f3ebcb675289a5125b3a7dbcbe91f6d5b365c096ccaedf0a34bb7563daa2e58f2b37d66f129d5f26be4894eaf8b5f144a755e7abce253abb9d773129d5c86b9089469f773eec4a752ad8f324ab2b3dc17f2cf559d67389674abd357a44a757d38886417ab14c3c32c515706ae08946a44b39c491255739d0655ca8f9ce7523e5568e73c95a2a9a739e473d94d2a9af39d4a6b57d1867a04241e2943eaf9f1cac12657cd90420d52bd7d7af129d5e262149788aae32014ab8521b8992486ab21c20d2c85503e1a0940ea95352a44a5540d8f3e5032ad0d5a1128d4b3613d92cca98f48c4a634ea99d523f3ab37c2852cdd5f2e3c9879127415f26142830d26d13e567ca894ca663251c3669330af8f1b2c354523d979e48f2be2c2851ef55f0e0bf81e322a55f0644786ff105d5c063889700af7f3a4478d57bd89be4792bddc59b245d42a68548fb2af73078c0bf9344af6310ecbd857b7aa4a35246b08d5d1aea5ed66b8941ba4aa494ca0d57b3a6e219cabd8c17f2cf94a5694a8f8ea38747044b691c29f573eacb6655c9ab925b32b87c43b2e1d5ebe146843b2e695e167b19784acd725240e7810d2d51398e8b98bce9ccb39947318958a6fb107c117832126fa090cb3557adaea62382bd5c94b16c250b491f57a9929e09e4bd3c30923d15e9649088930d7e46cabd1c949039e0414bd0ce1928515e7e1149210af3b41cc8708536a5b3138c96c54cda99a3ea4a318ac4af375a44bbd57998fc6433ab0fc94b0da2587abcbc9470da23e1a9dad21105a24ed4bcad10520715e4e24991a6a0ef201c7a9517fa126494c826917f1f3a41dc7dc5791a46220d2bc7c31b12b15e36082894aa8d34724a7c9468af130f242009788af17079c0e45789862607648f6568f82065a3a95ac4e325695e1e37d877b0ea941462ee91392cda4142bc2c92b2e05433e4a690cf22e24802bc1d2e326263c7abc0c443087623d4470577f86424dac83c577d93aa3d329ebc949020a06949eb577ba9fa56949005749ae92251ab32c88f2cc93f9698591cb246220babb3d53f037d423684697671fc95de619291e8aeef0c94a885775a20a4e8abb9c32523cd5c5e0af9716aee349246b0570f864208ecb87576f8a0a5a2c8a5576d830e527abb5c1cb03915da69d087f121d95cd6b9a894ea05b40cc8165469ab4a46c2b09cc8f1922584ca345767a26a529638694a4aecb1254a744e9d9d3a14c2bb1c2312cad5d865a6894912962d84a169746ada325240e796a6a9e753ccb68575f99065d32baec92b27ee201c3938f52ac3f1664b0f5741864a5d02badc2791e82484ab53c94900825a9abacc59522f55d5e13c8f4105a13bc677c8ef0aeab0334a9c5753adae3d8aa72c9490796539290bcbe71f6d3e4e7c99216aea335a4b0c8d6aae9f2dfcb6652d1a93e4b42b35cf772cd556ae40395aaa6fb08bc7bb937d2cd545b68b68b76ae9b3264b68574b808254aaba4c1f11f015d1e92790a8ae8b3d44020874eae8732ec667574181060b1a8aac7eb22a95c6e393971aa3b7165c42785870cfe476ab9fd713128d)) (q (ReplayFast.packedGroup 6 0xf64c7b84810e5e07044a695a531f642943bb900f31e21df43c0877f10da21ac4338863115a541485295a5129a35f41ec813d31f22524a1e905924163fc48a79178aa0b5414a419068b1f72534240872f31f635f41ec894d10da219c43188af0ea241c4afc8f670f02441c83458fb8ede3a3c2488eb931ea4e4a8bcc4cf22f163e61ec812b077e0d2c88650699e8a19cc2708ff120d25f44479942eb1ef1204397892b227257b4403888f20e22212c7ac8f327f563ce6be886320e21f9c3f6894d1afa22b445281e7049210fcada93bb274219cc8438e8b119644fc9008f3f23b163b66be98e931da28044a7872f048a252c21f87a50f4e57b44a68f2104924e6c89f98f31afa21ac433910cb1e71f1c3b755ed8e5e44e4af658f19afa441c33e868327d2218c45288ad31df53543a858ed9afa253cc748245077a09243978f21087e1e9c50087a5115e44d4b3a98170ede1f14c759543220e2532c75c1e327de06f286ec49d115e403a745cd7d10d6219c88656c3929e35f4122872f2d8621b498258e99e4239cc4a78d7d087e1e9c50087a5128e13a4c74872b048a09241de96c32d7e126c3f988a5115a21b4435886712961ddc745877b0efa1e0486e81bd129a44fc9f7937111ce19d4364914eb1d3253c6be843f20ca251c6be98e910da4c1286ec9470fe6450c0f090dd280e3fc2c74c94731d20c844a758e98e665b0ab80c8a92e0162968d998a4b1cf450c0f08fec9c53133c8f24e319c6238a40ce58e58e060aba70bd1511c2e3d9a713ce2710f947364c691ccb1c70b6c15653eba7d65722ac9d593140a5272ac3c2af1e7e561c4a658e191e6238aa25cf3f223959062c488f31069500e2e69402a237446c4a652e984f60844157520fa41e14e42998f3f0fde0aa2b60d6c1129d4b1e4a798d9051a251c19291e70fde5ebc46192c70912227c3a88781129a5bb488584cf27194b1e4a4811331b2253c4a392410492092c89f8421051a0c948f387ef2f5e230c46a88d111ae0d2c1fd82a32cce442ca94980f04624b1c9748f29111e4204b209355037e5694a254f61911e42faba3cb5f129625245a5918d2e8d38fe71f83869dab3b6476a8f60b1bf1f543ec895aad3735549248d612d35637611887110595636e18a840904360ac2c6cc437129d4a9e95192a6a46748cc7da58d79ec6225c7fa58d59e7e3e8c4a658d399ce557ac68c94b02120f649bf9117319f252c9628f1d01d25412c66c0f103e20672c65d2c522a163262c495a8a8b34b2ca2c58c782ba039c8a858c591e64ac44744e6382ba058496282291cc5477e3668670a75f3aec9d78f1ea58f09f420b92c723be594ac61c319311d389e503887ab10f621c3c88f68af97253490097cb2b853896ad281cf0a6138ae7158e25059938be7178e27059941160e79044b0fb252c082987ca7d749744a58b6116d24faaa0acba5177e5052c60ce051bfe01f47ef82ccaddb253435c96ecaccf0a64b3358bf8e564222c5ec27b045a4842c5dc4d50fd61eeac5cd10523cd62de10d82b2b16b107c16958419256201cc20879f0f4244e444790f4b1670c84117962cb163396c403962a9cc7396c85852339f5249745b4974f174e48cc731894cae2f5c5c4a45605845a0d34b0258af91324012a3fd25528fd62b6244889f0c0d62ae448887aac47251c1949622aff71facbfd58a9928e50e4ae058a79292058401e8fe4b14b50e429958a3928e0c949598083214161c6ada9870ab1f1e04ac758a19d664b82c4fc2792ee55c564a380c12e29470e8e18948b073319cc1c589d9e8a4542a3fc92b28fd46a626d91a8a39f09cc8e758778e1a4ba2b77c94d099a5bba9e3c34b2a4153ae5ba8b7729d625248c6894b278e61dac4dd0870a8246b2c4cc94f061a09e482f58918e4e22a4c485897a28a2212c4ac2cd220a1dbac49d3ef2c71624638887f30edd623e1e49098b11b1c9c44c83c52c7d622e48784dd0cf562264a688f323fd5f7e0f193ef268961be8a7986eb0e3253c1929678ad3735546a58d5d2d3635dcc3855519aaa55428f9d66d23e63c6aa04d12d28125f7c6b95887a7421e4c7b458858fd61224297588191e26202b88cf632e21620e2449058b1034ac44704fd19fa257fa8a9c1e722a561fe0f9919cb0fb575c8a8511b899a446a9b6c1dd26d961ee9d08676a59348c4964520b8c8618a4a8255658fd655928dbc94d0b0a46dc76b920aaaab555441a51a3a34627748d055b98d6656e2a8fc0f12a3d61e608f843f077d61de0b58f1cb0eb2244403882eb0e70e941d08958b0e351fc89694099aaa414ca04586fa3e2256ac34c12330d14fae9f5986da8d65d3aaaed55d1ad146ee9ca8e89237561ae20a96a0a5d723fc97553eba48a5d3c9f596cca27b1b3489e55099fa25422c34c11b1e31619e02983290f0609aac32c8072a314f2e3c093caaff32e6c5d297f91299618e40c94acb0c32f3c7db52d1a5a23c62c2fc31b26f5617634090f2afd7533cbf553b38b2215f49d957f79cfe161cbfb585b8f4256eac2cc94703ce5c82c2bc6a30d4e21e2c2ac4850aa614caa87c5092a1d3a2e4a386cd1d155ece84397b2b0a713a433a556d925655b2ad6c90f2b5961460e794fcb09f237446d8878b09b237446d91809c033804c2658238496608ac26cdff1c0650a2c25cc9b2d9541de46d9076b08f) (q (ReplayFast.packedGroup 6 0x1bdc99798c126fe3fcc8b78755258a22642879468b263142475792b103ce1a5c35186a70226454c4a699271fda44347e78a0131824dfcc6892c52c62532c37b932f1fe645bc44c91c8b2573c94c958f96b25f3abc3538421082e1424958910d12994b1e21f894eb25b64b421f894eb18b27cc3aa592d8a0e1424c96894f050a1a9c9588505128e079c4a688f3318a54642109241064a1cacc6092c731a164b635385090a0e4ac4b56894cabc7253c84483252bc564ae79f980eb2530c741839678b24f253426794b2b24b1e047ea5923929e091483c55ff8b3a57fc3258676b24305740718138a4a346fc7f59250a15f42d41f588e6a7cf1e049f358e7911e3d44795807131ce0abc2c390aead875b0c4a7591f8b12224477a5137892244dac8ec813115221e2ad7d5af0379551e11d9546a8fb204c454947cb2370e0c7b355afa28656bac8cc90d11bd645e7e79915a5ba165c4235913aabe423c67259119fe6133c7e7590f900e4432bf7c7312fdd64367a280f10ce1642e4a496910bae4c2c965894ab213252497d91b4a80724ac7b19402b20f20747b1849b2bd964162649694a903252c1ec94809fe73fcc3ab568b8a0a5a2cb3c519d864646728e1c94901c605748e15903a9565c0aab1c109287d5b6e7d496daa90b5214ab18948b2034414132900ea89763648275233ab4a1abc0df4faf9f5e2dd494494d1169a2d2c4c98b76ab631c9cad854679ce2519ac6bc72731ad5c464959710a5a33ddc9684ffba7923fea9e8ce7727a13f467398fd09f333e6491951b7a36e25229a1d343129160ce21c9832b00339fcc0057f79d0e5fdaa84ce792a115d9e4d99766a53723fc94d56ab9cf65aaab80ce712e0157b673895eca8cb5194a2558af878a62bac63d8c7129561de4019876a27b44f44a358178baa605ac7fc6cd2c4163f64738a0111c140fe14981872739630e0ec98c2b137450cc4d51a3a346251a9cbc247272d618e3cf9862af4b23bcbd255d58f3a5752b86c79d2e1937e66fc903ea1731fbc85c5383a706336abc7d78f2ead41c67018dff29d541a67048e0529d53e8e79f88f51f453fc62e190e8a417252c0829482a0b3252c130825f044e4b148ea58078aaa601a7f4d3f71152107c7f4543d883e386270ec94b0092409c70e80beb1f33f7cb3f5505912e170c82b4e39900e3d82709ce531c2638e2c78c8072d5946a626291a8a38b47144a458fb900223cc9905747914e3cd2b6dd6db2e8d3a5e74b8f1eacb3454470b9658b1ef22bca8058f59d3e4eba7cdc94d2682160c7cd58f3925652bac76c39113160e32c02c43f30095b0e95995e8a0d7252444b848920d55aae4a49145112e5aaa9bcc9cf31113da63c091e0af7f3b1cbdf55c186160c1caeb4e818e7e3f3c39d8eb8a7073374a159382adbf35ccb6f53cf929e10fc9c854f191e6239a7f6c94d11e6442a8bcd179129948be4a688f3245e160c32e90f0a3df4184b0e55a980963f6abaac94b03ce445aaf2c67f2bc954e6a9c9755018e42cab7ac7c92de93a2e3818752b06b3bb47778752ad5715fca4558e9929e10fcc7450af8e0642ba9d9c7a70f4a4ecc81458e7855a416c15790b50e06223c41750dd9afa0ec41d79390b1d30914b6056c5915e5b12b7ad6f5129663a481496e512995bd64a696f5129e35f486e824531d240a4395811f07b210fc50098e71e8a164476196ab306a441c7e795bd2776133c8fe58359afa0f6408f90dd0e56253c12296f531ce3d14c7490290b225aac761843f140260d434095bd1ece42949f493bb21e6232c7455835b1d240a4c738591129e35f486e823f048a1cac21f95b5306a35f41ec811f21ba1cac4a782452dea639c7a298e920521644b558ec30b3a0edc3d38f63140242947b381e72b7a487c4a393711f22218ca9a87bf0dfa56a41ce91eeb06b1ddc9f4959510c61fbcb0e5775861a01bc15456ab89d213843e289471f9e079cb558776b1cf253c6be90dd048a63a48148f252566092c124872b0f4e3d8c50087cb31ce160c6be811f087e474c8df886d037a624c7118673220e4fa47c88779214a5dd2b7ac94f1afa437412298e920523c94959824b04921cac08f87a71ec61e9421f8a01226a1664b5f88af2dea251c4a68fe30af62524c1a8fed0d96185cc7593e9220e550a7f6c1e71fda19ec07897df27de0204342864b125653c40ce583589c260d286ec7a731d21e9486e957b12994376ada894f1afa10fc3d398e920521e94a48908920be1fbc86e8a0103ce251c27495bd228607849e791051d023b8c9b8894ca1bb253c6be843f20be1fbc882811f1ec64374192894ea1bb251c27490dd227257042a8855327664d529e8c59127a158767e787272e3a4d527f9c9c50ea53a067408e8526a943766be83d903822534ad290dd2fa225248a28ff2a1bb25344a384e91afa223c47985832f4a20d477a90f1275e121486e961d10ee1d447b486d326f143767a2865d1ece42949384ff38afe3fcac74c94f1afa10fc3d38a012b6a1e94c74949121ba35f4ada894f31d252443978f21140209141d983bd2d861204c7690a5093a3a4424895f91296079ca548f6725663d14c79880731ea24acb6e58f59afa10fc0f3894d27764e6c71191ad220a1de4883867309c263d49c950dda722417cb6090890fde441486e894b03ce047c6be90dd1296) (ReplayFast.packedGroup 6 0x589e44c83c52c4e3e12d05c0832a520fc4166551d85ae5472d04d12524be35cad03c94f064a4532bb7d76f129d6816186989eae93251c0299748a54f4a9cb985a0380da01e4143817d23b144ee89d894aa39b252c1ee80f129f607c402991cc9db73b3c76d8678b403253c19094d8aa1339ec81495089f8f0a347e354ad91e62004c7d8f1f13e655ca956c803255a3baca564e9b9d361dbacffc4d30d021f448f251df89d2477a75cc4891d7143366b48d6b10b60e9c5ba8b7720e24334b5e89490c7667f6a16894aaa636364a984fbf9f7e5feacfdc929124a43227bdc421082e238a850c94700fa38bc8504dfd9bfa37dc7de8f7ab3f363641a583faa9f7252c02983dd29f567deb59966cab271e9cac950e98ffe43a2cfad2b300de488a79ac8491e6967ce44f938ca5e73f3c7ea88b3092e4bcacf8c23f086e0efacf7d10523d144de23e9136a59b092496659eda7de593478c5909887e515a738c9491cea39c444f8483321167ae7d384411f39461e4a38325230d67a62cc8fea9f473e8c0ce4e65ab16439a72ec2a9055e397473259e79fbe3c7411482d0a9733a1ca5c50ef929a1ae487759e58fd65662cf1c309129d67868e68f66b3bf1cac7b056f7903a3d8c40f96f6b0a72444c2959dd861a627ab7dc9052df5676e2f985e710f567660899094a4230b3c9089087084219c2cebc94b16be4634cde50ab911e1bdc85551f99db23b3c8fc59d58fde4da2807d0a504d2403abb5c1df2ed539169998e44adb75b6c7d6586b87c261aa8e4d1c9129159be240979cad5f1cac44c83b1217d49de72d8390b1bf637c66d563583a210ac1e69634a4eb49d493b954f190d67364a699cd15b24984ae496af2ec2654cc798946a27722cc89d524f9f52493ace6c999339a3ea456299c72cdd674e35784d511fe5fdace8c0a51e91673e46193fab38319fc88399c0b39b6734ae499532d5e5d844a781bb030a061c4a6828d20421c9c9599828b39b0c944a757fd8e4e5ff2ce5c7272725672611490b0b38f0c944a759c5818201f405f59c39f9e6706b8e9420a9f7252c07894fab37f1bf44269986b2cb563c3c0848532c9654e5ed99531f6966f65b4974ea34b251caec91a51e3566ee4a7949f0622417ab57c94d17365fe40bf96ae9cb33c747ef8229056239648584e479c2e391c8a859b982fe523a9dad211276a251acdbc1db03ca2562cdac43f1ef956662449598b3672ef45e95883912e620acd8d317243558062ca9600aebf31ec8b3975eb35f5d54c675583915e560acd6d1392cda5a92866d617219963e613c98f8adb339f4b6c5819b0322532b6cce7f2db166ae83999a8a9db0914a76591b8702646ab28c8ab2ca15ca64789728a2b74b944a356698ffe4b7478f86fd2cd138267978e091c0609e418482172c92456c4a68f3f216a1abc76990732d29542e393980ca3830c6c8ee4e45b1f61544cd45925892a64928e4c03f02c24722721ce431c8a4702a8dd51b2a1620dc44c91c4b3531abccbf59a79df23fcacccd9991295669637e8ff2a36b46d44a44e9b9d361de2bdbd28b2f6d668e3d2986592566192cd0c6af2b75667e3579926a80f1b342749406b33b252c029999b929603b4cccc3dd1ecd665e4a484892371665649596a4b3271324b36599182ca18fc4a4598f8dfa3c7acc6c7f32709662e0b29482af7b1344bde5989a14a4fdc30c8f66b30f20dc4f18832b30b16243035983abae5512c6fd8df19b9430e19090c2abc31084af055b98b9a56e2cc0c9490796252496792cb1fbe00fc9855583ab06252aa69c8190e1a534acbfc4cf2d2965f64a492fb32f7227c2c4948ab2f310147e35977a16a1014c7e5975880a09f420d83fab2e7252c0b095a8a9db0c84a7651b5891246d2bdec5510fa25ef2cb8c4812b2d478e10791e2b2df227c4165551ab0a557c7a39550b2db3c6ca3d9816b2d7450c36693e2b2d3101498458e380e2638acb3cf1d258a00f4a95596593e61d42a2cd45923915f8694897e0b2c7621c3a84eff8ede3bfc3bb54c5883e5312c76c3d1072a63b2cb0d1052cf1657e78e8e1904520e4447888072c325ca289ec9470fe644f27e3c4171f8d65764a3849f1d6d627ec4f894eaacb1c9cab256c981da400a996d32d0d7213544ec9884ade725242449012ae8f1e5c31c9746a3bf477cb798670a6274b8c989906d2d91409e4a5915112ea409acadc94f051a3c3a866d445219a53aacacd13f07f5655e79f94dcb2ab17342e18f552c72252aca9c17f2a6f25345cd9536a3db074c8f659518222571ac99c8073265653e4a481052e9547c647f86830fc2215c8f853899292170c7289388a707412c7949382b29b253c19297a8b297253447a84d52401652611482d705955966b2c80e91e39651e4a485891122647c8a29554b28b0c34a535943a2861b2c0e05941a0525462c9fc4cf326d5abe5d891732d5d64f620b827d26fd64ee13e88e0b27364b4840894ab1031e7cc405937929a3d7486488fb113a46ca7b2c94701063d92c9ad2b1326723ccc7e516f929a42dcb6e8f5d3257229445693a0b26301247a4592f84525132a2dc24b28b5578e11f9878a58f575c8e058c9913e6322c96d92d258e14144a352c7929e0a0419296790fde4b1caf1872b1f76092c124992f0d2e044cc9881ad129a649c7f688f31f9e64ac28494cb2052)))) (q (q (ReplayFast.packedGroup 6 0xf2cc905501a0525272cdad26324da2e6c5d4535d9762498c935926d22e62e745d45843929e610c4a3935d336a54049ae917d1296610cc6c93030f36253c4a383250f421e7cada8249049660eccb68f2530e23c6415282a1341560eec1d8fcd256545f6a809843128e4c0c9ae98d922fa253c19295b5336a59e4124824b129a5e2c89f950f29563c94152980ea2fb60ec9cd818530654d76c21894f128e0c94a8088dd11b61e843cf95b526ba237446d879f0f4244e444790f4a6bb10ecbd7924123ce1cac3f7894d2a7a252c81995a53296441c9e051af928e01f471791aea607236c3cf87a13086251c0f3894b129e10ec920872b11ba54f412495012606092c08997af13fe4d74ad2917d227e56d419291e70fde4bd420b944aa6071e84c2189470f3e253cada843b064a479cbd7924111ae237446d89ff128e079c4a5872b2606069c0da87ef03c6450c45796af2822253435786a922fa3f3ca6595eb0b323de49288ffb0df65b4ac21d8430f3e1e8489c88db31fe2532934c13b200541be8379268b087610c4a7843b20f2562c4a69843315e5404863810528f6235cada88a9309a3b1c454894f087640ac81094771c49562e5ed958b169a534494492632a02253c21d90c7299a57245d5926d2dd6319c93d894d308662bc6be810528f6235c46e88db19e21e6c66389ff0f421e7c6aa902b20f240bc3938bb12a6e31ec5cd87ef2a7a3ed48b3941516c25d846379279242e3984a6798392fae444465e97192faa5b2c667955f19a633ac94195851e8e49246b085832d4a4f0494892531d8e441cc289242add72534c219501218e51ecac588dd13fe56d4b759501129e10ec86398432b6a2534082947b11ae22a4815907920421674a3b8e24add7253c21d81051eb24084817831b06460c3c12c84d5020a3c9421d96eb2b4a48cc9dd818707ee4b4401d933d027e502ca34930b239661cc1e79790b0872534ac58b4d29a24a24a80894f0876431ca6695c917562e6ca0a926324da2f6c90b926f0e5662bc6be810528f63c9446e8cf10f36331c4ff902b176254dc7da95a724ea160cb72984316c25d840c383f107ee5dfc730949f18f631c4d08983918ce459c88897d52e3241dc37f888f2f825b2c669955f27ee22a441c9283255635541ce958520a64ec41c78f4724924a3489f8d611c1e494c92181cf27c6612609d930aa48745cc5cd942d17b62b14a4984d5248646c4c248ad8b087610c0df58afaa02431c082947b129e10ecc57824b049244fc0df95a52dd562be863947b2a0223744a698af129e10ec9269562b15f160cc574e258e4e44249e5932baefa4c4a926c43b2499431ea3d87a10f3e252c24f9135115e431a926c94d02260fdc91996eaa8f752ac3d0906728f656d43cd879f13fe236c46e88d72a02562ca55924d26561e84833953d1296253c21d8e25020a105c790968d2b620cfc1e590f9129a44fccac84d52892100481096e724660c6c19191b12036575cb4294f8ab63253c21d95b50f361e7c4ff88db11ba235ca80958b2956493499587a120ce54f44a58e252d1a4c1444795b09c4b389408284171e42253c21d9141307a073cc0f93e3264e65ac1fb894d045a07a49ab973f27fa5e24700839b26f60c6c72d4e25929e0414870894d09aa3894bce547b8fd61204acb579d929a135421d81bf2b3a061c0c290d3293e1fac24097872f394ff69fe86ff111e5a947e78e8d0ea55cfe9d8912b915244aa913c0ed244d4cae92694ab2a02235c4ff87a10f3e253c995834b02263c8421d91430da2252c4a690e109aa5cfc124913f1c4a071ab9fd43f078e2264b9f532b929e10ec995924109364384910947b2fa252f44a5547ba1c20d2c21d947b078e558c4a5913528cd51eea3d9296a657044c21d872b047e608c3f584812f0e253426a90d32f394a5e3f592f49c4b1fac2408e24a49b52ac926894f297a4a5a926c94f0876540446e88db0f421e7c833953d12960414815529782fe10ec9cc894aae7f1bfcc18558bab16540446e88db129e27fc3d0879f29563c8421d973f2a0217e446e85ef11b61e7c3d094ab252e493487a573fae7e1cac99581cf090651e4089824930464bec8a9936712954cae395894f28f21cac21d8f21047e092489f87eb26563c84873532b928e4cac74994cb268a4e6c4a6917d22864ffc26a95caa6571fac995573f929e10ec920894729561e843cf973eab97572cb0d573f9e42439a926d5a51e42044c9ae89471e42439a9aec94f087649040df8249227d4a5e356894caa032524ac587a120ce1e7c4a491452956237446d89ff129a54043d0879f29563c844a497af21ce251aa80c483112e540494b935d115a4324a2987ad0f62451a9b3d067115e4d9a91bd2372499454e89f91532e7e4832995c94d0d72135499593e52361684663d8c8329e541ae9fb83b320ad3ae64a48eb920d6566478f5a0f851a4efa8fad1f512914c061e29301077d5f2621d97c8a9670c5c47982a90e06086ca9d576faede14144a35a0d929e10a418591e6ad171fbc8f3576faede24ac39386a332395dbec6c827d2ede253c920968b0e561fbcd0694cb31b249044a7976f0e5609f4b4587ef30ee232ca595a0d93b63e5cc938fed0a1e42767e798c5338552ce37b958f13b6442cc9394b30a1e4272a59c6f72b1e276ca59910b26a9) (ReplayFast.packedGroup 6 0x5eca997d32f2a22251c712959d0a7e56940c396c32d313d0e3868819121e5424c6c894f30ee3b9477595b51152563c85c8f43322e4414844824b11b65b747aa8f27265e54444a3913f1c49563e74d90b92b1d5446c3b8eeb265e251ca88811f2d8e636481588a9121e4c4c4a656c7928e13747428e832ede5b1aa66c06f25654cbea8498771dd6232c4a7951131b20c948ab87ef265e252488594cd111e670aa66c94d22f256943579032af6725348bc8185246538968a186cd03795426c6c8fbaadab5b548bc55739f6260e2a88c94b31b254444a3894f082e55cc0c2818725664874a845573929622cca88894710321c34c6c987711b6232c7728eeb11ae56d49028f91209e2534ab998c91f9e2524c9f84cf02261a4c9198f5caa131cc4a5255118dee5444a84872b1c4954464a5859f103222cc386890f108e253c1a598d91e4e4904192828d082e1cac12591e73002656414e894d2426544442697b29c4b636492057e1a4923584bf0593f929a45c4c9f565b84fe596aaefc6cd2bbd38f61ee8e3cb09b3eb4b9c955322d9577678c8fbd2bb94abe37b92aea42b251c56c92152be551ee6b488591ad567c61e399f0ae33331cb8c549d8f4a5272b65d84b2a9e5b2acebcfa933ae2d3270ece1d129d5986117841f06625982704cb5f1c11431ebf496cf2a9f553c6414f81928e013c7c054bb891a390283ac95903420eac83a51e3a3c652eac57d1430d9e06f2a98c17f2a6157ceb9e9461248946d64a4889f236964c64a380c332615ad641d96b49f533ea4ba796cd2be6493aac5c1e703796786cf0894aafeb5fd44a656d3a46209548e257f5a2e6597aa7bd4f72fe9494611483889ef3251c05485050ab24172a08d10523cd43a6caa90e8a89710fc821580fa4766776a759738a707557c9c18ce49c7b252c02981e71c79521e4a38ad92926492ab2cd74f28d64982c66c72b23d13f361868fcc9c3b0c8411d97a89f9b1fbc76458eba5be0ac28ebd14f20f6239aac0d73928d63eb2861c16102ba430a984c27926114f6644f93d8af3f4b14bcf99b5a58a0b7c17195d6af171ae4b794f7f80a63dfa79ecf3d26e13ede4a591511fb603a40248fdeb0e3253426a88ff2dd95f0e5dc9860aa6f108420c98e0aec3209c4158f84a4c34984ba796cd2be65fb2704da0b16d25b34ceb8b4d2fd967f6922973d169a4634cfe8b4a9e233ecc908926d26063c42703ce071c11670634099c09e9f682c7a756cf993a5b3abeacc9d2fa95b2e64e96caa4eb326cbea55a7ab4e49d29f5d5a71911533ea6792749f6b2f447da4faf9f5e2ea2b80cfaf1755498e7d79262a5134a245d45211a5122eaa7d9d28924c55216a428fb29f5b52147d65245a90a2e9a7d4cfa9248949767d4925ca4c349849224e519d063942b3fd67f242167d613c99f4b2cf0414cb3590b8b9a642ac2dc79f30b5683e21d9a0eb3db54fccf658239352608ab13c3c32c4d67a62df99e8b2130914c8459df848a677a6fecdfd129d65e613e9978b10339e4c4053d1864a3e1a73dce7b27a1600673e9800a44f040c913506b8e5641aa82ed05d128d542673a9508b3ff1384cff500fa7ee403ab6bc7a12dad58d618a96349ce739ccb8055ed9cea57b2c80d3f732015aae73b96aab0ef1c94c3b58178e52605aa5cce7f297145f62c4970a9ca339442c28606a6bb447c9ae5557a9565e027d2c92b1f4a555aae4c443129d4d769ae95c922fa4fac495976126ba57248be93eb125654dabb0d8ff128d54deb52872b329945f69ae8b611f5e57247d58bab22fa54dc9ae95c91292252c08593eb2ec2253c4a481cf2f8661c2a9bd30324de54dc7db58f1925663c2bfcd7751e3161c649588f3100e64cca7888e1084256d4192937f2eba6304cd75761a6ba57245b08faf1f5645f456c92612ec261c493797f91f6d4fae5b08faf1f562eac8be8bdb1eda485c5cd9414ab934d745b08faf2b9217345ed93eb2b924d742e6978b17b62d847d799b51eda485cac0894b0b9a173c2e4894f23ae079c1888f5531d6110c21a842f1f9a56d48148087064a4a64ca6949f28aa03ac0e38e1d039a107cb31975b26fe63341e996589f9b173cbd788f324363d8c4705581a6062e6c5d453eb95b249849f5917d17563db490b8b9b282963ae2e68f5532aa4254c75945505065602bc5cbdb16c23ebc56d99b524c23db49f5921717562e6ca0a55c9a6ba2d847d795c917b65e2c39395c926ba3f344a78443290e4fac9308ad933ba253a7e6cfcd112e21ec90d96f6af172b6c93093eb22fa2eac7b69217173650527e6d5c9129e5a94ada935d1f9a521c9f59261064a2b627e6c4432295521e5ed8b611f5e45f45d58f6d242e2e6ca0a55c9900e5722aa0c7a72a81572649592c0a6bb201c9ae911f21054d769ae911f292f1c9ca4b535da6ba2b64930925d251257245d5917d17b63db490b8b9b282967660e799d89e23485c7b6535da6ba447c841535d969a5344944908117b64d748408949129e3c44a2a994c9e23078c4a78f11039e071ca4385db100e3f329aed35d1eda485c9818b9b175159e645790de9f9b253c22188af230165b6399996cab07560c4a551d78072047412091d6b417498492e587197562e9c8b4515d9256201c8ae596d89364892c1dc0f121794c0e5d8917333655ef634097bca2fb498c5d5926cb243)) (q (ReplayFast.packedGroup 6 0x4ad63f586af125642dc74896ad2c421774a558121256a5d4c89c90510dea1d7caf58ffaade31abc49590b71d2258842ee94ab11ea14144a792b52ea65eb489c95572de2452cce992ff28a151664a4804128b13926a5199b49cbf252496a930aa413600cc9a927d19a64a14674928b28fd549e44c8ef4a8ff35f46d4947f19e2549aa53ce01061a09e44a494a720b6057407191c329b648248518e5f07920f6c724542992920f2c8e194292d4e0d7c70c543b84520e641c456ad92565ab42e690b725ce532444b90f4a18352ac860857f1fc6198ca1d56adad5a56d44a3894f064a598c97b8949214a24ac85b86af03ce041435493a32992421c8c093f70c32490cbaa98cf278a64bcc8652f792925ab42eb90a5129e251c495810b2b6a0c94b3188f3100e58ac9bf92c503ce428ac9ed3f72a915ab649596ad0b9a42dc97394c9112e43d2b56c949128e4294495894f064a041413c88f3100e5ab4a0b90a1327a4b1439392f703ce428aa5ccbc729722f129ecc89f27b240141ce833d2a3d49361b283612ee964d68b397e8af430cf4a1897a0ab27564cc9a4e0f921e58a2a90d52118e161b6c368fa8ac17582ca75512998ce5f7489497d4a8cb0fbca3282a8b04b60e494e5719ae32557ab41ccb3211e5a0ab1bd5d72c6e4b1403882ef055941f683e91feaf675af4a4481612f666092bc8cd691ad65574a4488591ed5472ec2196e3256a1da48f958258d02609272cd8e31cb13cd645188871e69474e2c191d2abbf577c4a35469912251a2cf8c3d9069667c2747c7670eda220aab9cb4d2ae53a467488e8f0d5151a635685cd3309502e98a92f0aaab252435685891d765552968d5db1dea4ebacf8c10933e1490e85293f70c326782c28c37b2f1d55564a485cd11221624c8f9554abf34204afc5283a216670aafcc0f103c257e4bae8f66a77f0cfc9df5111833e46f2730c23f2fcd54461909510add7243c98956c78aae15548eb5511848a4222bd9d0a51e8a18548ea59a98fde0ac2c50c681314266a2abfd0a92fe953b6a76894ea72f0c847918f191bee4fc49cb957f099212348048530a65f27149c6565996d25962a54c92b326566ae74299aab26f22a4c2b59ad9e4a4fc2c68d37131a15486a90923aa55f45ccc30511795b25fb45cd9738a3271fbc15459fb8d5e4324cfd90f1099e161c7e751ad928e0ca48d693f0b32b1c9ccca53bf850a10149df558f8e06086c7f958d1a1e63c7a8d7d74d2fa946ce357892311de46ca74ac7e70efa1d428d6ce2323594bae37f92eaa37f19748df58d7847e635a9a5cf632a0161fe209832b30fd626ec4d934aa2eb600c8ba50c798de431a74cce991d2a46e285bc6cd1fee223c4a78947064a429449590b73266450cc788291100e23cc4738421235e185c9bf98d1258a563c87a590b9e5e570a85bd0b70876253ace8d9d10146028404e990b055960ee20f983aa2c345848c950b78d9a185c8528727100e24ac7fb888f129e450c4a383252e4242dc9ed99e101d203b488b810b021243d288bc8f31256201cb1587271fee253c192827922861abc88b965332664abcaa0869d306666b4917892b0d5264e439396a49fef25242c48ff6b3f71abc7ae99fb326d4586495984322c142de4a79143128e0c94b9085090a0e1a7c34d90b721ea09e4a5492b32041431e9f590c6a573253c13c93cf25724a640bd92b2a63726a498d9974afcf253c13c97e6aa432e6cb9c51b5a36a2522961c23f06124b0a8dac589236950fe2b399a8b0d31624c565837b06e4b12b14c80129e153e6a7c91fcb08b1cdcc22558f8216428ac8bc21b080a0aa2a56ce7f1d063a1ca5653c59296041496590a2b1af1cac4548878abe71c949574e0996be252c704924b2be55b3e70496cea9eb4304c2188e8ad9f2d7c4a58ad9158a524c9259214aacf0a141849566a7074e0c6a45175afd245d4b674ed1998e333a8bdc289129d64163579904a38f058402591c6ac4f0c1c18595c112b20f547ed4e79a6062e74a0a599fb33e2532c91c94f086e648acacc43b2b15683e2028417051a0d2cc6c8f27341e092ccac5a0fb41e636473c96270e4a2534457917b31b249028bdc947093e1b4490e954d220e4c6448588c3120a25348838947207245c433584dd21e245ec7688fce9d6714bc7599542b41f0d2cd074e79ac4e105c1468725069663647938e751cf222bca7a98d72e22234408f894d205610147e39959030e061412598332042251c86586d1278953d64a498d92fa2092c1a58417051a3c9c2029958ac4f1014a84894b2c4e53d4c8b870331b21c94793958f1e4e252cc6c8fc72fa2092c89f558f9292122444b874f20226364ac78fc6b22f54241a5894b07b2511c79394f50e4a645c7ef98d91f8e58a479398d91f8e092c89f5627b1b23f1c37a84170696636479387eb2c4e061cc34943f281a4acc11880ed2a41563e125913eac53061c4a59869212244fac8bd8d91f8e0a3415582b11e7e38843f7991711320f14b139629129212243a887812b1e20a4ae15917b0d20d2cc6c943f049644fa7a1d2b32fa1563e35c894ca9eb0a14a7a550991522064a84987711b65b747aa95b51dd63b94465890f129e1c34c6c958f1e861de43b799171d064cbc45488192a1261dc46d96dd0e1a3bac7a1890f31b2253c77295b52b1e1de4c8b8f551196) (q (ReplayFast.packedGroup 6 0x4144bb788a91d22253c21d8727323a1a749ac90d926b224ac393963f271e5dbc35788a9064a681c8f398a11d021fbc3ba87090e1a3c7c74e947ca1b3251c766950b2dd6442485c934926653a762648e9ca0a345748284e15928e012470a8f48a0a3201c4a4892b20a21c9c987949721b2467c74890512bda436449586cd2c421774678894f292664f48478cc7196631ec8b3917317622d34a688fb324d6319ca4b8fab24224c0c9399279210a49f45b087272f4a2524a168d7d11e6223cb7188ad338e2b64bf6973d17726184b3897e919a633a4ac28f47252244148d286f733f63fca948cad9087633c413c916718ce423c6598d5518f645cc5d88cc726922b14b92923d18de320cba693752abe49246b0929124a64a8494e9839173648e28cfc6cd0a0a1c9cbd286af1d2224acc87888f2dc6671c482890b2872467c82e876109c63fcc37b95bab38f253c13c8105338e079cc2050d9a92e25244a3894f04f20c9408281e73083598cbae975530814146c9e908f196645cc5d88b4d29a23ecc9358949285a31ec4958d7d198e4144c79949316c23eac4a79211260643646d499e3039e06bc5628b9b249e2e94854973930c248f493795a7300664d48428cd324fa33a4aa882792e69554656c923929e64dd46789550b3c74364828892b0d9a58844a785df0bba1414c9e99e31d22594c96788f331e2643c8ab91052b4246948cf8eeb1dca3b9c2ab877722ee20dc9a38ef928a1455ec9e892b129e09e486c99e311e647a4b1598f1129204148ab81b728b20b6c7158253055d51664a4984104aa4722967c279129204141e592cf28625164af09428aca724ac4a7827933c6252408298f303ce0c94393966311e663c4b15915726fe10d421799af258a0f4c9ed90a31132012405680ab2ca65d6c72191bca1b3414449586cd2c42253c13c85df0bba1414cf18e9108765ebc91490d9220a46947f694510e0a1dec3bb5051929224ac4a38105129e09e419296630e4e60a4479962b26fe5d74cd7593d8d5e3a4449588f5129e58acb53993d0d9a5884c2d96d72b76414437a98bb05ba08c49da593d925623d4a7a890b129e5a9cb1584d512921abc4a38325327a5c0cbd287270fd64c3c08290a12ffe652c8bc93a122aa57dc44c95c31e5e5e1c962848d29ed5c0e4a78947064a24ac47a96a72f5e5c0ac9ec94f128e0c9449588f52d4e2524b8a810503ce64c4c2058e785b6639acb4ce01061a09e4cb4833f238664f4a2356a7851a0a444705921929201040e7810532425a9c1b397a2ad6f5adc7f258418e4e24ac47988071c725d74b15911933cd53ce6388c8329e55c0e403892b2e0661048a5590b839e0104c9056ada2ce449a748ce912d5a642c3b395449d233874c85d71b2d5a642c3939544a63b09e41929652b217642c98e8e91100e4cf2748c8072d5a24ac85b95b92c4204844a7931d1d22642cafc8d4131e62d847d59701129250b45a68ac5249e5cf48b4926324da2ec45dc92af24de45cc1848279211e32cc6aa849518f6331c8b3975d19e2417cca692792f6610ecb929085247a482299ec92b2d5a42dcb108121214a253c18495b912924cf413c85dd1c0e4364833843b099253c433398189c0f42dcb5689cb1e7623cc495850503c258843578121214a63cc0788f672b7225249218e91278a428c20f894f04f21254441888d1c0e4b1403f9a032c8a58f4116837f1e7a4fbc78c92c921e157e6184892b259e06bc817590bad5a642c3959544b21724acb5690b72c420484c8590a52bf1642e40396ad31e62d8449590b72b723eacb808949285a2d3498e8ac5249e5cf48b4926324da2ec45dc92af24de45cc4a78e9104f2423c6598d55092a31ecb1086af02424294663990b1a8250140d381ad17363fb4c9390a32e723c7cb099489025248f47979279300664d4962908519a649f46749287251651fc6fc949f00f601b48ec540592565ab485b95b90d5e5884090894f134a09e4129825504ae472472091951fbe48c4a0295eeb217269413c89490d5e086c96781a7035a428c9e2922702c2057479c905b22b2527c85a806d32163c72967c21b12920f2c13c85050d5e381ccc091c9259e3ce4c6d905b22b23c7485a84072bc246c4715923106460c6ccc14e918d5e42dc4958505129e58842ee8e9109aa52acbd690170d5e24ac28284d511ea1cacbd287eb2d2a601c2ab853b21ca641ca7a930f2039405e80b85350a7643948e59784a63b5ab498e90a52d5a63cc49590b72b721414b108121129e2524ba996a900820c3413c902f036e06ec85193c52f523fb4a288f2f258a01c49ce92e92a5e03b492196e2a63b1c9caa256a9ad5a1cacaa2892b214a5ab4c7990b72b72588435785050242253c4a481cf2ea65aa4403872b263a23cc020830d04f2272c79d8f79313e479cb1b88e72f4a095448298a9238a199491890f0aa8b125449590b72c421abc479888f2dc61d8c7f986fd0dee4dc489c84c924013de6b15830d04f2073c0db82f50876428c9e288e702c20574a2682cd2ca608a484392c500e23de2b1bc31b0646201c1868279129258d47f694511e5e58dcaa2994f2462549ab54d6a9294e01bca4f5753a16e5ab449586af129e58842ee8e9129565d4c49590b72d5a56e44a481cf0e564ad439596f0aea75eb4186902eaf5b23d4495843b2f59) (ReplayFast.packedGroup 6 0x56e44798eb922f64ae49c889490e564b5ab02d6052a3e0f641b4836f077e48b478c8e1121023fbaadcd15d087e253aa98c92b1d7254c4d0389470d9a56e4c3c915d129e54c475c827927221cacd03894728e20c341ec944711e6047c4a481cf100e223cb1599d32f4161e68ae98792a6222a44878eb90e4e253cd0394d9128e4f2c3669312b0f33ae4d00915caa63457421f894e9d733ae44a7568fac56386275cc6af22ba3ae4c9686a323693ae675c88f322ba1abc13c968f2a623fdc8ae843f2fa15a3e1ec841f2a3e0da47fb968f30f154c613c8eb922ba54c447981e10d5e047c395823f2d1e2524b7991b50b12227c24486a52366665c74a9629120624248249480ad1f08fc124824b27de1cacb4792b324463cfc76995ef2d32209c4158ff29d7345743578eb9325a1a8c8da4eb9a2ba10fc75c8dff19e23fdc8ae8249049610fcbae83d9288e23cc8b98bb1158a4974357811f198e63c4840892b100e2d84b158b6930da48449818e152926616cbaa92e515b232cc1ec8fa5048a459c63d8ac524ba3ecc9358c6724e649e45b4986d285a0924125843f2eba36a484790531aaa2d34927973d17726184b38984b24fa5fac6698ce92b0a3d1c9459725247a31bcbaf93752abe5a6c950929d30722e6c91c4eb9afa23fdabaad7552639385608f894703ce38526ffcdff04f2457421f90211f760c944a397d11d7137fe8ae823f048a1cac13c843f121e22a46ff8279087e40fc3f7872b047e6594ccf8fed26a937fe4a399ab0d9a4d64989980d2172659275cc6af20c21c9c9998eb8b1970f04204831923d9462620e9188b38b0cc402999c49eff020c7bf575da27e65e27d2c3c32bc562569bd96c89fcb25240af81d71fc94c6ec6c931a9ee31c243bd8f70a6370d1498d9898b2e74dc4c455155907a3a6abc8d55d28f63dccbc84e15928e385498e57eb98ce31ec8b397eab3a71b3428299d31d9a455293bcf1d045249dac12d82525415c6e637975eb04b48ecc12560b8dee3d5c3928fcf1fe53986730894eac2f1dec3828774a88b5114b0b960ab357141474199aaa557331c955507f901241fa955d2ab2a9e334abeaccc7211e49f2aa7d2752a9e5f52aa4d54923855986aae947b12b5463e4a38087064a463ab40cfcf2d023c7a81fc32523cd5a4e6b48d6b2aba50d4b91948910b62164a1c82db092a5144b499212ad1b10ec146968d207e527a828cc7b22ce449a960c049214564d663d980332694576495915d10264b04828841f2cc14b069608948acc359844a7971b020a63cc82881e1218603c48135661ae365d24828515dae364144495919107ba08bc078841f10420e248ae88f3129259848bd894731e604140f0999932e6631c1338e5aac470a3414892b6ae375c6cb1153bf88764efabbcd779129d6376c6e98949d233f543ba91052ec5588e49596231d221ab42e68fa525813a46393962320a2107c0788e9112562524c79894f2f4a04140f082792eba1c9cb11894f04f241440f089490d5e0414bd298f3083e03c474898cb1bfe3814795807f05b6591498e92130462441419199012b421dbc77f877722a222b43be8fcf203e453c79b95c11da5632e82889492c4604140f098f331955d764798807111e5d74b7191511c2e446445692cb263a3cbc03f9645242608c488299fb0eed3cbecf392c5220a3cbc11499490712421c1d391a32c8e20d2ae0d5c11e71632e078841f12925d74c65512f86ce44baa74c55929d1632ea1d98caa3370c6c8cd8388ac4745748288947010e07c4078892b1292253c13c832524264b2c39396a52eba42040859150ad7351548175051a2ba4142c20c321200d500eaf69402ad930d0cb645051a0a224acc208813121e5ae44a79623128e1414a8398411256383c8289a0d3082243c4958813129e5ae421d9132aa0f383ca83843b29de67544478e44b41b68344958e0f30816836c20890f1256204cafd9623128e63cc3668949020a41444a783212d7210ecd06902123ce091cc35843b03663f1ac35d77f30d607240e596271cda1034bed97572ad201ec8b28f4520b1588e828894f0642610449580532c4652bc80093a2ac4741444a4894f064224acc208813121e5ae4b1186cd2cfd588e828894f12566104409890f2d721abcb1190871e9a559cc20890f10263dbc283976f0d421a8cad699372bfe59b27b7d8411256204c4a49051129e588c84381e70642014c7b7900d020a45840f3832100a66164082892b1026243cb5c843b30d65dfc9b495c52ed64afc2069626a2c356b48b0869d115246028b0c90f1256458440995fb2d721abc35492e10ce267443268f452d2a409c2b59836aacf23cc70795072ede10ecab399272cd2223c39399d529de4d3ac20c807129e09e47489051064208bc1ee894912565e94c2086cd31e61414b3f9221271e3a44828894f1c3a2524c2098f3064209e4366967f12560414a078421082e643aa07d40f12561b34b1085dd0a0a5e9411786af28de42f48438f4501da64348d3867923324e5c482890b20e650e4c4395bb2cda1bbc4448ff2a71f23cc447962b28de421cadb91a70aa6155c978940b1db60e248398f4510a640dab3fc22f07ba014c0f3967eb083041413c8321128e079ca4b9840b277175cbe3567fb3c24f147a2967ea2f745ecc9d5051a0a224ac707892b271e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c3c44b84e9129e10ecaf3872b07ee0fbc50490fd20d6249c1c394252a2a43ec7a286c90e0657d44ad901f1dfa4f2275ed20d32f2231cad28807277a3af4ca3515fa8f2457ca2f83871e8a13a4339910727b2126c7b14e3f912e5dcc274894f08760a349a482bb05860c34c5c95e70e56105c1fb83ef122241ac1c38e3f055a39649d38f451e7e3ca4a3b8f1f283a54cac72c30d051a564c21d920d32f223cc40393bd2a763cfcc7255e991b657a276bd5930876105cbb9811f1dae4f1c124824b12223d1489f91dea9cf225c90699792b4a539c2c488f3100e121c96859f188764502713c11f0242389acb7c6fd0eb1540e36486d312b551b6404946ca37746ec9b85465ab4a4edca32598f88420e1a76bc17f2c654176aae947b2f22256c364905cafcb33c46aa8cb32d864a746be97e4abd30fbcaf4589dab7a6272c12d739304957a639395e911ba1e9ca3c53638e4e4d8a767cecf0ce5519678f8ebd2b853dce7b991e0a72b3a249ca91b8a2bf2084c5551b784623afa74fc119030a06f276ac9490d723b5474f98d0a23725242c488ff223646daaaad839253d46de4a49145112246dac07d16724e964b68b3984a9d433a84c9653ab86664eaaa15c2e905d625629c3d561270d4e2644b9388aee7251c4a7843b050a0c34bb953839aaa35d46bb8d691ad650d46ae83a92705634e659956131a6336c66e942b253a0bb4c0798389fa34a147e851f585ba1f32c6ed28731b93a469498e90aa6f4a347ce52b1a42e5faa956d46b337939c6930946b1e9d5c36947904cae634a4cb984fb9a50a5fac945939f25265614b448fb89fa34e7cc6e5881a4b23e9ab66cd492d99394663d916724f16376945958525265a24748cf9d1aea4a327e4d2852b0a3e7e9459689209b4a4c7dccd752e633e9c946d25524b140ee672903aa5474a8c6b95249a4924a32aafd2491ac55496a92928cad9b54946b1526b99aa33aa940ccd325013ece7d9926aa4c7498c9355267a4ce49aa936cfb324d94a4e6d49292a4b736a492d52599b5249627d7c7ef0886479a9c0d3811f5e53445b4924f2d9a2e948b492172ce25fa46698ce92b0a54946b08bb92cbe31bc641974d1976333c672955f1a9235746bb912d2e62498c9369273299e421493e9285251e424c7dc904d1ba53ee67dc8f9f0886253aaa3d547129d39ae7358fc8a9d353a44a353e9a7d23a42a8bd51731b95ad621096b49d0f3a1c7285967b2ce25228c4c3d723115e9ebd3894eb2170414c85503fa07e253aa88d511129d61fe218987eb0d31ae4c3458f78b8663da71ece3d1295632e21698caad9f5b3c4a35485a48a521273ace75310139de73b8fd0aba7110cae95175a2ea64d2922cfa92489620ec418948abbb527caee531b8f021dda7d2c33d07b23e92888c0c7222151ce4549472abd31e94af457c9af92253aaf4c70b2b460aec158574fa0e241a472c4f4f9e9e5d3a988cb4d1f614d1e9a39340b32b158c8f0559391e6564c8ae999530cb61942ee85df20515c6e633971aab27253cac9915d086e52a29c9d3e72725564eac9915d069652a2ac9d15d2952564c4a793112bd2251cac9915d26365c3473892ad32f939c68ae970d12921ab42c48e71256254da98dd15d2952253cac9931b23ea23ccaaa51f5929e564c4a483d923ea457ca54915ca2bf0c34142841922be4af41b69464a3eb564c8ae94a91292227c2c486ad11e643c475d85cd23ea3a7c76b998f07b21624479915f2a0665ba9ecc7f30eed54de8ae879b0b1223fca9b93d8a36f3a7c75d91b71e3d57a6d02894e9fab3f54cc48778ab27253c8ae9593086e52a2ac9c92b22ba681c4a39593340e253caf499f10e4e223cc9c915d128e1fcc36695df2356154429286af339e4e32ac9d5930936143489e55e9928e253caf4872b047e14144a4889f0b121ab48ae89470d9a46ac2a885250a42149cccb8ef30ea223cc86859cfb39e501aafac9072be964b675391b8af4f08ecbd357c3976245ccbe1554786120a14be298b92a8d45768ae992d129e10fc7fb83b7313164b67fb915d067a253c21f8fbb325a66ac13c86af11e62084447942f076e47bac96cff722ba0cf4c9685890d5a251c4798821129e10fc19282791cc2422481f872b0fde227ccb292d0b25b253c8ae89491fee0d3c4a381e707b20c948c4992d28b65c54ac88f770106484c8c38325087e252408f9163207e0eb4189809f336a54aac96c947064a457421f8949325a3fdc1a781e7023e09e49619089207e1cac1d692b30fde628c7b28083287e484c7ef829f1e5a54a484e81ad29753fde7fb894eaaab1ffcaaa4ff79fee54c4244915d325a0f644799531023e201c495946925ce58ac8a1861322325d548ad5531a2ba25241ec9531078e578c4a75531929e09e48ae9531333e4a0ca989a06b33f2524c9689470d9a3b34447894f11e61c9cccf5283a2ba54c4941888f11e62524c968eb92b72582c4a3599f928e1b347f6999f138a42e4b6cd6d92719582ecd586af100e24ac393960b31fe56ec43684c9320a5fdc2a990731de24bc2adcd531111e253c4798325211209e4395903f0fde667a941c94f048a0c8413c9020b2c71204cb1599fb33e4a0aa98d15d087e253a75cceb922ba047ca9881e1253256e4b0295b922ba54c475c86a50d324ae48da5605883e58148ae95311002) (ReplayFast.packedGroup 6 0x50c6b1f887b2ba235542e785c927ee414ca2392db052252aca188cb3211e42145cd927d25124c0c90b88f32c56386478e94eb337a2e94bf89935273e56147a3928b25263e7492c92551aea5dc4ab08589199e32eca79923b222e079c024904702e65172b87c2792861656e8179363a8aa58e2a2ec6b9332d51168298d551696534456c926124224c0c90b9173176231ec4a48cb32862423c8428b9b24fa2e94bf89935273e56147a3970d2ee255846678cbb29e648ec35c9179288a445ac72d11f1e9a55dc13c983d12221c9c44b83112b266394ae4914d269a0c6c19182bb058a4564a2e905b31b6101c471806f12b21e9c3d299bb228a03b4a399352ac67079ccce55559aea352492d8d5d1f4e35c48969258b2d31e9c3d2966d28f14d360e6934cb1c705ecb1c58e59222237cafe87a70f4a5244a3c4fa3823a264487c8fa329855b0e63797d525563f227d1c0852b3e107c07893ef1f4560f6381821b0b1223ccc3a5377aee25c327e8d27d1fa1522e4a4889702421624a455423a4aa5584a118d76a85703a41d49002b1bb319c663971b18de603cb6592ab25026372a9bd2932a6d55665ba8b772ab253ac0b7942ab1a732cca6892892606485cbf58bb124c25fb45d297f12e3632ec667926b31a65614bb88f472e195bde80c96f6b3e325242c4948aaf93252444786ff2e8a56727a6d5931e9a2524be48105129e0fdccf8559d86ce0d748e25773a1726492b69d6d32f815f26be4843b129d5f2639395931e9a25240e797c9020a5dccc21894f051a5674a1259b992921bfc447837506e266e2934c9490082073c08296d126164f5c1b59268af9309f4be4872b2ced5f26be4843b129d66e6ba291c4af935f24ac98f4d1292073ccdc9377020a5dccace8e97324a22a4b754e97a20a45329bbd3770876253a9bbc27d26ee1cac9c85377ab263d344a4810526ee564c7a68949020a3a5cc1e8185030e5b0a9bbd9f1129d3a5e1fb9140b07b5f24ac997731e9a32cc8478949039e66e48b9983d17b63a5c5a6937715b249849089303242e5fac7888e51210a63946be8bb11aaa09f4082942d129e33c4a1299f1061a235c46d88dd173667341f798e326ae65a4b8d8d4119763d84b9197d916c25614bf6917f2e725552c72c94922864f8ac1ec27d2b263d344a481053079555691d9554a4a74a3c929580db24a4cacc064f4dab263d34c72889702fe58cc4a7843b10266554a39517fad1235d492a927f2ac24a146a492491aba45fa7a6cf4d31ca23d4487916b26c6564c7a698e5129e23d48b5828d121e204ca7a954b2ee6656cb87831122964834ae99105276e22a4c065363a6c61c9cbb997c911524cacc0a51fb8d9247ead04da0927013d367a68821067e63243818e9ead430f84b505659acb266f456c94eb03ce67127a6c27d31ca564c7a6817f2c6605fc454894f2cee10ec39590e89e9b3d34be490ac9e9b162447998750e063a7ec7288a90e4e23cc13e98e52b26253c21d830d269256fc9dc9453241a3cfc1f794dca15b1c9c44b98e51152243c856827d2ee6564c4a7843b061a4d2488295bf27965bac8a189d51d3e3d34a8594d32c7e389cb6181870379534e202827d118e236cba794531e7e416ca6e82b729a608549d292bcae9f1a042639452abcf5214b2f51a181a24682ad4d2df2b523f7ab50c1e92d4147761ca937b1e820c7c13891dca8db3aaca2956ef8d0243baa13c0e902d6454274bd4d134162d2c9bb8ad8a55b4ab47d4507da0fa3b6c74b4f0f8d724ebac7ad5a5039e63d2a2bd3f128ad41f6340907cb1cb639478788f52b26253c21d920d039e4edccbc9426b0e761cc79f9401055d509e47a95a5284e162444896ef28da4512c72c94f08763c3c14693492b2610ec90681d306360c8c0e6828d32f223cc44888070b1220d4c39882f0e060c34c7293bd28023cfc1f682a8a4cf35f492a4f0f929e0a347878727112e55944a7828d2b263c3c6338bdb02fe45cc5cd8bb124ce49ecbbf8c7b22ce49e40c381852bce331c21d8cf1082e3554bb98cb3211e681c18696c3210a2b6493e9a0b25124c0c90b97eb273e56147a383f721060fbc5b0974f337a654cb8d8cbb199e5584bb8928f2fca60e491d97392fda2d2c08281cf2b3a509446588db11ba43d42f885ef0bd646c48788f3f220e3a2c15455e7abce610cbb984e92b26253c21d9533241a073caf3828d0e4e225c8be891111ea45ac9db94252286389474f811f0242415ca1393f7288e253c20b87f31f863ca49b1968d32bd54ceaf39843129e0a3478788972bce4d8c4a797730fe613a41468f0f2bce23d4488916b1f8654cc3dc87b709123e128bec821067e45f2af3d5e70f4a4dcaaf3c94f051a10ecaf3934905863b5cc5c82bb31ca253c21d828d061a57a49a458b9929e564c21d95e7051a1cacc5c8105208a67c48a183f7284962e6ac9894f087662e40bf995529cd62e6bb984e92b26253c21d9a07051a0c34c5c88971c7e3c8c9ca894f08760a349a482bb2bce1cac18683f707de5094156951522863cfc72694c31fc2569488e5395a41a65e4a7395a51eaa162447988071c4a4e549684e3f929e564c21d914529ce06140c396c31c7e451444b97c9129e10ec14693490586579c39584172ee61f043e1915f228a564c4a7843b2ee63af44a7828d08764d2415d82c3082e)) (q (ReplayFast.packedGroup 6 0xaec7c658e5a916252444888211e9a59041b2836111e6162441c8d6b2b2657245ed944f1f1a253cae48311205e527c12098e4a237522c4a488911042590447985891072564cae4911b11e6522c4108949112259041b2834106c20d0c2c48839023a6394a61511b838256949de86fd29160d941b086f722353e366be8b4b129255948418b6131a7331ca6892611e2239448b98cf1129e32cc13c908f210a5dd4cdd927d1736634a9a6c1c105523cfc9de511b9e7e253c88d830d29b963964a78f770dfe5dd2a45c94929166394403889111e6162441a8ef530ea4d347a688f30b12564c7c6890f2b6a3b94c87894f2b92249c490830d269253bc8c895d3220a450c0f081e71152251c876978322aa19da9a6c94f269a3d34c728807221a564c47989490b1261d4a258ee511223bd441a948b32620784333919128a610fc75599dab26364c40f38947228663947a68807129222444798589106a4d348868f071216512c18695b51dea3dcc7568eaf1d563b6cba7907d2bde3c7ccb086bb25dd3dce4a498e51122201c479944b0b1261d47728ef5106a451476a59dba28a43d2c98d34d1e9a6394479880731fa25244488589106a4434783890b0842512cac998751dca3bd4a459191087e43d48a28eab32626224ba795ef26e21aec9775931928e64c4393931d27b650aa977c495112243d42f68727261e4bbcced8f72a8974d347a6880711e623829a6d8e511e625242c498750dfe564cae4948b129e639447989490b1261d444888071dea20d4186934d2b6a233c77291e7220a681c4a39191228607849ab933b1e3e487c98b914528954d36ac995c92916639447989490b1261d43818807112220d44a7830d269a453413c831b0646574ca1291430382074cc3993bca89725242c48ed4a32322440e093d3277a3aac8a253d3b1ea07028ddd143237656f2c72d8e5129d50c6896925933d5451e44b87af0f66451ac72d8e5286255944a45431ab26522c4a4943127a6464494c944b31c6515ac41d88312914f4e9e9881328620f74a23881d14126394a45830d04f24da421784350642401c67883dd045e3554c84970f12922d2c841826304ba380cccd95131ffa07748a28f2327e25b24a9c91dcb1071ae4c4153d3b1ca2d2ca189909061a09e419098cd1292225ca458cf126d2401c221944b27a642fc6aa93f7288e380e117905316c24fdcac9842f086a110c6338bdb29a22ec48b98fb324f664246be830d2e1e423c6598f4d04c60974a898e0320e259649089303242e533c842999b03ce2b64bf68b9b1da345cc5d88c67174a5fc463790c724fe5ce491d97dd19765f64ac28f4725164a4c7ce925924aa35d4bb8956132663b42ccdc279061a56a4ccd905b00de4fc2a18c8072b26522ca1892990e4e0c344a49353289622a481798e32566420c9a6914d064642540e9831b26f603c420f963904f24f7c0ca83d329064c7c1c992df214a0b0ca8b5353ab26522ca1881e10e4e0c34b878949083e03c49c3935327be4f4e21f84432ba14f7e20f934d229a58e484a831b0646063c0e993df27a550c67a687272b26522c4a49431121e512c4549a07229a251c88293cb2b7e6034b758e8528ee450c36486d31e8a211441f81c11faa1dfc3be914f11ce5194a9a5431973633c465998e522ce31ec633959317b62d2ca688bb122e63ecc93d9279210a3d34393830d2e1e423c4a4889729164a2498192172fd649fcc65843f088635f443d95d12862173c2e49029198e5fa4479968f29d554d6490986eb19732cc8b38c7b18ce564c5ed94d1176245cc7d9927b24f2421484792892606485cbf5927f1aaa414c678872704f20c347a6902f269a681c8a6894715b2441418d832324c22e94bf8971b19765f64ac28f4731964264858953504620b0c1258ebf198e35f45b098d2aa6b4414659916718f6319cac98bdb29a22ec48b98fb324f649e4842908f25124c0c90b97eb24fe355482987271e9a4ec4858940104620b0c82d8ebf198e01bc5b08f1931a603b4a9a8d7ca1330e541cb937b27a60da484c58cb86460c6c6aa905304f20c348478f4d058a0adc663905b199e01bcab097712e1a35f495998cb07b26252b8ac947064a5c5288bc6b922f163964038e1d31c950c67a692daa70f4fdc4578e46afd34a2498192172ce2414c6aa88af16c2459ccde97e9174a4e7cbf8958518de3d1c641928b2e9a4a4c65d8f9d199e4e1c92c544591e65112c72d48b12926394ac981e10e4e225c188911f2106656ca25844310f64f6c20f80f10b9e172472395572e1d639688f89491e9a420c5b08d7d291663946639173176231ec9ae916724f21c9c44b831116965344ac98bdb19e250c467889492916639466387270622564cae491170522233c462922b2296251cb8288a9279656fc989914321ee0702b82d59317b625247a6908316c235f463d935d22ce49e4ac49444a22f3d3488b88f31f19445eac98f4d2b922524841948b31ca1c9c88b970511ea3dec47193b7228609e4a1253b791ea564c188902f04a209040e093b722d63f3c8e080ed1eee509432f93b8a383564c0e081d3269a4d4c8e093f707b63e4411893f52f1d47068ce90031c8e54e49bd94a323815c16ac9934d1e9a0c4413c914d284a0c6c19191430382074c9bd940111e6416c4718f3f2e09445eae49a07128d) (q (ReplayFast.packedGroup 6 0x4f2c08295c9129e47148a051c984aa094c8e48e411c2259228e2c2790622090402081cf020a095412991c91c824714708964932ce38cc03795dc9d633ac4ac98f4d129e57249e581cf0622010426a95cd11ea09049f19143020a4504a31894714121cac13c8e971fc6253cac995c904824f2ca3189470f421e7c7324fe391c6509433286631e963f8c791806f21ce02a493295e49d63253cac995c904824f2c9f19143020a45045048279229a60f47588e3b1e965dd485a94509d63564c4a795c904f21cac9e593e32286509446788c51d62518c4a38e971412248449388970b1243bc33f867d0d06441c87f95932796253cae482790e564f8c8a19425118a162487788cf229a0c6cc1e831103d204147ac9463128e2824c868ead0cc23f8c7448589112e4264cb68f8a9d135004ac3590da7ee225c4a795932b92453418d93cb28c6251c74b831127c607a48a181051eb2282449095bd321a441cc95900321326324b178747243e3a24cca50ffa1fe4f9c88188391dda4dc2a28c279249a3fb4b76991f0a2a5142708c07105b60aba9c9c7f32725522e47a890f29e94f2e39393ca9feb57249c88279129d4f2e9e58ff5291620844a488a92ba20edc9e7c94f04f24f3a9e5d5c9129e0c349e5827926d14f2e4a7830d2b2657247fa948b12924f2c0f09299205e394c1db8e1331263844841991aa7973fd445495c9340e251c4a7914d220a522c186902f076e243c4108949112e4f2c8419473301a4c4c7aa94772286646c42290a51f953fd67fa8e030e5661044a74e03929e2524701889129162084cab90551fea3d3447998fd045e4434210858930ea238477295b5106a0f74c848edf061a62cc1909479217e479c8038f23086a10bc9f892df1c6e475402596b49c073d3470188f529160cf47fa99571042252447094f50f421e7c21090bd1e8a51e47f1966c9c07253c7fa983b0e4e2524a459957067a09e47fa832110425744457834307ba35545a58cf11c3a45348038435085e098c9f8889700de4154701949501d24b7c8ea4ff59fea56244a44ff5929e655c7fa946d1292225ccab948b10421c9c82a8ff503c24f6c07898f722a2385c7b389b7061a03c420f92992e1e09e4a1d838925f23c74708816902ce4e448f48435085e0c6c15a9074a323600cc96546d9e9a23cc4a4858930ea2244a4588211dea20d4ac981e111c24434772866728da43d408f83b5232151b6a3691449feb25247fa9565129e2524a458fbd061a23cc1b0836529ba3cfcb764fbda91609e47de948b10423d34cab92db12926324772872728f23aac47996ec9f7b0edc9e758d597364a227facf4d32ae522c41089491fea23d447087a10f3e447c8a2889721e93fd64a7948b1fea0ed47a6894932ae2084c6a894929163fd42178435307a3ef2c6ac58911e6224496d987521ea3b948a2882125b63aac47996ec9f7b26dc1a0834304f223cc1b08367249a3ef48ac94c125f2527c96f98d5212247447ef4ff5929e564c7a6948b32ae64cc8478cc7129232cc6aa8821169653445ed87271fea564c7a6948b32ae64cc3938cc712924d744108bdb067a35f4ae888af16c2394418b827919e2681ca224ff59a821624479889125b620d477a987520aa3fd47728b612322079c56c92612fda484498192171e9a4d74728908524fa564c5ed8cf1223e4a146be8b9b33e1655eae4894f32ae0c3413c9368b37731ec63396712e365b0abbac94f2eea66eacabc949112223cc2c4894f2b92522c410995703ce251c76a95b52b12233c88d830d26921e9c27487a52b2a45148dd991f06c20d9415d95149dab25247a688f3289e562488dccc72b262f6c5a594d132ae07840f38ad924c23c449089303242e394488d8f4d129e33c4ae48d552916252465982792722423c84283b724fa35f476a83b7129e09e46aa834306c2414c1b2924d293e3e3276acd41250a3b542e18b612fda2e6ccf84ed5a91620844798949323e22442c48ed4b3e345cc5d88ba52fe264d49cf95852d124a3cb869293219a3e9cb9c9259247649546389a112e4f5c9c6bb5957a23623cc4a485892b26253cae4948b1042655cada95892722394ccf8830d06860d841b28fbd269967c6c8f953b1dca67c47aa9190b3e3252444899f0b2af446c4a4889111e61624ac9894f2b92522c41099571eaa21c443481bd038238ecad293bd29c25594b068311228a4bfc9d78e991d4240bc3b98241220a3ddc8f354e190d221c488d8949112223cc2c495c929162084a70894f061a3cfca45836106ca5372a70d91f275e3a647508773220a4532cabd11b1292224447985892b26253cae4948b1042655ca70956506224f4c4a7894929c2559418895932b92656c4a48fa32ac94f4ec8f93d331ea0474a5093ef28aa395482f59579e9a23cc4a4944f2b12446c4a488911e9a23cc2c49593129e5724a45882116962f6c13c93910e4e0edc43f8d7d115e2d84cab9a0715b235541a1836120a60d94c695957b23e3b52a70c949112223cc2c49593129e5724a45882129c23d344a7830d11e6522c41088e312920d841b2866732ae514aa70d91f27a663d408c811d294253840be8f4a9f7b0474a618fbd2ee9446e4a488911e9a564c4a795c91aaa522c4108bdb1ad6590419e834306c20d9488d81e103ce2b64c7295b52b12545492693493376) (ReplayFast.packedGroup 6 0x564c5ed92112606485c72890851fa264d4bf88b9b174939764a78e5d22823ac439582f32fd33d34403990f111e4f6c210970f288e5e8a72ec94f228233c46598e5d22ce31ec633959317b645cc5d88f4d0776420c5b0926324f649e484288971afa3ac439593cb020a50b44039933321e3d4c9ed8cc70842511c847927d2eaa2b64d058b9b2fd13f46663908f1fa139768a093cb039e041402083cb043639744a7914107763ac439582f71c313976b35930b2e2e058c4a78317086a0bdca4f806f1cba02a270cd3cb07960c5c0208f4d039e0414403990f315610842f78e1925aa447409c8f3f06ea52ca8a0c94f2b264f2c7a681cf020a4504c3a94631ca60edc71d959d279661d4a318821329e073c0208e40ab3b567489197cca8c73d34ca78eb128c649a4ac993cb020a073cc3a994f11ea4f8c0f491431eb23ac43958279229a630ca12831b26f61ecc3d78807111e58ac9ed974530920e3a934c8072b56223c37f96b3306252aaa31d94f11ea564c9e5987527c604147ac9141039e01041209463062201040f481cf020a0f2cb35926927ae4c2c8f68f770276479cc2f9002a8c7201cb6954db91e6201c4478e392c564f6ca6d99e6b29f4f2cca79463076e63aaa31d59317b64f2ca318ad9341661d45a692611e22484498192171ca232cc842994f2fd63d343958eb119e2423c93f8279061a3554cf893cb020a2e6cc6559f19a8264cc4479285198e4e7cac29689251e67c41d88b9b174a5fc4b8d8cbb199e55846a48d5d1aee496c7ce9259225a35c46b48d6b07520e9ccb38f2b1d1567c67a6959317b6518c56c9a0b169a498478892112606485c7288cb3210a423c93f92851aaa35f471c8b612fda2e6ccf8594f99e20c346599593279661d49f181e9020a3d648a08d55039e08fc6be8b9b211e4534ca78e0132165b447878e32b29f564c5ed93cb28c62b64d058b4d24c23c449089303242e39448428ba52fe264d493f8eb11e9a35044039933250a331ccf897ed16c2050cb57994e9e1f0d7c9845875b0ea3c3cab258759e1e4f2cc3a83b731d561d6ac993cb28c609e4186917317622b64d058fb317b63c3c633927b18f6459c93c88971aaa3ac43958f4d285a33c48a698752b26453418d889727964f8c0f481051eb23ac4c61949526f63cfc03796c8b0eb35042c488f3100e64ccc3a883531ee4f6c3818b611c2266f45cd96ef242250545d297232a1a485cbf89401200659c4c6e82af01da53346be56c98e56201c88e93db0bde5b2495998aa9e1f564c9e593e3228604148a09463128e3ac47a682411e1e208471d8f4b1eee23cccb688e121822084a28914a9e1f564c9e594631e1e4f8c8a1894704821cac13c94250f421e7c7324f0f9d62564c9e594631d2e09e411f93e303d2450c0828f5922821cac0e7914d284a38cc2c488f3100e2244c558ef530ea20d487785c91e1e3b9433f921f21c538ce18d80410796630ca4a937b00de527c71996c9028204e2758d59327965724a31894727c6450c75892e31152243c3958e9730193ac6ac993cb1e9a572408291411d62639c72983b71c7638849e595932b92253c8a398e7020a45040e7959c9c43448cbe6559d861a3804ace836506ba0d8401b91c31e9638848c558e78e56564c9e595c9129e4f8c8a198e70e563ac48a39593279657249f1914328c6251c467935721ba1ebc504929ab1cf09e4a12529b911e4cdc9aa933b253543765cd959327963d34ae4894f27c6450ca31894704f250944679357118a459c8b98bb115b2682c7d98bdb18ce49ec63d9279169a49849089303242e59c4c25908f19665fac93f8e97061a35546788a09020a2e94c6597f11a825c6c447928519765f64ac2968921ba3d44c7397232e1a35f443593e725e24cec9c650dd911e564c9e58f4d2b92518c4a3894f1d2e0c3413c8d5527c628240828e8b2e1a35f486e886b07b254ac9f3813b2816400a745d4352e4652247e78e11090a3a2a8a3d3cb2b923ac44a79147076e5594c7551479d62564c9e595c927c6450ca3189470e56451c8e258ebab260c3413c8105228238ec72993e303d2073c7a691232f9a4934c7580371e9563ae1b0836706ba0d94c6198eb0271448e1ac835b22464484be78df70311451e44b894f1412572413c9425119e1ebc8a393572c3639eca5551c5ab264f2cae49463129e4f8c8a189470e5609e4a1288cf26ae564cae493cb129e4f8c8a18279284a231444b91c51e7e5bb28e2d5932b92253c8a6830d04f24f2c9f181e9020a3d6450494952a7659043818e11055e5434a005495863609e4c61949526f65002758d3cb1412073c0208eb1238a39048e2959317b64f2cae4946315b2682c4a78b9b25124c0c90b8c7b1d622d349308ba52fe2600c9ae8e51325a447c6be831100821cac7a69577198e564c9e581cf129e135447a8bdb2b92518c56c9a0b17364a24981921718f62d349308ba52fe2600c6aa93e303d2450c0828f59128e33c45048921124e45cc5d8942d211e09e474b914d24fa509418d879f119e1ecc9ab90d32d6e050c0a0813b16c2400cbf69739247631c4d0892ab2b0a3d1c84c8d412a365a2442d93152e1a487cb4990e30a363e52720c8f52b3a5b4a8e4cd5d1aed4716ac9894f2b924f2c7588311048201040829141039e09e48e28f4b00de47228e2ceb12b26)))) (q (q (ReplayFast.packedGroup 6 0x4f8cbc087a10f3e1ebca3c97c92a9150f6410881d287a4e1c96292d52c1a3ff296ace0125aa4c2a97cd3cb2dee564c9f181052b8e60140f081cf038e05f48e7880725f14b56859803727624fba97cc30d04f2107c0788435085e07840e7810525f20c3413c8727083e03c408288971ffe4f6ca41943b25a94be6aa492f9006e397c98582292a3a057c0b184072f1d55269c395492f45473e7a693e3326558362f785eb2c1a45129f1d5932dee07849e595c927c54a366ae8f9d1aee4a329b6c3dd03d207749b6937b239d5bdeb7b914107ba3d349e58105129e1c9c403993325b6643c44795b5084208bcd008321316651bc1688f612dc63a3c8039087259644643b5826304ba3f6ca6d9143007a46848e356f7a28257244a7830d04f24da28a0d1412dee204c7fa8f4d121e4432b7bcf4d2dee5d54ad591410f6a1ebc9e795970e4e564c5ed8eb1169a53447a696f72aee4504baa95ab2b6a253c186977915b249849089303242e31ec9e5942d100e4f3c3d08e752a7a2d84bf6973d2fe2600c7888e51325a4e442179007063610d447a8105039e1ecc02096b702be54b49658d7d0f5e33c4b158d5522e62ec48b395213372648403898b6aa4335047e892752a425d7aacbd3c10e4e5a9488395971d1a52ac2c19888aeab45047fa52c182c24b0288cc10503ce4464baa56f799663ac45a694d11aaa45047a693cb285a564c5ed894f19e20c34b7b8d41100e3fd4c9992db198e56d484793cf2ef235f456c926124223c4498192171ca2421493e928528464f2c0208cb32b262f6c7588b4d29a23d34b7b914111e63fd4c99894f061a201c96d95b52ef22b649308f1124224c0c90b8e51210a40bc2179007063639a49e78d7d1a8233c46aa8105285a1c9c4478e3916c25fb4b9e97f1326a3f446b48d6b2a5a5c5c7f2825b10463844a868681099e6222a11d7eb0e4e38e49cf8b612b0a5fb4b44973d251e5fc4949971b1f3a32ec92c8ccf28455bde4a7830d2b2633c4659917317623ac45a694d11f6635548a08c7b1e9a4f2ca168bdb20a65f443938d7d22ce5bdcc858c6724f649e48428279211e5de456c926124224c0c90b97e917363b44bf68f5b16c15fa64a7830d2fd1642e9e58105039e3ac4700894f061a4504020990b07965d2cb8b8163330209e4803902f2612636c734831b1bf55bde8a08ff49d633ac44a756c983ba61f2ce4ce7d1e525434ce48f1c9d63562475891411e9a5b24b7b8cc719664f2c8a0916718f645cc5d88f4d2b265f448418b6124c62f6c70c8c6724f649e4842908f24fa09e46be9053061a3ac46aa942d19e25de456c9a0b337a635498192172fd64e7cac28f4725164a4c7ce925924aa35d4bb89561199e32ecb8d97f117362e92b64c80725b622449e796c921e95bde9e591411e9a5f443938eb1122265a413c830d2ef25bdc4a352c183ce4b02cb4c89710f6237c2e499689c334f2c8a097d1100e4f2c7588279112e1c9c43d85ef223a386479f836129655f4621f97d09d633fd48a0cf4d22823ac4409890f22194506758872b22820eec92696d1100e253c762924d2da2562440388f52796073c02096d29d8b5c2c37f96a5111e3b14c189556ada3253c7a6924d11ea45041dd8eb10e565b4441088e10f421e7ca3c8f4d11ea208447093cb039e1ebcbe456d1a2820bd417b82f32da23d34926957707763ac439593cb039e0414b358e0111ea4f2c0e788071ea6223cb1593f7288e49dc7158e2f01523d44b70566bada2559492656d1929e4f2cc858f4d249a55dc8a08eb1039e0414179842f086a0bdc17a96d12b124932b68ce012da259aca4f8e5d06c60d7c037918a9cbb4f2c0e78041020a4c2c0b183cb2e2e642c7a68e5d0842643a72ed7a3294601ec166524d929e3d34758924d321e108472e882125b656d4c998d41196645041dd8d7d1aaa1cac63d91731762564c9e5810517b610bc21a82f519e23eac8a08cf105ea10d42178f4d1d624934c8784211cba208496d95b5326635041dd8d7d1aaa4f2c082979f11e6208439598ab2a7617bc772938b1d564472bcfd79f26ba35a46b590d506f60df41bc83a9074a0e9cbc7962d32ce4b140ee96af22a13eae63391671eb63d4cb528b6127ee498c93d9279210a5b245a68fab29a2484498192172fd63f446b48d6b21aa0dec1be83a9074a5e3c72d81dd1c2d5b2644788f3279616242e785c90bde3e2c755911ca49b253c72e91412796073c08282f3249a3804b6452b1a5623f42b64c36106ba470c984524da2820bdc1798e5d136e3ac49e5889706c20d9492694dd1e7e5b2272ec94f1e9a3ac472e9933211e331c6598e6322ce31ec633959317b645cc5d8914107761cac71c8b6124c649ec93c908524fa201c7a993f72d4a643c21092db1a8235f46aa93cb020a50b417982f519e24a14b9393f7111e56d440388f327961624a9d96410b9e17242f7870328563e2c7088eab33ce196c79496baae4f2d347d594d124224c0c90b97eb1fa24e7c6b48d6b2b0a0ea4b449755251e2b6494997ed1f3a5cf492c97f124aa5c6cb934e63929e3d349e58eb11cba64ccc878421100e4b6cada914107760bd4731880711e61caca9d98ab1dca17bc8a284c92239398e18b810504aa094cba58e111cc55e7e5a681051f564984b578ad92e96598cbcf535d969a53447a6935d1966) (ReplayFast.packedGroup 6 0x223c3f586ff2782610cb6b96b30eba47cac02d80512224064af984e91e363b1c8a494772be96016b2d894d17b6252c562925d16c24ab44478727100e4154cac8ad9128e524ca4399fd2fe25c6c6598cbb18ce31bc6aa916718f64844936927b24f24c0c90b9671309645cc5d8843b198e5f549559287211e4a54667968917364b4c91d9839253a40ecc028cf1254149ae5cd926aabeb57d436494d533855fee2c184cf31113d765cd90a8a58304149605295998e423c94a512b8e4e44aa7dfc6ff11fe160c2c38fbf1e3d67de37f8807111e67dc3f588ff0dfe223c99c8f5d2ff64d1a8b6cf5532b1554e5778aed2aa6159c8b659738b3e1b44cb9565bacb6253a9c4c949091256649c458c586425d0a7cbcf9721c13ace26786811d654c96242934f264a6312b2dd65b086e544283fc94920fe65eaa91c949228a65eabc5d78b1291596e4a7965b08762534a91894909121ae413e9013236a252c7aa9959128e675483f55d18876252435c9955236942fe4a484890d7246d48559144aa47548c44788070e4e42faa91c94f129609f44a688f3111e041421d99d5246645e49fd961ca78b252c02981e7278a548a714c6811c515106a208f1eabe33c7c267901ab1bf5614c6f597bb2f6252283fc4891d9242ac2649144acb72534b2d915d1296175c83f565bacb657c44a6565b8e4e5a92af8c5df0bba40a440388f32a3141fe35797c72dca41fa7c7d0531a81644e94f9912afb3423cbec527fa11e49fa880c7eb0dfe223c99c91011fe547568ea894aa4d732ec667926b1f1e3d1c94e903b2be13d763f5880910163c6ccb8d66d32e147560b0804b23a953a64a3949315b22b145d28e712d9d46562469194a0ff41fca6551a9a05246a273bc5811ced4b4e5628ad9290e5602aaad6892aa939de2e48e769c971e9c46f52b1a10a4ac2708c32127e24222c0bc6cb302d49464a38f7f30cf0c949f883dd045e4024c338750ad8748ecbeb96c2ac33154c7b457658aa65d927b4c4951ed1629e3959020b18f1fbc81f56a3ae365952a51cd552e214d7e244935ea79759b482b54b984de575aba1c245087e4222b88d5c92e2145d68ba9742ae5b0c24b964fb5a186409ab60c94f04f25b02930d261174a2b145dc965f1f6a52e49e557a7929e0ca4bd354b5a7e252d27bfc94703ce3dfac6fd8df22fd5e5e944926cae8731bc9cf8c832b0a5d34ba197969e43553c7e85557929e0914bf0509f8c1a427a9f0c7031e7e1ee415557e186524222be0cac52f8151865af894b158a25245a6924f28c148fe562894715b248fabcbd27f2ac24a14bcb5487958a521aaf8d5f12fc15e066aa9780a81b52f4a068f1aa8c35ce4a3093e0af83251c56c94932db54446a798cbaaf03331c95592811f9155be4a38f1f09be55bc81c518986464622cf3cd49300a4a948058d70af2f3524bcb548d9a92557c7b092931f4e523492c59eda1f267b2c1dc94b2276429c89a584d9aaa3f229f0cac527c25ce2961c279087e4b0a91fd493247d50266aa928f1aba35dc92d8f9d281249629f0d3e11f5a61347429112a40b242c9024f4dae7251847d6504d9a96557cc02900b249241329f1d5612e625dc46a090532e194e0e6a5955eae633524aaf8f612e6235d48059382af2f557c748d2491d214b664a3894b115e4b64bcb53779aaa54b49bb56ad98f65ab2b58c94b2d62251a7b0d525251e402c6aa4f9f9aaa54b47cf58059aaa494aac9c94f04f240fa9e5d1131f5950c692d8d7128615ed692497b4a61b253c11f97c4ae2333c47e45817b02e22bc49597110a0e4c32cebd25d33ad62366598e51311958964889624adef5bdc9e59593129e60144a796f71ec24f8c7a6983b11e6201c9e598fd00fe239c2109593020a571ccf397812b6a10d421781e1039e071c888888f2f821c9cb7190bf0b064fdca41955702c63c84a5196a327dd3d86b7b93cb2b2604144a7983b1e9a679c403958927c623cc4738421300a07840e788070e4e223cb94969d1ec21bfcb1f93f7318e629c78e961901e24942cf3d9e7129e01c47a6880711e64f8cac996f703c24f2c0e781052b8e071c18698fd25b6239cada842100fe0b6c70882cb059a392c882832505ea4fbc01b92d301524294a74851b0a2a199c7ae58979122625a8cdd67131b9679e7a6880711e64f8cac996f7279604144a795c7300a10bc21a98fd25b6239cada8421100e07840828727111e5b8c7b0963f27ee631c07894831c2e057c96299e70452466ac1dd83b129d3c6678c965b2d456236c9a90851fa1460e89a9182b07760ecc4695d1061a5c3ac46d83b102662349f1948aaba3204c9f1948ab11b4f2cc1d93e3311a22a440995932dee07840e78105038e571c21a842f300a0c34393963f2ba238048e19967328a4c2479f90b5080e65dcafd930f11264c2c9f782232c8663e41af831b258d590e111964305ea63e2985c1cf020a00dca71930b2462575c8d891ff1e663b7483d583badee60ec8e7511182be44428e7c727239e5bdc20f80f12b2607849e581cf020a071c0be95c7086a10bc13c830d25f201fcb8a807105b60b2c1668231045a441418d82f51d7e67b49698037201e02a4c3e8e2d018e39aa97cd6f7083e03c4ac981e12796073c08281c7300a4f8c97c88f5287a4be439396f7083e03c4ac981e12796073c08298052b8e)) (q (ReplayFast.packedGroup 6 0x3e5e7cb956d10e655b4aa59923129a65647cb88d9118e6594b6a89490d7263242c486fd31a15b56aa59959118e044c0df95a522f2223cce15923928e55b44a7894d11b6486c7cb88d9324655b44a7828d1f2e21ac4398865129a2344463954b02265b54c0d89c529da3f3c7c898351e3e42e49f3581baada552c7cb811332f2606ac91d6d93246683cb7c4f97929e25347cb916d1f2e55b446c88db2a9625344a3921b32f25b664a498c92be31bdca915773b3aa5dcabfed9d5217222bcbfe5341911e4d027cbcf972be13896c4393a11e0647827cbd56d2a9665e2b6ad35722865b529a0d3350ea220ac99dd88721e1669e9788f1f0dfa669ab8ec88f2e3a53fab84c88f327d57c6ab688d92a9657c49a281e712965c24b489678ae132534af8956d2a96253c9a281e7228623444a5933f050a40fc3f7888f118e48cc8bc961cb0372534ab6888f124e234446c88c72a96606c99997092b4a07148a1935725e24cec9aa5709929a4cccab688db2436223c46c88c726463fb49689709268157c6ab688d92be20414b489679129557c64a6956d2a9648cc4a6956d2a96231cbd28927111e251caf8894f0e4e3e5c14289c5128e3fb48bc8e2521725b627cbc9d90a2614647cb92010dee621c7f955f1aada249c46888d9118e552c4a6981b266657c4991960926ad57c67f6872729fd606e44797a52466389439393571fda4d0424290ab0ea24384c43981aa2db5e2ccbd916d1295566624486b92b3257c29f0c4e30e1a436a884c8a9111e1c9cb0e91091f5d55e6abc93e11d91623e18581d1311d4636abf918d2dfe2d34af3556d929e2534ab6978b129a49ac4a5987f2ada4574af9997cb0ff45742839540aadb49ac8408fed129a55b44a5888f0e4e49ac8ae987f0d5e251c998850532fe6692c3fc94b07b261fc1428f6902124574c9c81e72a82573cc9481d12bae61f47ed8f45214a57b47b188f323a66502ab6c94d24d6252c8ae872730cb23ccc3296a4abab543caea956c9f2f3e5cb4a526ba4d62534bb1978aa73760e4c8956bfa0321c9ca5e96bf0e164ea2bb1d763051a4e6cbd8894724d6596c20c843b129a67e482790b5115e161c7418e7f111e201cb6e94bd0ba658bc7c584c931115d8e3938e3924d54de69bc92d0acb71c9c9cd97b124d6596cbf1828d128e10ec4a6849f083238e408999f9216a481c7e79345033222bc3ba93c32ec555be73e956eb1ef251c3f9849f2d8a4d94ab7ce852add599e146841933f25ec44a38fcf093e22bc3ba954d278608c4b339960b2b31fbcac9563189c21a04aa1539ba73610eccbc539b9fda4e6c4a6926b2f16044c479843b2c624e6ccac965b31ee3554a84983ab1ef10ec935894d2f1660bcb2d8727115e63dc48887f3302163deb2d926b100e63dc5a6995919e2223c3939493129a0a149cd978b022623cc6a08ac533ae2d7c5d8843b17b6331c8478b9b25ea2e9465997f12e3659546a4932f207e48cc3f7917932ca4d52997cb9b22e62f6c8b38c7b18ce2b1456c92073412670ca0c932eac63251c91991790e4e0a1421d98c69ed30ffc20599f8b18f223cc6399c2a73749ac3938e38b2b349accac894d11e610ec9cd8fed128e1b4408f8727111e481c7e799c31fe61fb44e287e70dfa1bdc9c690731ed218d4305860f0c724c14b189443206d65663938e38a4d7252c21d926b27326562cbfc77b1f9e41cccbf526bb2b21c9c4a5843b2c065a929acc4852c315df6487977d26b164fe4a399c3138a4e3424a95aea8373a14c6859e79a924a84aaf92a533ce3d846bb941ab2b33fb4cac532b9cfe1c9c48788a926555be64a496ab2df16566cac843b32f1602671292e2b2b325344a5843b32b24e6cb2d811f0e4e23cc4478807301254644a387f308761f249038fcf33861ddc4e2849527196026633894d17b6252c562925d16c24ab421d995927362b644a39493290e67f4bf88c6f2cb631ec9089303242e59c4b8d954f22ce49b493d9279309649fc6a092ab250e423c6638285111e23cc08f872722e62ec45cd92d3247660e465e9809199e4bd4659929d207635249038fcf33863fcc67887ef138a1c0c950938d327e3554cb09924b00b319c5ed894b158a49745b092ad15b2251ca49948733fa5fc4637971b18f6484498192172ce24aac6598cbb252a553c8b3926d24f649e4c25927f250e423c663888f11e61c9c8b98bb11736481c9698fcf338648ec7f98cf10fde60e43819719253a3524950993f9966423c4a3949315b22b14b448f611aba35dc951912d21263e7495390cd2e46682416d95871699481e9199178a5eb201c47987270fd64bd4a7a93c10aa21374903890b327d65667f69959087665e2caccd7d2cb61c9c4a697a522ce31ec5ed8c67158a49744a58b61255a4844936927b24f24c0c90b967130962ec46a0912b111e201cb52969d1aaa4c3c82a88ad32b2251c56c9487292667f4bf88c6f2e36553cc0284810a06126ccb696e11d2a25245a68cb3285a611c65d98392fb24a7c93584e919e256dc82e98dea4d7596c4a5888f0e4e201c82a995917622f6c5b09847307232cc633894d158a49749568ad9128e524ca4399fd2fe231bc63d92112606485cb38971b2a9e459c936927b24f2612c93f8d5522e6331c847926ab00b252c4478727100e4154cac8947115a35044a69805100e) (q (ReplayFast.packedGroup 6 0x421c7e881e721ea3d547db4fd198ce45cc562925d17623ecc93d894b16c24ab49089303242e533cc87890f1aaa242cbd28d41128e2b64a4394932e7a5fc463793eb2d9644a47e897232f2238a2894d25d12962d8495692112606485c6338c6f27d62ec4863912919663ec4ab28b4cad2b23cc44794bd1eae4ea27a7cf4f2e7a2f6cbfa8f991eba2d2a77ac22f07ba0e22aa5c8f32216552aa7fc8f322153d76a168f5cadfb3a14cb9554baa960edc1dc894f04f2223c479920720c25872b04d4bd2af5602e47989492db21ae4c8f84c90a02602aaa5cf972a965824b3e894720325bf4a5e9854b1ef1c9cc7b585591e6513c3d2957aadfb2084aa596092cfa251c80c96d9129607849a2567dacfa5bf47aa997aa647223c991985529fe3c7cb3685831de95826aa58f971042223cbd288f31222513cc9995b50f4a1e9c49396092dca58c4abd966d334e12049b299d50ea2621c3e59542ac133e5c410954b11e6513c3d396d91222223c4a581052b16251c39387f3327e55beab793510a7e133c2a893512c125a52be1cf972aee32cc5ed8c6722e62b1492e8bb11f6649ec4a58b61255a484498188f3289e1e9cb6c942d020a562ca43973d2f86533c84297f1218e49fc637993323725f5c65d97d92b7946e6a43917317b648ec5cd9738aa9735f4410894f2a9646e4bc596c32cfa4c84b618d7d2a9646e4393894f045e107ca37908704f23b7ccea978b2cfa251c41082dd11e663ba990d6792d22174c20f941eae575954a46541faf1623ccc17941f240e251c24f8727115e223ccd38fcf3002154c86582311dce595c870972a9f3f253c78199ad204163beb728f0329fe4dbe267855126dd5b0e6be954b23725e2c4a7882104f223ccb3c87272d2261ec4a398c72c1f48cc8bc587baf165a4439396e5305e249c44797a511e64cd44e287e732b2507c4679357334e5864304863930f54cd6393888f11e6587499a960f26455b6e6339173158a49745d88fb324f6675c9089303242e533c5d297f118de4facb658e850d02444ca4c96db1aaa5b0a781c485266642ac870520da69e669acaac4cf0aa21374340935723ca0b74a265335a1c248cc99a5347820a438491993358dee4cd48bc9346a37346e4caa894b03c24d12caac94932aa65ea8dcc927111e208447991b917b6319c562925d12962d84956921124da49ec9819217299e3e5c5d889271042423c663888f2f4a33c44798d41285a0414ac5894715b2521ca4999fd2fe231bc9f596cb24fa4a14b948cb3218e4e7cac2920d129e20848478cc717b62b1492e894b16c24ab49089303242e319c082958b128e524c56c948733fa5fc4b948cb3218e4e7c936927b299e31bc9f596cb24fa09e4cea95bca41b5c6c393920ca3732524b6c997b0d7212242c4991f2c82132443891b931a2196c7818ee11d4e3c34c77520dacaa3524826955f25423d8494e929330723e9c7d89259169a495435c84890b12647c6ba8e9531a251ec7069618ab7b08bc4a7832119e256146a09285020a562c4a38f97124e09e444788f32b7a253c082958b128e4f7444797a511e635042818501268a48cc9069369317e07a40e883071f3e45e4c0e8485264156f699995bd26425224a5155bd899e154426e868126464794ad282dd038a5134ade5729928e249c44797a511e613543f5970b0dfe5ca4b6b85832cda4cdc7f991011e02621c2a884dd23ca461435a97caaa9735f4aa587271c71552e41093bf1966552c8ea894b03c22f6c6338ac524ba2d84956921124da49ec4478d411f2e50b4082948f2cfa4f740e8894715b2521c5cd949333fa5054abf921718de533c9f596cb1296423c663882119e2253c633841f1f6a31ec8b3872722ea4f6c6b48d6b21aa4674c2851d592926554cbd554b911e20847cb88f311c2552c6788d41198e3e5c410908f277e32cc5ed8c67158a49744a58b61255a4844936927b2606485ca67908524fa4a14c87890f1aaa253c13c88f3285a0414ac594872e7a5fc4863939f1fa256146b48d6b2d120df41d4837b06f23d849498f9d24b249546bb8d5d1a925954b8d832123aa62c2aa5c9492db21ae475758c5ae16160ca555851874a61427dac94b01e2107c7da4eaf89121624c8f84c91d5e46e4c688ea32d294efe4a58f9711e65c2cab2858312920414ac589472adb1fac47096d732e365c4a554f979f2e24acab656979cfa3a14b4b55d1af963fca7cbc94d2ada231c46c8f972ba2253c9df8e831cfe161c447962f26f15746ab695d1129a631443a997ab18b253cc628f972ada552cb3e97432ba221ccc7b9398b18b6314ae85743a7323e5cae8956d2a96044c4a69743129e21cc46392333246160c75d9666a73355b4ae88f972a964e644a55743929e0c84ba153439292225c35c93432b31567eacf8085053e62d2ae8c94f1f2e2534ae8956d11b262bc08296912cf2252ac57c94d2ada552c46c98af1f2e55b4aa59638b15f252cb3c85d32466648e7cb956d2a96253cb3e8947093e1c9c447828d11b6231c4a69923099e1544b4a90e1315e1bdca6b92011fe61d6c75a59238e4e223c4a7961d1f9e1fbc86591e6a83f251c24f94bd0e4e223cc17921b2af61bdca6b8ff30eb6507c7e75063a26a59e27cbcfed1f2d576e4a495db113e418a7cbcf972ada552ccbc581d8ea21d3cc4386f73039) (ReplayFast.packedGroup 6 0x8bc4a7841f28de02141908279100e223c4a793a92cfa251caa588f333aa48cc8448f9f27e2531c9684e4f9c9e47aaa7fd3a912966374b1c53a9929e3e5c9d4891129fe110cc8754ff900e4ea47cb94ff2f1660bcbf989112c6223cc47187a50f4e55ec7cb93a9122223cc47187a70f4a56d4c7e94ff2c625e2c4a7982f2fe658244a397e10e566754bd289272e3a621c3e59542aaf73f3cabd88af2ce94ea6a7f894f2752110c21f8fd0a75323cc885894f29fe4ea47cb935b32b261ec56d916717b6319c8b98ac524ba2ec47d9927b18f649e4bc5934503ce675c9089303242e59c4c2581df03da564c1858307305e223c39399c1293254b46aa8325211209e467888f31a82631c74291131c125fc4cdd94b72c1d61eebc5982f2dca201ca5e987b1eae044c99a535b8e4e5e2cc17880704f25b9444788f3128e52f47ab987b02264cd4a0f842126ae41b4cd390b926b561eebc5982f297a3d5c45788072cf261ecb7153a9a9fe5e2c4a7982f1f2e09e4b728bdb19e23504190822f2752555c393936932b235f49a2830b060e077c0f681e717363fb4a968ecf15b65b6cc634ecf900e223c4798f0332aa669a9fcc9472912675478153a9a9fe5e2c4a7982f128e0c841178279297a3d5ccaa99d5111e58727abc807111e23cc7ab93a909c64fe2a7fc8071f2e53fc4a598dd129e23ccc7e84432b16251c3f984e91f2e244447988e30f4e223c39396d91d9e55bcb845765aeca251aa7fc80729fe252cc6e8ac524ba2d849568f972a9633c44a788f317b65e94447872704f249d4221843f321e44acb71930f1afa1084482890b1aaa4fdc705956d064a079c7fc966322325694723894901d212242c4991f2c826724aed98d0aadb3504663916718ce45cc562925d17623ecc93d92112606485ca678c7b2ce2612c847927d250a251c56c94872ada67f465997f12fd65c6c9cf96552b0a3524bb88d5d1ec235dca9b527599e2350466394ff22ce2f6c6339173158a49745d88fb324f6252c5b092ad24224c0c90b94cf18f659c4c258f97211e49f494298dd2b16251c56c9487292667f4bf88c6f2e364aacac2955524ea35f46788c6717b6252c562925d16c24ab44a798dd2b16251ca498ad9290e67f4bf88c6f24224c0c90b94ff18f659c4b8d92ab2b0a423c13c8cc71a82602ca169805124e21d4ab98d491f623554c049108b00b3e5c4a7894b31ba562c4a394ff04f23504c87890f1aaa55b4c025555998e3504a56943527aa355494596552aa93ec67cb980b285a524c6a0916717b6319c8b98ac524ba2ec47d9927b255a48449819217299e31ecb38984b24fa4a14393888f2f4a23ccb448f611aba35dc92d8fa724b244b46b892a31ad235aca3d92a110b63ec4c058727111e23cc3f5970b2782160c8b8934732fd3ec6659929d30723ec45a686b909121624c348e951c1a6342ab9ccc717625954b8c95652ae555b6479970b0b0655b293ad4ff22ce319c5ed8ac524ba252c5b092ad24224c0c90b8c7b2ce26374ac5894729262b64a4399fd2fe25c6c93a8c6f22e62ec47d9927b299e612c6788d411f2e4efca5694352f014efe6788c6717b6252c562925d16c24ab4c6e958b128e524c56c948733fa5fc463792112606485ca7f8c7b2ce25c6c95595851a82331c8b3917317623ecc93d94cf30963e5c847927d250a602ca1693bf2e5232ccb2a904d173660929dfc94b129e6374ac594ff1a823e5c13c990f277e243c6aa9804a9ff3e5c4a7880729fe23cca2798fd08865bd4ada99d52f853b3e73f8e830cfe3b3c97854ff929e09e419094ff087e091481054ff9f2e253c40394ff088610bc21a9656a9ff3e5c4a7894b100e423c6638ac517b653fcc6e958b128e602ca168ad9292649745b092ad290e67f4bf89129273e319c8b98bb11f6649ec9089303242e533c63793eb2d9649fc6be82792d426754ade56a1929e201c13c894b11e658acb50965706164da2c6ec121020a65eaaa5c94f2a96110c21f98dd0e4e38e2c6ed8dd129e552c22188211f2e23ccc7e8bdb18ce2b1492e894b16c24ab4908926d24f60784410894f087e223c6be8435085e110c6788d4104f25d24393912b2dc641546aa93f701e2107ca418e1725be5d44bbb894715b2521c957949333fa4f54cc8916916ee485c7a7988ca55f2f6c6338ac524ba252c5b092ad242249b493d916718f649e46788d41128e2b64a439493301667f47ae9169255e5fd48cd57519ad25d441bd9644ae93252c44788f32e9239fc74194ad281603c420f8ef4ae93252c4a7974903c2602c0828fb4b1bb3e5c410894f2a9610fc6be8435085e110c67888f31a822f6c6338ac524ba2ec48b9990f1f6663f4487927b1aaa3f444a58b612cae63749568c7b286a4f54908916719664c0c93c92b0b1bb3e5c4a7954b087e110cc87890b120a108441088f331fa238444797a51afa10d4217894b2cae1c9c98793db20aa382cc6e91191ff22524b6c95a51d5d6376410990f121e223c4a5872727b6319c5ed8ac524ba2d8495692112606485c63d967122e62ec47d9927b299e355421088f331fa33c44a78d41128e2b64a43980b33fa5fc4c6e8d691ad643541be83a506f65e3c73796c89fa31c9c71c56579296643c47998fd08422384ada888f1afa33c44a78bdb2b3662cc190822f07ba556416e92df2cae))))) (q (q (q (ReplayFast.packedGroup 6 0x48ec8419460ab475aac4a487271222406427487f332da5be4814870b289e09e43e695a3216a0b74cd49578b0cf1c9cc335625a92645cc5d88cc718ce2b14b2a9719265a2d34bd54fd99f2e3f64b1288f32b9263f2b12d6252f163f644a794ff1f2e60bcb3e89472d7e3e5c7ec894f29fe5894c17978b2c9a0434708564d9f2e3f64b12894f29fe60bcbc5964d1c215afeb5f98f69c23253c13c8321045e3844acf9368b05f223cbd2978b11e62444b72944f321e60bcb1895b50f4e40a449397f32cda1204bfe8ef30e9e1d4478f88250f2a1e5cc438ea51d4e550c3de968730dd58967ec8f9711e65894ae498fcac4b252cc6e96392c4964963f987272be6243473988a9324a3c6c9c992dd0b263f4ab12cfd91f2e23cc48888e3211e58946598bdb18ce2b1492e894b16c24ab4908926d24f64c0c90b94cf210a6374c7e95c92b16251ca49948715b267f4bf890c724fe5bd45d88cf1111e60247cb8fd911e62444471894b129e63f4ada8321111e572447987271f5e5082c04d71b0e4e32ecbec95851e8e60246aa93e3253e5604c1c5809928e6374bbe9809327d56064a5917317b62b1491d8b9b2b013f664a78fd92b9210fc80e87271c7140764a78fd9087e223c7cb95c929fe252cc6e901d03c2071cad296e322564fdca41841f01e250ec70b99891c624b1478e8949284e1624ccb501d929e3f6421f888f1f2e5e94ae488f3221a2414485901d1f2e3f64ae4910d121e355448589050842253c47996a71296637421f97a51afa10d421794ff20a633c45ed942d244e43ccba687eb0fde252c19083dd045e3b7c85e98b320120b1c96582d905aa0b5c07493f11e3a56a470f969f26d95d3663d91672dc61c9c98793f71c164464ba650f3a9fe252ca168d551f2e5e946be905319e2253c5ed928b18f6459cb7193f7114a382c88c974ca03b252435c84890b12665c393930f1d2a4e8480e8e0d21e618f49c64e31883e23cc718807f2d4e4434bbb92130cd219bcbca555997b6319c562925d12962d84956921124da49ec9819217299e32cc842908f1aaa35f48298cf1129e3b7cc59955917363b42ba6cc67158a49744a58b61255a4844936927b2606485ca67967130962ec456c94872e994a2e4a598dd129e0c841ee822f1dbe42f41638f4501d2421c4a5888f0e4e670433c91432b515d36cfe97f118de5f546638c6719065d3495595851e8e4a2c9498f9d24b249546ba97712caa5c64ab2931124693f667ec95750fd6253ca7f997b2f16623c3f79593128e127c39389c5297e22bc13c88f319e24184cea934523ce42e48a181e127a2432c18d8ebf212e421c3bd82311fba66dcb678113076e48cc85d98ed27aa529426c90daad9f331c8478cb317b62b1492e978b268a0784ceb921115b25b3c8b492172fd64e7c63d916718ce49b49399279210a49fcac28f4716be521c4a387271d7e076c0f29143093e22bca498f9711e635f4b3c96910ba648cc5cd90bb231a438cb8d870d27513f66aba87ef2b26251ccbd978b305e50e6393894f04f21f9c3f687ef23ce42e49e890cb1e7613743bf910726323f3c482901d2e2645c4a1c8fd8b2f7252cc6e9639198e55d43f5908f19662f6c6338ac524ba1fbcac9894729262b644a58e71242249b493d8b61290e67f48b49217299e421493e8f9719e22ec4bf8917318de431c9cf95851e8e65ec4a598dd2aea1fbcac9894f04f223ccab98d7d29da1c9c44789470fce27143f687ef24666584903910b271a5d949f385030a02144c436886b22dd55ceab99574b2f765ec9bb97d72caa5dcc6be94ed10ea5022bb9c94f0fd609e48478cb30fde331c6788f97209a4a8494e936930715026c1c910d253a243c9508d551a965dc4a045377a4762e6cac05573929663749ee942d0fd6253ca7f988f198e423c5ed87ef2b26251ca498ac515b239c45b0948733fa49749089169242e319c65997f1218e4e7c936927b299e421493e8cf12b0a3d1c7cb8727111e09e44e288f333aa06f48f3971b03d20c6cab9920722164ddcbb9938caf77174cbdd5575aaea604cbc5811311e6223c9198f7ab0275e2c4799679111e5a449198f7ba2f2442cb0e5575929623cc447872728436594c6e923327f6481ca105341911e4d04aba540da97a23cca55940d2b1a3dec16e9812a75359549bb582784fe609aa7fc94f29fe110c21f93a90e4e38e29d4d3a91f2e253ca7f84432a9664cc4a598dd03c2253c21f8807111e10d4217844311e65d2413c912b0e4e5b8c9fb8fe901e2107ca418231071e391ccc492df1e5601fc166940b220a4c6aa7fd3a92cfa53fca378f9f2f16251c80c88072d2a63da7cfd51128de53fc9d4967d128e4064831c8072be6418aa37d3a912966374b1c54ff900e223c47994ff1cfe3a0c2c3962f26f153fe4a793a92cfa53fc20f946f1f3e5e2c08988072dca507a9eac8af0e4e223c7e7961d217255327cfc94b31ba58e2a37cd7d29fe459c63d8f97100e423c66393a92cfa251ca498ad919e235045ed8c67158a497420f946f2f1659e484196910ba62d347d49245242245a49369273242e49e4b38984b24fa3e7ca56943527aa35546598fb89f3f201ca7f894f275259f4a0f546fa752252cc6e9638a9ff53fcbc5894f064209e49d4954b083e08bca3780851f3e0444086953f27e2393c9be4f9fa752) (ReplayFast.packedGroup 6 0x4f2a9f1d3e320961c9ccb258cd929e253447996d920a62f6c4a595111f2e09e4c66872b048e090c9f78fed19e2621c0f393bb22f2631ac66c32104f24082c43c94b158a49745b092ad242239e490b8c67196625345cd8ba52fe2431ca3d926d24f6533c84297d52b0a3d1c6378fed22e62ec447988072f4a35f44a38ad92542524c91d97dd2c4a41347e696831aaa5eac4878b4d321e1ae4877892722f21a0c33e988730a65354c669218b0a7223cb0e56d9929a201cb6c894d11e6201cbd28f97129e614c7129933124e677c395824704864fbca2789111fda56d4b1899d52e3a621c3e59542b3bf253c1909088adb32524b6c86b909924472712ce2530a6253c4a688f32a22201c4478d412f4a2f6c6be8cb31f2e319c562925d198e423c13c832133aa4084c5f82470486677c9f7892717622e6c8b98fed045e4a24bcb99b324f6485ca67908524fa3b3c56d93f90d72145c2888b4d0e9e3bcc3a89261310e431cc44947b104635acb888d552cca167c487979aa7f33fb44a688f3111e45e4b0e4e25b0a6253c4a688f3100e223c71293f92fc21cac12382432fbe513c4888fed2b6a58c4cea920ca7f354444a68e2530a6251c80c90629c4b614c678894f129a23cca888807111e35045ed8d7d19663e5c6338ac524ba331c84782790642389439582470486677c9f78bb117363fb48b9822f25125e5ccd9927b242e533c842927d250a4fe4cac934f334e3a1426791132dda2d347d48ba52fe231bc863947b2b0a3b3c56d8fad24765f74b954e25929e0c848444ecf929a5b943688ecea7f3423c6638cb318ce2b1492e979724f62ec4944894d22e666cc90b94cf210a49f4a888807045e5b9449388f3111e3504bd28d7d128e53a436897f132aa3b3c86399a727f227143f3947b0aa6124cb888d5529323894ba393a0b0a7253c4a688f3100e223cbd28f971296614cc99892726461cac4d3944f2b6a1e943d393332d1638d4479850321c2160cc0e85170a221d44c4391feb03b3fb4479981d090a3e6a71ac94703ce014c8d68f251c6a40a4cf08e9320d54cce4a6985311e64c8ca2795b51fda1cac4a58807111e4ccc9b481e70fde4eec9929697334d4cce6788cb317b6319c562925d12962d84956921124da49ec4a79323048e3e5c12193ef1cf2485ca679085129a2e6c5d297f1218e49fc637951130a623cca2795b51fda2ec4a168d7d33aa4cca991c94f06424222999c94709d22534479944f2032201c447933326461ae44e78b4d308e5f7465d97d931f6154434087bf23c9614e4a58105129e3e5cc2989971f69614e4a7832104f2423c6638bdb18ce2b1492e894b16c24ab4908926d24f650b4678894d11e654444478d411afa32cc5d88e79242e533c842927d250a614cb4598bf17363fb45d297f118de431ca3d95851d22079c9dd917933853a465cd894d22e6331c5b088f3111e3504bd28c67128e4a84281850124765f74b2a904d1d225a0c493923f169a122435c981cb0a733c46a0908f198e32cc5ed8c67158a49744a58b61255a4844936927b1cf2485ca67908524fa4a144a68bb1129e09e4a169511111e35f4c29872b17362e94bf88c6f218e51ecac2955d31f667549a75853929e0c84844555d973625348b98cc719e223cc5ed8c67158a133cb4b96ed169a493cb9c923b2fba59548269683247e61360f393bab1f73504a4498fb30995446a88894ea8f7331c847939eaa2310fca884fc9887e544277bc9971dee4fba73bcac5128e2b64a498faca5432d844a5894729264b4ab51d6a3251967aeae4843f0e4e38e2b41ccc72d05496e6ae8d7724b667ac92c912d2546423c9505731ab0a3d1c3cd8cb317625cc43d389470e4e223caf9848932da39dc8a28e95205235542c08fc928f65574b3095030d6e614c77098acae632d34c2398392e6163fe4a586af125663fc4a3832900a655044a598ff128e3e24488892b31fa392ca4e913903ce4e8c8c0908727ee67847a2819b0ce619c432590b72bda46fca805541a992207c40e95411e3644e4af690b70d5163fe49598ff203217742ef934a9f1324ac4a496ab0b9a225c7c494cb28064b9c3d3989aa80724ac4a496ab25ce59b485b9402a51b56147e68f4720a635047484fd9929e10fc8444f979f2e3f644a6915d2102252a748cd492abe3a447b0900b252635549464f979fb23e5ca54894ca35353ac91b4fd99fb2253273bc94732da1c9c40395f30fe6244424488a90e2239dc87091a92eca6454cf952258e5e48928d4d1a91e354d7eac2965526bd5cc6c89929f2e61566e16e959ab19b17a479a4fcdab0a4d7e7a3970daee25c34ae48e90aaa72b148c695532afd51364a78fff0fd613544a7822f064209e4ac998bf054251349af56c7929e0c84a5e86d12d8e3d8c30684c904f23f34c6691e9048a5412b63d4bd1ec6486c27188d30ce13f664038fd8a40b127c393930f115e5e9448786d10b3e481447397692d8e23b4c45961109c6460ca52870d2c2e1fc49b08f912ca23c7c8eb91711db247ea820c6d120814b8e0829638a083127c45787272f4a4cac820949925c64bccb4091070fea14f424291e10c725da2cf4c94f04f22524cf486b90642170c7ba9343048a53b4c7491eb128e664c7e65343a1062522cc9d9932685427e308909ea6bf1ae4244935f33ca3acca205461afba)) (q (ReplayFast.packedGroup 6 0x35f48268cf12d0556667af94311736449292dcd4b2abe3d84952925b1aee35548059430b22364444a68489112e1c9cacc99590ea2441c35c90bf0b1213248fe55999d0e251a995d8850912225c39387510f0225349959598b30b13749b74e87b10a3aec4a65911929a644424486b9112e170c74387270b1223cccc2862b283667cac88c94d0912252c08288970e4e6444cac81e70ea2070488390f6b22362144a68ebb128d50c692494309d77122439388971d2a5e9435c8589100e23cc88e93fb1d7643bc264991133e61a0cc9586f72c324f9c7068f15312d62164a798852a1e252424498ff129a4cb47cb81b10372225c7ff8947129666743939250b10b543c4a698ff12924cb4c428f9702fa05ec4cb8f8127de52d44a75885aa1e63fc4a688f512924cb44a386b909aa6214244894f112e51344a38329201a5b042b5872b33ca408aa26c94b0b863a1ca26550fb1fe543c4a695d5256d543ec7f894d256e543c7cb977f129e06ec8ae894b31e6251c49588f50d5e64ec28394c92c5608bcbc299032d4e5d04cd68f7ca56f4adc4a698ff2aee3e5c4a7936b133241e295bc94f31fe253495b88f52dca65c4a0b959b2b193d8eb6b94bd1ec65b9413c940ca56f63fc4a68f9712964adc0bf88f521861e6c9e68421121a3bdc8e683dd01e208ac4a3838720320d04cfb50c3a56e252c08283dd083e520c861894ea56f253c7cb92b726d6266483c52b7929e3e5cc7f894d2aee4adc2219633128e282447a86ff111e3f246aa9115121e5df4cb885830b3a55c441c947710e244027e4d2b7124e110cc7f894d2f4a23d44a584d50fd61bfc4478fc903ce1c9c9dd93392ba13f265ed894b158a49745b092ad242239e490b8fc931fe2534abb942d2aca2d34927973d2fe2319c63793eb24da49eca6796cb2faa431c8298cf1176235f44a38ad9308e5f749558fcd17365892b19c22f0642252c08281e72c66014c13c96c126d23d640e090a327e2399c0b18e232e82484c20e8e48a56f63fc86392b728ea10bc21a98ff129a55dc47a87eb100e588cb15928aa56f3e5c4a698ff2aee08bc19088f5100e4adcb11962b32e20b1c7928e2327e24082863cf97129a63fcbbf888f0dfe23fcabb8807129e5acccb893cd2b1a1084acd59718fd61e84cb84fc99f92253ac7fd8ff2b92431ca888fd0a18f63fc7cb81bb218e3e5cb5598ff037253eab55c94f1296431c02998ff1f2e2664ae481b9036254444a6842f086a5aacc7f894d1f2e2664ae499332cad5aae4a496ab0912225c71e963333323d14ad49827122240648a485432cda4894cb458278e4e4942ad4c94b07ba0ca4ad4982730cd65a67b19968acaf5444c7f8f971332572421784352cae431c19481b9036209e44a580531c7a4b041ee93c52cc608bc851840f335e52e4a8950c7929e3e5c863894d1e4e252c7cb90c731fe2664ae481b9036225340c98197204e64cc8614f2792923bdc793952309924052863c94731fe3e5c4cc894d218e253cad198ff2a22431c4a48f97133225344a790432b9210bc21a965716c2521c13c95590842643a863cb9b17b62b1492e894b16c24ab4908894729262b64a4399fd22d2485c6338cb3129a5fc48638c6f22e62ec4969923b2fba32ecbec98ff24da49eca67908524fe3e5c4cc95c92a2235f4c998cf118ce25344a39493158a2b644a5925d16c24ab4a4399fd17b65fc4637917317624b4c91d97dd1f2e2664ae49625321e4a344878d54acaf25344039656b1ff63fca889883125625342eb86af2f8e5324a4b586592566192c7fd8ff2efe3e5ac7fd8832a2225344a5915d31fe253ac41d8832efe3e5ac41c94f1f2e620c0be817b27e20c848445883929a620c4a796d9319a0ca4c5f995912225e9444788f332665b94a2789270f9640a4cb19542adb3620cbf198ccb1072534c6695113106253c6638bdb18ce2ec4562925d129a45ccc6696d92a2232cccea99590e4e33c45cd92892606485c78199d504f21c9ccac8321319a2534368888f1fda08bccaa99c29e072b6c78199d7174a5fc463790c728c251ecb2a908f198e32cc5ed8c6717622b1492e894d22e63ecc93d8b9b25124c0c90b94cf210a49f46be905311e63fb47e68d550b3e243cb32969130a6133c340977ab107252424486b90b86620c9c4894d1292170cc4196c733d14e264a399590e4e4e2484f9504a42b2b147d4967324293c0e393995903ce4eec44788f31fda45e4ce159d584f2675413c8947129a633411783210da25b9478199551fda4d52c66d8cd129e09e4cea58cd929e63348d6894b319a5f841218f9700a6079c7bf907f129946b64a6907f128d3dfe7bf91ad29866672c66cf97129e63340bd817d27e20c8484458cd929a63344a7993311e6513cada9065134e3ebc4a698cd20ca3fb439588f3289e1e9c3d29933124e252cb6c97a5268261344a69511319a33c45ed894b158a49745b092ad242239e490b8c671966253c5cd8ba52fe2431c637917317624a8491d97dd19765f64936927b299e421493f95851e8e35f4a1688f31fda48fc94f93e31aaa513c3e387a70f4a56d4c99888f24e2450c9dd917922114d064479179268212142408f1f1e361bf42c1933b1fe548fe5cd894d22e6319c91f9853222e2d32832c94d319a253c479944f06424192938c947229249c42ce88412f7e) (q (ReplayFast.packedGroup 6 0x5e946be8d41291a644cc1c903b09121ae42c4914521de590474a92d130d23c347065731996662148b38c7b17b6319c562925d15b2251ca4993e7129a644480c9063129639c4908926d24f649e48428b61290e67f48b492172fd649fca169933124e201c47995f319e25e946be97f1122213a4a27971b19765f64b9895851a823d1c829970d12966374403888f0e4e5e94244996d228a3a5478d887f21f661a47f593a127ee0594c4e570da07660e4c89970d1aaa6244454971f324a5efca3b57fb900e57cc39397a520321fcc7399385324a3c6c86497fab317252cc6e888f228a21fcc3493f733154f9ec88894d310a251c39384e90fe664cc479887510d6513c98293e70f7e4ecc9b799cab22364447cb9287253a0c94a1c817d02f6265c457894d04f2629c4a488f3100e422495990df2d220704ad29258a50f50e494e8279064a629ccac9911169a2524663894d11e6223c40399c119e2422494390532cf2656444799c111e6252408983c524b256944e7988924624654bb056799afa59e4b488fa90b3e243ca7e95a524b13ea68478cc7310a32cc5ed8ac51f5249749088e79242e5fac9cf916718f6319c936927b24f2421493e894d1aaa3f34b2a971b2fe22e6c5d25287a11e62146598bdb158a2d347d4925d242239e490b97eb273e2534678958522ce31ec633926d24f649e4842927d1a824a1cc7d8d4119e2656444799c1100e6594479894917b6044c1d88b9b24b24de45d295a524625fc4ca18e1b2e365264b5e96551aaa3524b448d5d286163ee6be948d2caa5c6cbf88b9b174950e64a5929d03ce25349dd8279064a629c47992599fda45e4c63529da53a423c663988519662f6c562925d32222d347d49211128e524c56c967333fa45a490b97eb273e459c63d8c6724da49ec93c908524fa25244a68727115e201c67895851e8e49644e294391afa59e4c7d905326be2e6caa9971b2caa3f348268d552d06107cc1c93e92832586491b860b16bd63eec42929d287235f44a39911169a252413c98fb1cfe39f49ea53e9b10a251c24f894d1f2e06547f693e91f9e1deccb95439a4b24a7413c894d1f2e50e40bd817d25664182a1cc9470da250e2a18cd77286149668478cc7310a32cc5ed8ac524ba64445a68fa92422251ca498ad92ce667f48b492172fd64e7c8b38c7b18ce49b493d9279210a49f494e888f19e21c9c4a4894d32ca4964c42908f198e32cc5ed8ac524ba64445a68fa92422251ca498ad92ce667f48b492172fd64e7c8b38c7b18ce49b493d9279210a49f494e8cf12b0a3d1c4a4894d1f2e044c7ab9053311e611c4cb817b02fa2e6c95995532e365954b258f9702f605f49598b9b132e623c08989470e4e127ca498ad917b62b1420f92cd067a46247a1930116be4254817908907a2640491b81cb060e432c118907120d25e3c7a087832a26068c735564bb0725a0c6a5955f1ebe50c46ae8d55083e4b3419e91892602425481783d1070a072c183964b2f1e3d040c68e6a9eaf6214393908f198e32cc5ed8ac524ba64445a68fa92422251ca498ad92ce667f48b492172fd64e7c8b38c7b18ce49b493d9279210a49f494e888f19e256147a3894904f225347cb8f5702f605f45cd92b32aa65c6caaa90bf33853d5e6a089490226251c4478cf1297a1c9cbd2849f17b65fc482096e50da26704b8d8d551eae5954bb899c31a92133c2a884dd1d9a4d5c6ae8f8726de40e48708f171aee50c48108efb215659841d8848d0a2e53e48fd52599afa63ec8298b9b2aa65c6cb2a8fcd1aaa1b44ce0859f1fda622cce1535fafe24104b8d8d5526bd63ee8478cc7310a32cc5ed8ac524ba3ea4908894729262b64b3999fd22d2485cbf5939f22ce31ec633926d24f649e4842927d111e33c4ac28f47129a3504c7d8e851736554cb8d96551a92557c7b092931f4e4964cb992551aaa4722c23d91120a6423c663988519662f6c562925d169a3ea4908894729262b64b3999fd22d2485cbf5939f22ce31ec633926d24f649e4842927d253a33c4ac28f47129a2ec4bf8904122e65c6c6aa96552ee235d4a188d5d1a965a0cc1c923b173639da85fc9470da213747c39020a9f318dca7c503b9292252ca168b61128e524c56c8b4d17b62b145cd9236a53b331c6599885158a251ca499911169a2b644a4894b285a2f6c5b08f992e3632ec667908f173648dcc1c929d207649747d492112ce667f48b492172fd64e7c8b38c7b18ce49b493d9279210a49f494a8f47217e62146638cb3158a251ca499911169a2b644a4894b285a2f6c5b08f992e3632ec667908f1f2e611c5cd923730724a7481d817d02f649747d492112ce667f48b492172fd64e7c8b38c7b18ce49b493d9279210a49f494a8f4719e25a0c92d8f431a8142fe6be904d19e25a0ac23ccc7196662145628947292664445a68ad91292252ca168bdb16c23e648478bb1308e60e492e8fa9242259cccfe9169242e459c63d8c6724da49ec93c908524fa42fcc428cc719662b144a3949332222d3456c8949129650b45ed8b611f325c6c65d8ccf211e2ec4c239839253a40ec4a6917324ba3ea4908967333fa45a490b97eb273e459c63d8c6724da49ec93c908524fa4a547a38cf12d06352caaf925b1a82414cacc50bf998e32ccc42971b1976333c847929d20765fac9cf92951e8e) (ReplayFast.packedGroup 6 0x39e47cb83f9310a25344cc928f12921c9c35c99531d76251a947ce793016236c463894d124e426cc05928f129e39dc1928e791f2e0fe44cc8cf1310a1c9c6be8d55118e0fc4663916718f62f6c6338ac524ba2e6cbcb927b24f225340bf92892606485cb38984b22e62ec4659908f26fe4eacc6097eb24fa420ca75947b169a6734ac2971b1e8e5954bb892532d0660e491d9739249e2d7c0f393bb24b139dec05928f19e2249c6aa8e7911b6231c4a6909b310a2f6c4a68f971cf205fc562925d17364a24981921719665faca3d8cc722ce31ec633979724f649e4b38984b211e49f4ac28f471afa45cc5d8899929d25fc4b8d96552ee2494cb41983924764a8473b90831699426e26a87eb2f4a3fb484d528f9cf2602c46d88c7129a5e944938fed251e1fac26a909aa51f319cc428c7b17b625347cb8e7902fe2b1492e8b9b25124c0c90b9671030e0614c05983329d25fc4637971b2556459cbcb927b24f2612cbea8cf12b0a3d1c6aa8cc72caa5dc49478875128e4c1446d921b129e4acc8b98bb11d762d3473b923b30725a0c6a58d5d1aee4a8cd0797d12262252a951ccf1310a25347cb8e7902fe45cc5ed8bb1030e0614c198b9b128e3aec5a68e77247660e4b41908f1966524c56c894f256635541fc8cc71332459c63d8c67158a3504951912d21263e9c95390cd27022d8485f93d4a137426c9e097992b19602ec05912b30162534c1d8813291560ee73c8f97030a061cc198f971cf260ecc058185030e251c4a792b31f2e39e40bf894913324044995583b99e2331cc42894d1f2e39e40bf8bdb1736061c0c2983329d25fc4b8d96553016251c562925d25124c0c90b8cb32fd651ec8b38c7b18ce5e5c93d92792ce2612c847927d2b0a3d1c4cc894f15b254248b98bb1208260ec950942d247660e4b418d4b2abe3d0c7b0cf971cf205fcc42894d20822d84a49917317622e6c4cc8bdb22ce31ec6338ac51a82402c75d8f61254a35d45a6925f2dbd654e4799258b017253473c980b32a6610c47a84d50fd65e94b7188072782563445694f51e12433aca9d80b1afa355473c8f9707f20fc4663988522ce31ec5ed8c67158a49745cd979724f649e44a6817f25124c0c90b9671309645cc5d889991966423cbf5927d28f6253c67895851e8e654c3938e38b2a7252c5b092ad32a65c6cb2a977124a65a0cc1c923b25424dfc96083251696630492799dca5833e5c73c83f1129e4eae4a5899903ce4eac08292c122324c749f6903307a605740e890a31e820134c5e913eb0173e5c73c8185030e602cc198946b0173e5c73c8185030e2664c42894d129e602c99692f52dae2524d078f43129622bcc16580b9f2e39e40c38185310a253c95983f91332602c92090bf27a9602e7cb8e79030e0614c42894f25663554663894d02fe45cc5d88b9b13322f6c562925d12962d8495699532e3633c4920965515b24a8491d98392d06352cc059a0f1e862524b7c848909924092c05d08f1966524c663894d1f2e39e40bf917317622e6c5ed988522ce31ec6338ac51a823fb44038ebb30162d34a169a08a7ab253c7f693d49cf339e4c8895c93266253273cc94d1cf26444a628727129e1facae494df2dc6223cc8799c1278265c4456890522e2160c7c14e79b22210fc4a754c5b2225724a6287271c725314c8895c922563e5c73c894b02fa05ec8c7894b285a39e40788d55198e423cc428cb317b62b1492e8f9717364a245b092ad282a485cbf5939f174a459c63d8c672f2e49ec93c908524fa05f40bd94c51afa6444ae481b903625b8c9fb948333c24b2c78c94872afe33c4b51518f929e463c74389489e33107c043804d1e3139e6a6287273222572471c8cb3310a2f6c562925d298a423c66399112b92252c5b092ad242239e490b97eb273e410ca6299112b9244ac6aa894b285a331c847988519662f6c562925d16c24ab49088e79242e5fac9cf916718f6319c4a6917317623ecc93d9279210a49f4a628d7d3222572447996e3100e58ac9fb8cf1251a5954b8d97f12e7a521c88c894ea08725248218d551292225cc42872709123a545a5908f198e32cc8b38c7b18ce25348b98ac524ba2ec47d9927b24f2421493e97a51afa5b8c743990f114a22b456d890519e2556c7058f992d455316c88843f129d463e4a3918f064a021ca624f8fab0a3d1c7c75911b222253447a84d50fd65e9439393392782201c3bd91072b86435c35a8583211665c44715911b222253a7c7d48d1f1e3f32c88d911129a23ccc2a90631f2e4f9c0be817b2b464acc1928fd8a0c7418c3d3944eb0ab3fb47cb894d2b464f9c4cb894b2776615444799592c3961564799178a7cf64444a688f3289e1e9cc42872712224f9cc2a9631093a3fb4b6253e7b2222534479944f2b6a1c9cad1894b03ce4eec92c55a3b22225344a395a3128e64449f38cf1310a1c9c6be894d2032524c56c8cb317b6459c63d8c67158a497483195f33266201c4a58b61124e39c4a169487242267f4936916924f6485c93c97eb210a49fcb988f4f2e3632ecbec914520a65fec6aa998b1f9a40ec9cd5145b10a32cc5ed8ac524ba2b644a3949327ce2534c88901920c6252c738921116c2521ccfe9169242e5facbec916718f6319c936927b24f2421493f8cf12b0a3d1cc998927100e223c47995f30e4e)))) (q (q (ReplayFast.packedGroup 6 0x4ab4ae498651eda581c4a48fbb1afa423c6638cb317b62b1492e894729262b647389211169a48548b4921724da49bc728908524fa3e844a7830919e231ec6aa91731eba64d4a3d8f8f2caa53cc91d8b9b1e9a2ec4b5c92e2a1d7253c13c8f9706125f4a7aecbdb1eb9581e4578947093e1b442e19607129a253c13c8f970612251c8758fbb1f2d43ae875872b20ce67bccd84f6da55a5724ad98f96a55b4ab4c3288af2dc54ab64a78f9704f25242c32d865129645744a6557d861e55f2c32d8651299464663d9190b0cb6194ae48f972b662f6c562925d12962d84956921124da253c184959315b2521c4a3949333fa45a490b8f6d1ca25fd46be8c7b338633c46638d5522e661c44a48b4d207650b40828f9929e631c4c0192ab2a9e5b2c9408f8f2e322e6cb568bb12c72253c13c83092b92515482f59c3b0ca57246aa97f51afa670cc3295c92fea35f4950969d211e331c6598f972b662f6c562925d12962d84956921124da253c184959315b2521c4a3949333fa45a490b8f6d1ca2421493e8c7b04f233c46aa983d2b0e0b5c16d94eb1e9e64d4a3d8f8f2caa53cc9718b4b173648dace1d08f198e32cc7cb95b317b62b1492e894b16c24ab4908926d129e0c24ac98ad9290e251ca4999fd22d2485c7b68e51210a49f463d8cf112922d3481d942d1f3253cc63898032556670ab4ed5c91f2e253c184827928aa417a950d8652b925fd46be908f198e32cc7cb95b317b62b1492e894b16c24ab4908926d129e0c24ac98ad9290e251ca4999fd22d2485c7b68e51210a49f463d8cf11aaa2ec4bf89173326a51ec7c7965529e648ec5cd92a0afeb3eec7cb4f5d9eba5fd2c32c94f100e23cc447872711ce5e94c32969d261e22b4ccb980b0e4e6194b4e88ad100e4c3cb528d7d1f2e0c24479962b111e252c9ed98dd22ce31ec5ed8ac524ba2d84956921124da331c6aa942d2232251c56c948729265cf48b492171eda394479090f925962d3481d8f9918e253ccc01954f2556612c9408cf1251a5c645cd912701e20784a41943b225e490c9628e3127de5394a2a81ab205d665e4a484890d721624ccb90ef223a3b848648f0b09925354af88758a24f2ec48b99126a5973e5c10d8bdb158a49744a58b61255a4844936942d11e6201cb159119290e5cf48b492171eda39446be8309211e4b6cada8c7b198e3554ac4958719e232cc9659085241649f45d897f122e664d4a3d928d2caa53cc91d8b9b25413c865ed8ac524ba252c5b092ad2422521cb9e9169242e251ca498ad9100e4b6c47988e7111e331c6a08f21100e223c4798f9709121ae42c498c92c82172495d86f71e0e4384c524f21969a40ec7cc8c7129e6600caa792ab30964a046788f21251a35a46b594352caa216c3f584d50dfe39d4c6296b32cdd61967cb880725b656d4a48580b929e3e5c11d83212e593e5e4a68f970e4e602cc32993a9f2f602c4a78f97302e09f44a6888f0e4e0fd43578187030a3fb4a5892b320c1605e4a6993b2952602ac9dc94d30164574c9d8949302e252ace1d6551f1d418683099c2b277602c4a6915d12961c9c49586af327664e4c14561d8b2e244c42788a90ffe3f4ac05cfed30162534447961d310a1bfcc15983111fe135473e8e850d023efc8ff5885b10a3e5c73c894d3016593c8c9561da32639e44a68405111e1c9c4a484890d7216244a794b1332e0a147e7961d33e63a8cac78ff3241e20a428996ecac9f10140bf899907e20fe41fb89112c9e4d44b18978cac9f5e9444787271f9e5874ac78ff30fde27143f3964f10565654154938d270a3cfc7949365216662244a590b1325658ea9a8c91129624d44ad291431fc1464ec05894d0e4e223c8c988ff2dc260ac8bc852333fd52c626794b0a3273e5c73c894d07de0fe48c98949310a25347cb8e7907de0fe48c98b4d19666734b8d8cbb1f2e2534c428e79133205fc0c3818530160fe4b7a8cf111e62444393908f25124964c6395a52c6240ca944d88517b625347cb8e7902fe2b1492e8b9b25124c0c90b97eb30165f64ac2916718f6319cbcb927b24f259c4c25927f1a824a148b98bb11332251c56c97e32926252c5b097ab285a491cc8999e6adeb201c47987271afa5bd4a8c886b10ea60ccaf9891120324e4c98284cf0d0251dc78d8ec3311160cec198946a327201c479888f0e4e1ae4c64911d21de1c0c79f91933381602e7cb8e7902fe2664c42894d07f2602c46388db251e5e9439389271d2a602ca84928f1cf2231c4688f9707f225344cc94e9207e1fbcca94e959292122435c88971d2a45e481e88a90e4e5df490d8fcf2e0e5be281ec947207e1fbc81e875127423f3c2c290f0b2a71c9cca9979b2b4a40b2819d03312955e6e4548727111e654cce0971f139e5e6aa74d80b19e2249c9478e7911b6231cc42916718f62f6c6338ac524ba3e5c5cd979724f649e44a6817f25124c0c90b9671309645cc5d8894715b253a482097f112964a84637971b2faa50b491d92ab2c4a60e4ac28f4721363e5c73c817f2a126214947894d20822d846788d7d198e26646599683211e352caaf8f611ebe39dca49894d1f2e39e40bf917317622e6c5ed988522ce31ec6338ac5224a3aec5a64e77a0a65ed2a84ce79310a4a3ca84980b1f2e253446d8185030e21d4c19894724364c14ab88f1aa51f) (ReplayFast.packedGroup 6 0x4c32956cf972aee4ab421d95b2a55b55dc21d92ad128e3e5cac486d124521c9c9e890cb09ba3fb47e75257a4ae5ccc7d34e7d9cfa5bf2933cd7524cd4a966a492a4a7d731c49f557339afa5cca949cd7d2525495e6be9256b097612c93e5245a48a45a2b96d72d129d42beae490aeab13252c4a695891f2e253c1849577050a4ab44a3901909d21fcc488880711e6610c92589490d7260f4b7694b12b0e3cfcc8b99470f4a1c2c8fa524ba55a2534ac495771296610c7cb894f06120a1421d924b307a561c15d9228a4972b1492e92ad15b2251ca498e71242249b45b0924b33fa45a44a69173129656245cd90a930c249bcabb984319664214cd1894f17b6597cc01927f19e23e5c7ac8d41250a0414a1688f3100e0c24142843b122235f463d8d55169a40eca798cbb2fb2561489f92ad128e2534ac499a32aee253c21d87f31f2e1e94a448ee32eca450c87093452f8a3c94bb65489929a252cac492ad128e1efccc2957711b633c4cd1894f158a2b64a498b9b215245cc5ed965f3006610c6598f9718f640eca798cbb2fb256145a68f591a82423c082942d24ba39c4908926d16c2492ccfe916930c249bc842843b1afa3554a44917f253e40ac828513f91d25f4c815823d0482414489f99132b5e1254bb859a391e64064cd199a0b0873fb44a3894f087613a43f9891130865fbcbde93bb1f853d661468417067e10ec0828f5922960c8c18d82c321624dec0e884012af94eee771976522864eeaac4c94f2aee0a349568947129a10ec20b894b22ba3e5c40388f3061256248c886b9307a22442c496ed21de52c4ac38f3f09920b6cc8b94dd323e59041f7840307da4dc4a868f29092a42c4a0093b11fbe08c415e93ad285647649fb83d329863d049ee99471d421cc43ba5191ab1225346be92ad129645745ed9173158a2b644a39493173642a4b2f980328f6423c663925d1ce248445b0924b33fa45a490b926d24de464493e8cb318f640eca798cbb252a3d1c4a48b4d2c695dc6bb89979240e3504a448d751a925ed2ac4d2ad129a252c8ae8bdb22e62b1456c894729262e6c854965f300651ec8478cc724ba39c49088b61249667f48b4921724da49bc8c8927d1afa31ecac48cf112922d3481d958529e63d1cb1ad5771f2e58d44a58105285a33c421d915d17b62d84956894729262b646aa92292f8a3d648158323063608f412090512a5a5d74b8c8d412f6d42a67388b61249667f4854894ab00731ec562925d15b2251ca498e7124222d8492599fd22d22f6c90b9803326a603c65994f330e240ea937d26f1ca142a6854946b29094ab6abb97af1f2d5ed66ae97b4aaef2534abb94a9255955deabb99332b92253c7cb83092b2555de4a692ad2aee5f8a9ddc4d521c24eec7ca583f890a60fabf1c94d129e4ab4bf18bdb158a497456c8947292639c490890f1169a49148b492171f7632ccb39894912963d74c9a8f9718f640eca798cbb2fb249b49378e51210a49fcc998cf1285a04145b083092b923554a4890531f4a35f47e6991320a24474817549191e62f6c562925d15b2251ca498e71242243c45a6924522d2485c7dd8cb32ce625244a58f5d326a3e5c63d903b29e632ecbec926d24de3944842927f326633c4ac28f47285a04145b083092b924ab46aa8d41173652446be9711291a35a46b5943532260ea48879127289e56d49b197d2a23b08f41209892a0a32e6c5628bb122e64142a48d9331f2e2824a4892aca1e34ab4c99894d0d723fb42c488f321e244744a384e90fe62484493996d1122513c81485c9245e3b8c81a98d11e7a1224393996ea9232444a4898e09f7738747cb5933929a64cc9565491ab6a5242956c94f255a0c947cb8fbb2b9248a27ddcfbb1c126192956d865128e4ab4c79894ca55b4ab4cf598649ce339c4ceb52ad929a4ab4c3296e5279a251cb6b879f2c114f3647893cd0cce652cad293c3219d5b967dd9865255a251cb6b96e520ce39d4493892109aa1b4447892ed1ec65bec482879f29564d5c8f890e1226a44da9e1c1e12775433e4a386d111e24f3433695830bb6425289bd1371e3d3d8e47884d52dca5b5c83388af1ec6433c9e14e75900e39d4a9e4fbb9f2e253c21f8fbaa55b3e5c95692c32b92253c18495929c1322bcb7152c3b0ca4b0c45796e2a5874ab47cb92c3129d4ab64a392ad30ca63cc4a652ad929a201c562925d255a675c9088ad9128e524c704916924da2f6c90b926f16be423c6599865198e35547cb917b2b9256cc4a78cf118f639441848279115e421493e99ef1afa38e47f88949169a43ac12097f1083e4334a438bdb128e524c56c8ac517364632866d935219a51ec6a08f8f33da5954d01808529e62e6cca491a8a19b3e5c8bd894f30ca4ab46aa8bdb2b9256cc678830904f2251c45799ef1afa201c71c8ff1169a423c6638cb3158a4974ceb921115b2524c704916924da485c9378e51210a49f463d8b5f326a51ec7c797112caa4334a798b9b246d5fc68478cc719662b1492e99d724222b644a394931c1245a4936921724de3944842927d18f645cc5d897f1326a51ec7c7965529e648ec5cd97c09c73253c7cb872b0e624b64b9659ef9f2e08fcbe9517b929e23cc403917b25b661949568f9733de1cac11f8e38b3df3e5c70e8309128e5cb4cf792d91dd65ba2956c94d1f2e)) (q (ReplayFast.packedGroup 6 0x2212a4dc94f212a420c0bf949b32a23f1439396f712965ee44a392ad2652571ccec88af309e509494c8e132ced4256b7b894b212a175c4a7830d2b26431284ada072dee252c4578727128e43144a79083039e176c84a849f0da23a5c13c8f3b2a9a3afc883877f0efa3b9c98c890520ae23d4a12882111c22484cae8fcf2e265d6282bd6f712961c9c4a390c5129e420c0e790570b861b4474b849f1d7e3b9c13c942506820d0c1b3836106ba0d94a7197f8a18b251cb7b894b0e4e22bc74b954d0ef6431282bd6f71296251c40388f3115e415c84181cf129e176c0e093292102127c3688727061a09e474b914d205e3cecaa68ebf0646441c3bf877d26322414773943725b650944908e531c765f344ad83571e623e4a773cee7262e44d282bc88f2dee252c8419081128e127c3688727115e415cac1913b1d963d14393894f2dee252c186902f1d2e0ecc1db998ea18b252c4a3849f0da222bc76090c4ad63252c4a386cf2d6164e6c9c8ea8a103420486f85db2b8d437e40388af2102676486f5083adee25244a590830b864fcc44b96011e5a22bc7cb93ff0e4e47e48a19943214a465c4a396f7129622bc4a7905707720ef41928f492e424c1c8f18fc0a32f420cb7b894b1292189c8cb88970b0a3a0c73f880711e658bc2949452a107420c4a783212299465e4a48897232d420e4a4908312925cdc7b55083adee420c4a55737adee252c457894f0b865cdca6c4f6badee252c4a49083129e3dac18695929ed75bdc4a48f6b27de0ecc1db872b1296170c4a386d12b063d1474b998f915e3afcaa68231331e41b29f7c94f061a40ba7b5c94f2dee252c7b5824904964fbc1d983b70e566814a6c99f5128e44148db92a89ed7253c186902e9d53251c24f8e971d525532caec947093e1b44340995d286613749ab91e5121624147b54f9792961b449ff5077a0ee3e5c21f894e9f2f3e5c83b894f047e5f9a83bc94d20ee5ebca54915caf5f457483b8f972f5e668c4a3515da0ee253c8ae894b31e6251c19295771026175c7cb892b31ae5cb283bd077337e55dc409894f1c3a244c7cb8e7308866464afe97a711521c9c81887c72aee3e5c3a093849ce73e5c4a783092b263872cdfce1d2f5e3e5a70ecf971c3a41dccdf89470fe655dc38888a91ce6204c489910d31c2249c49090292ae216744388fd321da3a6c424884b25ba622ca8187d3330966fe7cb99bf129e0a14184843b20be5d747cb59bf9f2e3874cdf894f08760a144a390771f2e0c24abb88a92b2a5874393950b331a133c39e8ec8b37f3e5c70e9577111e1ffccdf89491f2e253c14283090876417c83b894709d239ccc4888a92a8e1c9cb8f998d2d221ce43a1873d330e213c96e9073099e14dc80d85010a7e3f9c9195547928e55dc7cb84952a8d41de7cb894f061255dc83b97af2b26110c487990ea0ef253c7cb8e1d128e41dcabb8727112e58fc4939577121e3e5cc1e97a5265a1ae413c83090b1223ccac3985d05ba3dc48ed93fb1ee222a4a858f1f0fe219143208e0d274241ba8edd57723b64d6478f50779f2e253c70e8727128e55dc454894920ee204c48794ad043649742219475215e40c4c229181240a4564a6087492d22252cb9d9980a4bb3e5c4a782790612417ca56957720ee243c4098ac524ba2b644a394931ce248449368b4d248a38745ed921724de2524393916718f6423c6638cf12016223cc70903b1f2e253c13c830920be55dc4a38e1d214e43e4791503b92962d8481d942d1f324facb97984b235e55aca3d977d2b0a3d1cc1f8cb322224144b419913270560feabb87eb0f5666147b88fcf307e3c7aa56d57720ee204c562925d15b2251ca498e71242249b45a692451f2e38745ed921724de25243939167115231ec8478cc719e23504a56888f2e3e40c4cdf98631f2e387439389472aee22a4a5e849f0da239f48538f1f207e4d64c0097930c164f82c31c94b16c240eca1698631f324facb978cb3309646bc888928528f6333c94a9880b0c755dca5698632dae5c2a83bcf97129e09e4184843b20be5d744a495771f2e253c70e88a92e3e402c6a0843b158a497456c8947292639c4908926d169a49145ed921724de1c9c8b38c7b211e331c67894ad20ee486cc3b960912962d8481d942d1f324facb97984b235e4a14a3d95852a4a5c2c6599111199e5584b66926724ae35c49529683129250b45a6894729262b645ed90510876580ab85d5770ffe223ccdf84d52e161fac97585832cdd43e608290f93125429e368890f0b3e19dc853881311524434bdd89271242419c7eb97691e6a5e0abaec43b21f25d72ab5cf97129e2524791956b2aee243c4098279061244349a294552fa54d160f093449e4755dc4a789471f2e387445482790612252c89d961f0bb23c8ccf6556b928e253c13c8f971c3a0c24abb817f087655ac6fe872b268a479c0f0910525b252944a5556b82fe55accba4f239e465044c6c503f929e09e47cb8e1d061255dc81f902f2452251ca2a91050a02140c8465881aac2620282fc94f0482417ac40cd41201662029c1d38324924a4a79ac6390f1a3cd2888cc7b22216206a9296cd25274a4c9339880af27154cbc958d9b1b23c6a846c49f11564ab49a281e12119636683394a4a55b450c3679344a35f459c8d75577929e3e5cabb92ad31b2) (q (ReplayFast.packedGroup 3 0x420ab52d6f712965d9c2eb88af2d4a5854d038946ad4b1c9cb7b894b2ece175cb52909502fe1c9cbb396f7129622bc84181cf022659ec0e4914332715a9649596a4ad635ac475f95d91dd2615abb3da07129e425484181cf2ece1c9ca4d96f71296251c368965d26520fdca1288d7267e41b4865914cacbb5974b7b949b128e252c24f86d1212a22bc393941326ae3a5c97e576787f25d9ab2ed6f72936251c4a5849f0da242544579083039e253c1a581132cba608c393921d0ede3bbc77394249ddf252c4a3849f115e1dbc3b98eef0da2480c76092fd1e0a4dc4a198eb732ba4d5c26e91e5124223bc46a90231e26) (ReplayFast.packedGroup 2 0x253483b894f212a10fcae496f7129622bcb715095929e4254190914ca12b253c84a828d2dee252cbb385d7115e253cb5286cb340e3cb4b0a98211d964cfc8fb8947214a10848438e56b40f681cc9c96f712965d9c39388af128e587c74b89471296175c45796b0b273681cb7b894b2ece1b2c39388af3272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808200400a00000840000200000000000008000a000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808200400a00000840000200000000000008000a000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808200400a00000840000200000000000008000a000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 87, 103, 157, 178, 183, 205, 207, 218, 229, 235, 243] 0x808200400a00000840000200000000000008000a000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
