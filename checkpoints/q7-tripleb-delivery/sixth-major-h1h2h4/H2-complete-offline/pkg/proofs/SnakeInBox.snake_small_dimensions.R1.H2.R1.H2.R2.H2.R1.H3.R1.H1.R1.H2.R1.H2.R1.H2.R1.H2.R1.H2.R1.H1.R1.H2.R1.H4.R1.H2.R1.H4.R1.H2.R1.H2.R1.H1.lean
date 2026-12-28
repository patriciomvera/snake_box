import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16a2944a835)) (.fork (leaf 0xba16c2a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x16224446889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f470881)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xee19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45782f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xd618c2582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4781f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f636c6985b)) (.fork (leaf 0x19623c45883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e22c456891) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2dc53897)) (.fork (leaf 0xfe17c2781f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc29833) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0x12622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615429813) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc56891) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432825) (leaf 0x121812))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x107145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746689d)) (.fork (leaf 0x10f18d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2e45b837)) (.fork (leaf 0xba1542681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16625c49883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c434851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de39c578a7)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842f821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c718c7)) (.fork (leaf 0x10e195) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1111a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4781f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3746d85b)) (.fork (leaf 0x19224444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c457891) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62744d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b859) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1422744c821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1d239c728e3)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xc21742a84d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da394718c5)) (.fork (leaf 0x1a22c448889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0x108a0f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe619431823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12781e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2444688b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d4568a5)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7506a)) (.fork (leaf 0x16e2bc53827) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108177) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14227c48821) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1b235c6a8d3)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xc217c2d84f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1d439853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043f841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac31823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc39867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844f89d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2744680d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3986b) (leaf 0x131832))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23346584d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x116a2b)) (.fork (leaf 0x12223c46889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1722d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2681d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x102131) (leaf 0x1ce39471863)) (.fork (leaf 0x16228448889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19a32c4684d)) (.fork (leaf 0xde19c2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e478881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc32835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1181f5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c456831) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2dc53837)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xe618c29833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x72064)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x18622c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc56831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1ca19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e2444788b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc59837)) (.fork (leaf 0xfa1742a81d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a2644a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023c4778ed)) (.fork (leaf 0x13a2544681d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c31823) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2b44888d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622bc568ab)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842c851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x117195) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x102169) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e434859) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0x107147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11218f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb155b2b4)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2e45b897)) (.fork (leaf 0xc21742681d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea394718c5)) (.fork (leaf 0x12e25449883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c436869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43683d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235462895)) (.fork (leaf 0xf21d42a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3945a8a5)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842f859) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c63867)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x18e31461883)) (.fork (leaf 0x1d21a432849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4b81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1b23544c859)) (.fork (leaf 0x13224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c457891) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b875) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1be36c6b8d3)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233464851)) (.fork (leaf 0xea1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x133836))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622bc568a9) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ca1d436865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45688d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x17a2ec5a8b3)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19623445883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c456891) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1ec3585b) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2c45788f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f47c881)) (.fork (leaf 0x16629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16224447889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb355f2bc)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfa1742d84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3346584d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec3986b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa34c62895)) (.fork (leaf 0xea1cc32855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1be17c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744c895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a433849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x14622c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1ca1d432845) (leaf 0x121892))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2b44682d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba354668c5)) (leaf 0x1722d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722dc53897)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021c428831) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613425843) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1161ef)) (.fork (leaf 0x1422744681d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1942a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842e851) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c71867)) (.fork (leaf 0x10f195) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12681c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x134838))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc48831) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x104147) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11018f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb0d5a2b2)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc59837)) (.fork (leaf 0xc21742a81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39471865)) (.fork (leaf 0x340580a012223846010) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021c437851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744d895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x20230440841)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12789e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da394568a5)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c638a7)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x79072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10c177) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b234464889)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2cc53837)) (.fork (leaf 0xc217c2781f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2744a893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61d439853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x20220438861) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1722d44c839)) (.fork (leaf 0x1c61cc35863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b45288d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c63847)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x112a23)) (.fork (leaf 0x1c22844f89d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2744680d) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13623445883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b454831) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc59897)) (.fork (leaf 0xfa1742d81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a228448889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce19c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x102a03) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0xe619431843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x19222424809)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10815f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10e1d1)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x73066)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c4578a9) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec598ab)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1da1b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16e2cc53897)) (.fork (leaf 0xfa1742681d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da39462865)) (.fork (leaf 0x16a2644a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778e9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043f861) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426849) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac31843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0x1ea1d432835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b45588d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2644b893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x107169) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1922a444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xee1a433847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc778df)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11518f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb1d5c2b6)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea394718a5)) (.fork (leaf 0x16625449883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c436851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422744a81d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda19426845)) (.fork (leaf 0x1de2bc4782f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235462855)) (.fork (leaf 0xfa1d432835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xda1341680d)) (.fork (leaf 0x1762b45582b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x10e1c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2dc578a7)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842f851) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c53867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15224444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0x101153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c457831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43b869) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda19416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe16c2781f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x118a2f)) (.fork (leaf 0xf21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x20220430841) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ca1b432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2c45682d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a232463889)) (.fork (leaf 0x1da1b435865) (leaf 0x128820))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844f899) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a89d)) (.fork (leaf 0x10e18d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec5b8b3)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac32863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f636c698cb)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c456831) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1ec3986b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f478881)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x14224446889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11a804)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cda1d7c3a70752085a1d6c99104390eae3528b18862b0c5410b43a1813a09621cecb1d0f362f443ca436b88962c9c21f845b164a2afc1b5436f824e04a410d436b918e296450f4369925624bc10c4349874a0e8c10b434386f60e0410d43419f6e3f1a158c2b11c290cee1588e1286630ac4708431d8562383a18cc2b11c19091e1238d2c8627091c6954309848e34a2183c2471a4d0c161238d24830f061c68f4303830e3472180c1871a350bfe0c38d1885fb061c68b424d849a340217dc24d19fd0be61268cfc85ef093467d42f3849a33e2178c00b19e10bbe1578c9885d70abc64b42e3855e3252170c2af19250b7e12a8c7684e709cc63342dd84e6319213dc27b18b10ace13d8c56849f3124159824f18750b6e1598c3685b32c5c2f742cf96261772166cb1505dd0b2618784ce858f2c7427b8501164e0b0e38e879885831e74387876c857f1b943738b36857b2c944628a5914410ae64628a5911e10ade71388db1c510ac670480011c150a860e88b1c84c7021c03e41bd837a1dba022c353008a0d6a12bc76d17621daa129cc6f18e20252126ccf5044633da0c3cd131a2a060e0c1872b163e061c5934183963a060c58f42499a062dc468242479a4208d469142458cf22c82084cce119be32cc5b48cb481fb332407e8cca8017002c66d8cc91996044c00582ad055e336c0848c89193232ac00582af04aa336c0848cdd1982330c6598cb5194e325c15b8c86822732745b38c9e8213332c6648c7f16c23202005c2b902120abc64d82ad191a0a8463e827318da044c1238249049a094c122800b1f8a3f0c5fe400b8016302a122c2451831094e12b8c22849b094c6184249849a3102123c24718a1044e1318c5e82130abc156825504e609ec6578cb1193a327c64c8c89191631fc6408c7918ce3164084824f049230e461d8c351852044c61341099892310c622810905610ae615782ad04aa33146638cb3196a0ad46558c9919160ade63b8c6f16b631c215accb5196632745b28c9e85670acc612821f184d0ace1248c2885631ad458d42af991e089464842ad84aa0a8463d4255855a0abc12a824f0492312c6268c45187230ec61a8c290222309a157c27b18b50ab61398c6885430a8413d826318b90a861398c6a84f7314c0018c5484e731841108c6284c7091c12a8c4e848f09341238c3e849b094c1268c2e84a7095c1298c2084af095c1318fc31f822fea131c00b1811095e1228c1684ab091c1278c3c848f09341238c2c849b094c1268c1e84a7094c12a8fc11f7e2fe212ac00b180d094e1228c14849f091c1248c2a848f09341238c1c849b09341278fbf1f7a2fda127c00b180909361228c128493091c60d8249049a3eec7dc8bf2849b002c6004249848a303a123c24704923ef47dd8bf48493002c60142479822091658a8c0c80172c445ff400980122ebc005424380122eb4005423f80122eac005423b80122ea4005423980122e7c005400780122e2c0054005800a2d1c0034235800a2d140034225800a2d0c0034003800a2d04003400180022cfc001422380022cf4001422180022cec001421f80022ce4001421d962e2c4c599421b962a2c44598421996262c5c597421796222c54596420580162c3c004420380162c34004420180162c2c00441ff80162c2400441fd80162c1c00441fb80162c0c00441e380162bec00441df80162be400441cf95ea002a0e6caf30015071656e800a836b2a6400541b193f6002a0d7c8ef000d06b64768006835723a4003419b91ce001a0ccc8e1000d065e46f8006832b23740034193916a000a0c8c8b30005063e4588002831b228c005418b8e86001a0c4c741000d061639f800682fb1ce400341798e66001a0bbc701000505ce37e800282e3197c003416f8cb6001a0b6c657000d05ae32a800682bf1944003415b8c9e001a0acc6110005055e307800282a7182400341518c0a001a0a7c601000d05362ff8006828b17f400341438bf6001a09fc5f9000d045e2df8002822b16f400141138b76000a088c5b90005043e00385b70009043600385b50009042e00385b30009041e00385b10009041600385af0009040e00385ad0009040600185ab000103ee00185a9000103d600185a7000103a600185a50001039600185a30001038600185a10001037e004859f00150376004859d0015036e004859b0015036600485970015035e2c8800881ab15c400440d38a1e0022068c4350011033e2188008819b10b400440b78612001205ac307000902ce182800481630c0400240af85fe0012056c2fd000902ae17d800481530be400240a785ee0012052c2c10001028e15f800081430af4000409383360012041c199000901ee0cb800480f3065400240778326001203ac18d000901ce0c5800480df053c000406d829a0002035c0b7000901a605a800480cf02cc002406581620012031c0af00090186056800480bf02ac002405d8152001202dc0a500090166037800480af01b4002404580d20012020c065000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c640978b1b1992333c65c827b193a1a1464f41138c1a0b8c6658cc902260b8c664862f0c1a18b413d8cbb19420b840ea825305ba0acc30482db18662d3461a462f85c633243068b19196a32e4316827a822732cc65c811304f518b664e80c1193d18ae76585551d990c7e18f8325042d18a606480c7042d186658e81a502f60a8230acd630f4a3592308c443042d047e08f8b1a85872c743ce82c282f32c741ce81790f420872304c609188d0b8e1718cd28907120c7c7460f89063e32306c2e319a9094e1298c7283ab075464145a784d2099c10d82d30b4e0d6a118c22d16e608c2305ce79070639ea2e2cecb13263b32266c353015e0d52262c005043512a66f782ab1bd90fae6e18da71b3d0e4e58c80ed16c603aa178c35b16960d5a175c4f905bd07660ec8b1c85bf13345cb84c4856b263c4c58b36855f0fac59542ad964a0b542a1846885572c8415682ab112e2c72156c89b163509562548b2a849b05a42bb42498bd60dca123cb25087e136c2344187843e1712065ce79072639ea005c2490c16091c0c382731a22093417582df0016095415682af19e2337c6798c9d056a0bc464f8c9d19c2337c6378c7101961a2c58c42f198ee322c1788c9f193a338466f8c7f190203e43548b1a85e332646438c97195a330407e8cd685bf0b7c65382f1021232f2175c2f102120bac6608cd9001633ca305c5fd1a7509266a68d4b0c16092469e460b84e63434181831305f717f469c427385f6182c1718cd904e60bac661460b99de0b8c6698cc9199633b46708b6b19bd0b8e1398cbf197a0ad413dc24f194509ce12782df1951093e171860b0c1a09cc13d8609049d18361298c748c17075464246098c16182458d8c450bd6310a305cb1d188a015462146099886014c62246079bf6001c6fe46059c6a001471b46039c860c9c72246019e0227cc77f454b8a962c947b08a871ec5152e7b084df1ec5120e2418f8b0a963e22241cb25090517fe7d382431f510bbe7d780091f610bae16f8cad05de07541568c8885bf0bac2ff825305bd17fe0ea8c868bfb34bc590874f1a610ade7148e27056e0bb4593425984b22c7a145cdb3051636d20eacc7f013e32020e8ccdf19c21bdc378821c80e72c740e8807303a917ee2e8876e8bf31c743cb45ef93c6277459b45ed8cce172c2e245df8306027c12c45dd964a28845f28a2282f32c742ba81790f2909861308b1e85932ca427b82c88a8f151c2edc54b164914be2978b2a8ba72c6c34185c391261b1a2e0c3430436011c1ba45bf809a0db22dec74f1641152e556854b165516ee58d86cb0b3e16e636b821c8b4f0994133826b04360e542d38b348b6f081c10482168b6b0d6c0228b2508e211a405a8079043516ce26a84e1166916c659484e50342131a2d7c6a3163116b65ae822e8b57099c0b182308b530dbc10d803901ed169e26a839706b51696104807c8b47116422b82168b432474491821c864f0c9c594459f96361b2c0af86c68b3b0d0c1aa459b943a2c92231c98708c625f22ccc26704bd01d612c825d00ea165e134821a8b2721cc43b8b190822164604880ec8b1b1bcc37a8b368b17296c52b8a5514b2087437686ef166d16267a28a5d1e8d161e5e389c68afb1eb459b457784562d5c11744df89be2ca22bac791163915ce59484cd1732131a2b8c6f90df62cda2b7c61d0d3915b63e087bd166d15ae3df87c5166d15a658e84b909fe122c1b681d1015201cc10d4567959a2c9c0c08b1e8ac723cc10c447d964221cc23e45559346267410e447d96421d1c334889308f9075e5ba81d68a9f297c5328b368a7b35a46bf45279b6609b46da4523930e2efc4c0412182422c6a290cb210e8e21a228dcb29089613dc285415782ae05cc10c4513887e117a288c70b0e0514362868b288a1f1df43c287688a1b13145d084c8858f13fc163450b898a2ca2284cf7504763dda281c70b0431118e0b5846289f73d147a38a6b14da0872091c123163513d64f8842c823b2c6c5af811c813f027c3258b1a89df3a7475944e99e1608e478644b79f2a12da261cb9b0a61130621f852a85eb142417a44bd95ce2c8225cc4ff06e111fe23f8f9e896f11fc7ce44b594ae295459b44b38cd61a7a258c7750f061dba21dc43b091912a62998b850a51129e5268b26893f127c36644a1963221cc334869e893f2edc367417d8ed205f43b3449d8e22087224dc4ff06e512562a4820b0a5d124e3e68702891f1524297448d9656158422f448b963a13fc21444878f3e1e8c59b44859e8a12647a344839f1215547c54481933e2cda23fcf99047e3e6a23dc47b163511f65f0886888f71b1c5e186c888f32c6c44986690d8d11be338869c83b7076c58e42cd859a11ae46d8b2688cf1d9c5ea876488bf2cac105845e88c706bc10e4455963221cc22a445f8a8a14c21bac37517260dc20b4c1690e2e2c9204fc09f163d11762968b2a88b708fc1f2857688ab2c644ec86770d390c46188830b042d060658e818109f20a8218ac31b062911362ea87a10edd10f64be8199130510d60c0848888672c7c0ba826088631edc3de83ac885f235c4be442d930a2f9c4c1442b842a2c7a214c1d516390fee5958bef154d0fd65668b2a87e71a8458c43ed88960fae2b0852887d327ac4f78b36878b158c58f43ad931a0eb21d8c9d11392) (ReplayFast.packedGroup 6 0x18d40d5859a8e2f280450182188e1322fc32f470390de16f4171470189b618422dbc2170b6e0552214ca5914b608720ebcb1d03ae10a237fc317018a1b9a308c4c716fa133a220c4410c21164658c82930b210a9614e82a516691bf616582c4833b00c4062819d0c811bee5958549042214ba37cc54901120f3a24ac4951655084e10a8213042d1bc604883ce8dd70b5427583528dcf00cc0d386408cf719ec309432986520cac10b46e589b62ca421c82c88da3136c18784ca86133c6c77b83088d2b3b4477146939d4e3b02348cea71d751a3e73f8e94856f0adc734468d9caa39a2301ce551cdd12a625486028d1736e46e646799b72374a2f9c5f31b4519be6c68da28c1336346d44311862235fa179c2f31ab5181e6a08d5a8c0b0bcc6aa45ff9a82355218cc3190d2a3b4a18cc2f70d263af217bc2f70d223aa217bc2db0d1e3a5a16dc2db0c0e3a0216dc2b70c0a39aa15bc2b705b60bdc18c8e1e856f0adc72b42db8bfe0b6c3468de48bff17f43458dce8bfb17dc33c8dba8bef17cc3378da48be717cc3048d8e8be70c442ff8d8086230c142fe8d6a860b0bcc1828d5684c70884009834904c50bce17e82f31a8500b6007800d043e0134188802c884b108c21244938ea2280c11187230e1a124a2ecc9f90bed152e56d87308a132bb42f9430395d6249a127c24f0605094e1278ccf04a6176467342fd849e0bf42a58cd08907142424146018c02120a367cf431ea51b367a08f528d973d0c7a846c99e823d42363cf211e651b167908f308d873bbc19846bd9d923b7a35bcec71dbd1ad67648edc8d673b1c76e46ab9d3a3ad2354ce751d151a9673b8e8a8d4739dc74646a1860e3982158cdd905611a7e6ed82b08d3b36bc6e2469b9b62371a34ccd871b31002e0058d768627002c6ba4303999e0bf2127c303049e3292181cca119750bbe7d082ee85f73e847d241138226357a159c1131ab9002e089800b1ac109ce1598d4482271a6417d83130606044c1398d0e8d330acc6a446978566351a177cfa305dd11fe7cb847e89073e14241460f9f02183a284cf5f0a1118067ae850886773d6419d43319dfa0cc218ecefb063913a677c84e90c023c12274c4e91e211a5675c86939d4a1a46749868f9cfa181e7338605856e394a183ce25060d0c06711830085ff388417f46039c3a0bda15bc3190c06181470d82b71c5518163028e388c07180c72342b19bd60ac2170cde905c10b766f382dc8953378c16d43198d1a0c643038de1095237c2303c6071bfd1a366e5868b9b6e19e66d0866f9b1618266be85ff9ace17f66a9830585e634fa17ecce504a50bce2ec85fd060a0bf46838ce305e517f62fe8d328bb333342a5cca1196d075661a81d4868330cc0ea42ef86820bbc2ff8fac85df0bbc7da43418682152c2ff8faa8a970bbc7d945098a123dcc2a58f688a1314247be433b86763dc42a58f66867714247bd433186621804784433189d23c5218ec31d0c023c1a18ec4e91e250c2618486011e050c262748f0e860f0c1c18482b71c650c263028e40860f180c727430186020c1c15b8e30860f181471f43018c06393217fc2ff06020adc71743018c0a38f217fc6031c950bde17b82ff056e38b217fc6051c750bde3018e4885630ac417b84a91bf10bde3038e0685c30cec17084a91bed0b863038e0485bb0cc416e84a91be90b763038e0285b70c7416d84a91be50b6e3038e0085670acc18481131a160c02159c5fd1a6d094e129830705fe0bdc68442538bfa34d20eac2e103aa094c16e82b305b61822228c5d9007e2c62222c451164e11145028b248bf73dac2808f6c8bf33bcc2098ef4884727dc2118b1a8afb263c4c5857d075901d603a8b1e8b4b088404e85a482ab088c0d2817b02a917b658e879d0bf101f6110808500f916b63d085fa8b57088405d809d00f916665738b208b1b099c0b185ad0b55162e10f85ec8a23088c288456f963e05d42cc453194aa295c2c6858a8a532c64337856e88572b345958ad5085614a215cc00505710fb61f68b2a85bf0b7c594452d96321a7c5dd83aa82432cac2988b9d0a59047608e81208173089405c46718f2a2c72336c79b1639199e2988b2a8ccb14a459545338a662caa244c489164d198e00388aa8cc31e6458e465f800222da11dc23b1535197650f8b248cb72924593465994a22c9a32bca4b164d08fe11f8ae08cab00144784653948e2c9a2c7ca4f164d090e121858e81e303c458c46518d3a2c62327c69f1631193611286628c97060c58b872e858b00041624239847227f2234c469164919261118154886f08e421b4647846a1d12321c22100f903ae0758b1881db03b458c40ef81de2c62079c0f31631190610f802c88e311c4592446d88da2c92248c491164d145611d851483a7074c58e4071800601c2263c4c71651132e2658b2889931324594463d84461c0a12dc25b163d097612e8b1e8577001c15d425f84be2c7a267c4cf165118e65108b248c6b288c5924633944a2c92318ca1b1649046e08d8b1a8233046458d452b8a562caa317c6cd1635184e11086128c5b1b4458d460d8d8e2c6a2cac6cf16350be63648b1a85c721a4590427b8d962c6a004c0090b29044e17c811319d233ac6708cdf02120b8c0898ce90212337c6708ceb0dba332c6678cb904f632741228c9e85c7))) (q (ReplayFast.packedGroup 6 0xe3473c46958d2a0c222b1c8f50ac523a65748b2081e303c458c48d99b4e36f241ec5d71079221658c8cb511091f7e1b787de8b2f099c2cb4491906a2362244c0b904d22c7a056c489015a1242394cb1908022c64062872891cf2c94388859a82432cac2b0820b0241239649c893d04310b161d182cb06160b1226cc03306a5134e26c84d291c710a42c7449f893e2c6a0c3c5cb030d238658c89d90bae193a2c5c7490b1511ae6d9884f1b690bb6176846a91bf0d5c5c68354915b136c2ce45a789b6169a256c0bb017a085a24cc499095a2c9c10d8a6b1159237676c8f4d1dd63cf418e88db90d23cb246cc4d50b662244206841b086d233e04883d2919b2e341e948cb89fe1b42251c4a314ba2c9a461c6890d0e086245ec3d716b20f4245cc051097122c64588b248b83108c4f885c11635195e593865917a2195a02ccb1d009213fc1b88059091522de023811c916b0d0c1ab48b390e2189c32847278006086a2d3c7270072169a458c65d179618ca457c0390b3b0c3c2ce48ad80060872455c8d70cbd097e58f825f16be096a454c0511635229e0ae88a5852608a23a1c4110e851c2647987089147104444d48a18b7a132a44fc38f1669227614c822890ef21dc43980eb00722c62069c0d101a62cd23c1c7470ed9115658c85d708a91a1604783d2818303043428b1a8cfb19f43c145b98daa16e244dc2d509b60d4a03bc22900ee08b244bc2d106b52246095812d1669223e26d8b250e2a2a1c3b3488d950e0c3c26444c19656150c260488b9656223422c888b0b45223659585490cce14cc107834891170d2437d488582120bf440f8cc890fb0aac12f487986a22e5c1ac48418a920f3a404c9e113d22cda3d7cae716410d063d7834110111ebe59283411e7e1b3c42087ae904f19a417146c386821eba2fcc5f90d850c2641385f9061113a62fc84e88d2f17ec34b44a98faa12a217fc7d505fd0c063ea83008d431f5435042b38bf60aca139c5fb04e50bce0ea85fb05e5044e2fd811285ef07543ea85fb05ee3aea15bc1d50bf61f5415b45f38bf607542f945f78bf607542fb42db83aa17ec3ea82db1d2918160ea85fb0c0917f60ea85fb0bfa3732188c5fb03aa0c42182c5fb03aa0c1217ec5fb03aa0bf2084c5fb03aa042234cc00b0d3118061a0860089070d04241433b86820cea363c8270d8d1b1641386c4863b17e418e43318bf23bc4198486d904e3c72434c8271e3d216e0bf864890af149c6e048519636041c2f385ba909716b42e887a11095213e42d8857043903c60798b4901e121363b7884b97961da20e9c1d316fa076a424cb2909fe069c28548479b660a246da4845870200e41ac484399c21b7466f48419e9a3d3c2c48f371e7520fe2e5883d91021d9a41dcf4510463d1a41cc1d50bf60c1429e83110c2a354241bc355106b0df41bf8b348b8309a413385c110670d0c173837681df2c640778b5701e5178e2f185c7030d20c659484e5033e132a2c8cb19007a10442c8482f8c163a1a416c7bf1ac520ae3058e82894b29742528b26904b21cc0488b18862723042cd400b8bf60c4c4158d4f10522094005482b8566002a414c1e71a79209e5948f17088a3c622fdcd0302d234121a0c5fb165107560ea84510681209613981128d031a042f4872a8337066c0ca8984904729dc53a821c8817102c20a8b3490431a042f48186903f33840978cde903b10041fc481b809a206601886408c5f18bc0a1860c902f025431383d4902b2ee432748138db21b6c59b481195061c5423344df89be2c92162c2e9058900d601a86408dc31b8436f8b3687130e2410d480f8f3a1c3c1608bb50edd203604c807e89a7134c59a480b8f3a0872404cf3f0d9e1ebc7a68f4f090a3cd479d41f59ac607d46b248078c2a35442ff42539a7a17fa127cebf1da90426127810904a5201601f85d701d91ffe74187fd9cb239b23fbcd630f7635923facf4514ee3d1a3f9c0f1008203b20f3cd6303ce35922bec57d04722cda3f8c3ad0a4610b446a863f04391f9e38787bb0ed91f967948f3a8f67358c3d98d648fbf026c05c47ab9ac61eac6b247db930e05ac4be47058e0a18f20a3c8c90e26296c318414199c2337c0a0814704351f6631e82188faf3b0c76c407f80fe190a3eace1705ae38623e9c4f7099d1f2e027819c829f1d9c0a7876c8f932f243b447c79e7a3d323dac3e104351ebe300833b08fe183c17d84b705dd1e6e38a87648f3336446d347978f861d92308c61116511896312896c8b9317240c347958c5a2efc13d4793965213742b9479196361b5431f862e8f0b152429547838c8a184a3b0cb1913ca175c3aecb190c4e220432845db89e2134c26745578aae176a3adcb190daa18841f9471f964a10a438f4759964a1c5454386348ea321bc290474f8186031410b4745939a276c25a474389ca00f41a9425d84b62dd412e474184321ce40c3473f8a0213220a4c14b02922cd239ecaa91656151c105852e8e7717340c347398ea61d4410c47378c222c7439ac755098d1cce0d082168e632c6429884290ba214b2397cb25166e12d453d86388e5b1d343a582188e57173c0c3472980621642393c355171e0d62022ca87008914463a585108e4b2c6431186d507e51c863418b1913a6188c36a887307e51c7e59286330c6a2314389821c8e37) (q (ReplayFast.packedGroup 6 0x366a23fca1308fd12de50984b6944f284474c4a2594123612511ca091b0528865088e9a8a672cac2998b870a55287e33485b90d4d2876593871d14b60d5a50dc41306a50b6e5048a111392399416d4a198a4e3672411c4a3044a208a50ac9ad0e01001e0038b348cf30a0459a45758cf20b72275c1830ae912960b084a4816f02dc049821a86a313ac1a84a1394262c9c7c88ad51f25284e7c885651f252846747893f1d210fae6d683ea941f06343814a0d87e62ecc1d5428984f22c7a142c289050a086a504cd79041a35ea42bcb1f1b3e36ac42b4a079656150c1cf852a841b083458f46e3888a1b8a238cb2b0b020e7c260446d88e22dcc236403b80760e0446f4a05807616724fec8db1e7927ee228835289b3104426c49f9964a296431949e78822279a123cb2505aa091a399c1a30e6527de34584a88a9f066459388d50cae261c4f5854e915b086c01c88ac93eb00bc46f49f3964a0b544f94115938e045432849f38a8611c24f6c30f106a2cd4278837693d30b541ad49e780720d720d6cb2514b222c20cbc197035a195a4f1cdb304ea36d20d7cd890a4e364446c4199833206bc32b49e1964e235432b81af0a4526064e48b1b1996207c182497f93022fb44bf49df89ce1322229cb29087e1604229465f8432239432f49dd89fe0c3c1b649d582c205524e8c9c9163633244218304910b165c13042fd93920bf444249c9993a030464f496b9b26369c4b549bf832a06ac32b49b7910639c24d8c543087e13045c38532935b1f343e7821893570d0c13f88349353059411542fd85fa04244218cca928b088410c468191ea1a022c7c4e509910d5e2538be70b1d015e0d281a7075d0106020805706ad04d6093813511f50f5e16e8dbd1ba10b864e982e080cb0f3c03283d685c3189c4b642dd90b60b72158c85b0c9e36b41588dc10d42375435482e109de220c3598e71120e3a1c3648e9b128a1b0a254c85b0951269e42d82e08d3f216c34f49a590b60ac215bc85b056d0b6e42d82da8d9f3cd459383071e7a0d043678f290d863c942c48f4c931314e429f81e4848714fc121418b8e36062c10e4985963227942eb865092f713fc286482f9ce620ba4b8cae7165512962a982288947128c252821a888b111459447358bd21cd23e1cd630f8635924b5c5271b7906260a781890ed915062a0824289332c9c3298bf10cb50e267a28f4714da1262065ce791cf6032c1c4496996521f4c5bd851a92cf1dbc4b2cbb50ed921d64358875166d258e3cf87a307d12586002821c8b8f1e842e3884c91e32c9412384db11e1256e117822b0532025432848f180f211c2434c6450c19022e04588f08e4b0d0c24d46f384d6099459a46ed813601722d0c37716a60dca282ce790b4239ea21acb270a0a10d234dcb190d362ec439244fb8dda1bcc27d485b9bbe0a646ee411390d2044c39d8d588227044c6b8473b9ac635946a88b811a9d12667a284991e8d1cd6339873a8dd32c9438a88c90c6318c45f8859a8dc71cd459045698dc61ba410e444f8ad2142a203c207089e216a113cb83044d0ff61fc840707fa2cd221acb270ac210d24accb2b06921e123e9c44b0fa51d660d1875892af2c64208803d0725253625682628a27144c59541e583ca078459a494b92fa2fa44bf49498436165c047806100ce016c05c49459d5e3d347618f3d1db2250e49688da9283171476a48378ba220da240c997090101563ce87110ed9014e02a8053163524ce048822891d70eb410e88d5130d20de0a2884c8d372c6431186d50b5d193e34d8dab1b3d05b6327816d0ca107162cd81c50c711b1e2d988368d8b2c9425a8b37156a19722fcc5f90d8d0cc619886c685ff0cc436242dd85ba0bfa159c2b31ae121a60898d728d8f21a4363430790d23cba180c3010faa0c1c73148d38602397a441c3011cb90c76776831c837b11440de45698a022ca22b2c565163d0a6614c88831631016602c85688e1b041438648cb91a623aa3efc0210fbd223e4f2893290a3232c59446f18aa61bc2413c4e5111d1d265908893104d1a063a48680903704144284759817a206a3a8c66911121b6413d473789b61d62380c75116411b9e39b8b288cf71f3c30f867a8da31b44594467d86361b9a229cb29062e1c02131c00d04c50b1622982c48b1717a42c544af927a19f224cc4af0931074e0e98b1c8c6f1f3c31b86170cf51b963728b288a8f23a42a38a9f0a5d20b64168d648c0f1a5c30349379656168c29549358b661322499c62711922afc4b6493189b6131a496ceeb06391c363868b24925724bc322842c924f013c320492389da090a48ecb19006603ca48dc5d708a20d4a386c4290e261972224c70d0c79111e2238449042d091620f83f8818303041228b18920f17e436245eb8b2e097a091c589164d047e272883511bd015602a85eb1639017658d811f16a6048a02dc05b00ba08b2436ced509d321b477384e884bb008400c8b1f0b2e026c12e49019ac615ac6b241f79ac607dc6b248ff84ba2c7a033c06500d608b2030c06100ce08b247dcb1907e62ec42d7480b8f42202a47bc4f9164d06260c4821c91e3008400f80190b2e1f7a244c09f09110f9e76583e71d9923be010801f19c2337c0a081351632210c58d48ed890a13ec59343919cf20e4473d48eb8e2e22ec32f438d9cf6) (ReplayFast.packedGroup 6 0x14aa46cc9cf0ac6271a403cd9111b20b7220bc4e1082d1c9e3038a6d100e288a376c725014e1c9c3f840eb853203aa093cb1b024e1bb2582ca87099d2be61338af88e0b1c643824b03814e02bc2d04b018b7a142a57fc4ff10922bec2854a6394c63d1257ecb190cee21cc39086d708512a9e58d81a7034a085c3148aa695f7069410b4af982ca15da3e0c04f0dfd17be21f84ce82a71f042b6815102a60ad42f74af79b7a269a510c88314412bd636e80f695df0bf45774af380ce086a280c5011651260658c8cb513012bc674386aa95df181c5364aed887e1e4a282c0cb044a1412538ce650c1629c2575c3ad0f620ad226ec4dd02ce154c2394ae19efe0c2256fcf7f0a66151451e41398272338256ec733098d218639c88610a51216e082885a849f3aac1278a3c847b3b5418e40bf817e0912119c23d04652b6e4698e708b5705c424f440d881a1bca14dc2150b55090e14d82428c4b26443124ad98442168a3ecc7390fb12b5e56683c5091d2b4e314824485f73b1475f8ed905f52b46670857119bd101e0d08406959f39b44fb8e5a959708541f64ac9918222aa31ec7070c790bee17f8ed515910bbe17d82ee9033014c40c4ac9863a28f2562ca7714e52b0e58d8b27143a27c41ab885b0f2210a23d4cce10ad2337a3d3c7a70f522cda560cba50a552af618682448e9321c43a44ab7821217fa550c63f0da528867388a199d0e28924d5ceb70d210abe1d782ae891f0e7c247494d94b6118a37dc00d06921bea2acc549012208b229dc5590a7517de02380708bdf17bc11c43999b1217dc4fb8a190bf904862a4812083f307e415d43958de60e641ca427d935609f441a46799b6636d4145867891971c4c323469f802600544a640fb81d203ec46543018d3e0c024d2c9a506011a8634f86a088ff269435042fb88fe0bea355ca210d552a665108eb0944b288475742b385662892089c1131449269e6eb89a6944735bc511449189c21242367c6cf163128d654c8b2a8daf1b5c58c45cd8b9a2c624d8ca35165522a64d88b2a8fbf108c4f888a906e11cd63a987348fa71f4c594470d82161c32276c01f0fbd100e2768402946f02f451b435786ae2c9a0dec16903791d463a88b1a85b3014c16c496b95422c7a05bc06b016d1a2e4b58b1e89531a2c2544447888e2a6245bcb1b025222da2f2c5e704f517262f285c8956302142d5460f8c1e3d1a48fc91f04712abe298823909692ab62a2852a95533b6475b8ec2954f027408c4a43812e290a2efcb2706ae196456a85de8bfb17f42544aa5958e08fa531ca631e8d2a8e6de85749543367c4b54395872a165a54fceb71d7d19561d684290caa087242dcb1b020e216a54ec21d153700142cb48b391662c6254cc543069214ca54bc4290cb118b67918ead1d8a3b6417f8a3d063a3b5475b8ebe8b772c6c2dc862d0b752a5676189071db224b451ecf35164e2c94791858914791f1e36487c6911f0eb44474a918a7a1822519c10b14650b8655f82e08d1717cc293868a951b0d0c1ac4a858c8a127a32ac8d5118e1952127c24f0639289e7428a2682770d0c1ae413799c204dc66f413999be04e409d4a7794ee12a240dc81b043928fe1b08a3e84f30a8c08c42759b6636d4235827904ea131253fc3071e7929de527868a94e73944732860b035505360a6865094e339b45344a6f846a086a520cdd5134d128e7a284a31e8d100e2bd8403148129b66b68a22912f0dec44b4a699d06289a15fc2bf0851299604883d8872b0e543794a61841e084410b4a499d0e1acc51089071d5e1b247618a4894bf08ac5b6822c94a314f46c94a4f8a7a19ba275ce5b1cd9096e275825a949b3afc525ce83144e3aaa415c82b144d129e21484a6949323743614a479d7e21b216ecdd105b9291629e8d931b4d290e0408642827704ec59a4a41852a15023ffc7ff144d28fe1ad8b4f06b128f636488db0f8f1f1c36148239e8a208c7a34a3b8f3a1c443b5404b809602f433e4a398c7e10b251bc0330059105e14b84170a811a3e10c867b8c8a19ea15bc2b70c161a3a51ac55b0a7714ec33341ab8d1a1a3a0cac1ab032a129a519c103075a18fc27a4a3196560e7c4d842899b660a246da46d78ba21b5c296446d88da2c920bcc2c3163a08742f38178945f23542914a2d8f3a1c3c3b74a29958e2cda50dcb270e3a29b41ab4a138f4217443b443c787720f1c2994a1194d61952504cd4f14122c720a6c14d07e51ffe7328e510c161ffa506c9d30ca1282630286150a7920ae7328e5b1cda20aa4fcc26504c1272659288c713f1101e0ae8406850b36cc1428db490b716e440d85e70c5b2efc316464982ba19223c2cb2b073e1e123eac22504391b3e2968451141a286c1f9460f94c629a459b45cd8cea1734328404199be23bc020821a896f183c25b45fb93a624a418c4537965614dc2ad8666863319ac4f889c68613284c36741d594222724504885b06121f540ea85fb06323b8a158ca1114260ac21a0ca13068120e650489c910711b0e50986c28d1f284434746ab94221aaa277ca1109dd0bce4e482f285ef28444e48a0910b60bda15bc9c914120ada2f9c9c9141217ca2fbc9c9141217da302c9c90c0917f64e48a090bf90c464e48a0906210c164e4830482132724084453d941214f234cca090d31002e504800b1b0e)))) (q (q (ReplayFast.packedGroup 6 0x2c6c5198b1f0e7a04643e08ad90e5904664e489c3087e2c943e085a3044213fc1908ae90b1e2c6c22c84570e9e112c2228ae71efe26f45e385e300fa094c04f88c10c5e086442e89d4805b163c01684e7111a2a0c53d84890b7a0c84040811900a2107c314898d16322c7c151809d0b4a049404a84a082332c644398b25084e2c9c2128b1b0d3606141ff402d89fe0c8421f844b164e116422b8445005a2c6443986d70d361cf458f402d9636014420f862915a62c7c1518aa70232132404e834b0059128636e88fa830b2c64439891b06b6128442683830db2204c32a82b515662b1c0c2823e805b00b42d14a2f963618bc27a8889056927e643a876e93ab1c2c0a749c995d22b9c27f83210a16015c58f85330a91263658f82a3154d033e4c780ce9297139c267473d964a10a424e85dd0e7a1c441e288e7875a28bc10e46e9957e1ba224ecb25085218d44e4849c913b20fc10c46e9964a2a0c374486b84f6167c15f45b38b66132a3c4ca9b0b711cc610389d485f316545e282f88df707b410d43a185460e82376c26704d222b2347c29d13f1033e4c583ad0baa033a0f4c1e9166918b62748a4d1da9089e113889c8bf706bc16e453d966a1bcc147822c810302045738b2a8a7724a4312426f84de20d2296cbc70e05148e3a7840507f1126e2de850c86d30da43474489834e2bea040c30f15d20202143c1830f120a82141c2870506086a1b9c7b905690206040843f09fe2e3c267408181020eea1a3c44b0a75028e4148a6c81032ba404040a19eaa0cea040c30f06e613fc0518b1b00a202842258929068e19dc4e98873164e11145928ae705ae2c0c58f80810fbe2c245718ae5092a0f144a5898702d6254c39888b081032c7c151820b09fe163c592844b164e111416b83810666165c26481a70b7a168c213809d08660d0c1128081085222c41e1895f026a02e2213c5d10a5a054442644258e6214c431188fa86e7028c0508b1b0096168c1088ab1163d0d1e0518b1b01422c6402585a304222ac458f4337880a2b4a050c30f09fe2b9c0518b1b00a2133c19980a104222c1a067c56d0ed102962ad85b28143126c0508afe80fb084403e40a395d22b9c0528b19019e0cdc1a380a3087e0c841d48afe868f10fc27f85fb064e2e3c26743378a8a10fc5748533163d033e06783ba85eb11640d385a30df50726592871114b618e2067cae9014a2c7c1058b2515ce033c5938afd163219a443986d70e42274c16b892913e22c1c5718ae5088a22c4559873d078a23ac388863914f6204c47d895e819f112c12a8561163d02be10682e2814f029c0578372814b072421f844b08b2033c052874f088a2b9c7bf82d70f82168c1d782538642160420283f9164e08440428643013e24a427a898b131a263c51985c51d6e2af4664810908460884592868309fe2c7c6cf85270132372417a8889112622646a883370e161c4410e8253115621941a342f5964a2c443178429075a22c411a873d06860f1417a43478bc60862129c69702262c9438a8d891b2a36ac6e0800b0d3a2904180860b1ab21c4410e87c314da06bc16e88d30d4a0c8427f8f550b1e094c59287150e161c446c481af0ac60b7472888d31cb220bc53886ab1532087435987c3158a18b219bcb250e5e2a04592872f1572166a17acb091295072658f80cf0b022b9c1058b06838b19144be40cf925227c4212844b164e28cc21f8b25174e0294222830f05ea3b8457384ff163e0a8c6648dc915c62b940e28e51068e0cdc54184c90392033a0e2c1090d2e044c27f830f0b1e34f43938d9710ae367c58f852700161a7452083010c1639943548f550b8a3adc7918b25164e2b9c7bf82d7110639c474386ab0d66241c51e892d0776125476c83c51d862a645388e5905ba06bc4378abf0e2a1c34458859b0fe20afc4468ce10b7a0712212cae915ce2c7c1058b0685eb24a41878b0d087e2c942258ba7014a111457384ff13e20bd427f8b0d174e163c7aa8ae515c617142258b2714663adc6e48ee115ce3dfc21289cf1ca214f2212c22109fe2c345d3858f1eaa2b9457189f10b8a112c5938a331d6e372421f84451dc21a0c5738f7f05ae161c0a98e510a790bd62d181a7009e012c44684c90666033c58f42cd885e0862067c20b09fe2c9c5848b2505ae0dcc1b880a7059a0bd421383c907760f0c048852f0abe0f14212852312fa033c4a9848911ce166c376871504ce093229ecb1f0a4e34f413981130016367c34e847f0422182c21f8b2508962c9c5d3844505ae3994354853d10de2afc38a870d06d622c42cd821d057e22340018ce10b7a07146648b03013a2ac428f80748a7b2c7c29382730226002c6cf869d08fe39943548f231b1236546d58dc11482220c7388e870d561acc4838a3d125a3b647618a9914e20eec72c8ab105ba33240d781090e4d07163e18e651b3e34f413981131e4604243938d9710ae29044418e711d0e1aac3598907147a24b476c8ec3153229c472c82dd0d1614f441c85ff196a16b46a84153964a2a0c46c89050e961c2c0e285dd0ece1dac214886b02a525464c58ae515c62c944448863096a12bc4a888b0857f295452b82be9623014c028860c8b1f067c2c740ed853221cc0764b0f85320e4a586cae7163e082c5748b0696170a3c07b4b0985da0dca583c3c90776) (q (ReplayFast.packedGroup 6 0x27a244fc4cf10632ba4590482f868609f4412c08f14bd203e7a68f3d11b624b43aaca9f1db5137e54384de8e7b155c55585328e4f1d5459047259332268459b42f7917e22aa0eac2f70d2a075437dc5c51d451ba634582dc85cb0254048845484530a644128228808f16841b88047009a086c17282168dbb0a8c09346d7964a0b5447840b3863e02ca367c31513ea085a1cdcb19082200cc1c94397853208b21cac26704d20e541cb839b04351ab610d834305ce16822dac4e50032006c50240b3960622f405980ab0b410e161c286f280d70a4c499406380c601aa092c31f02490a3627f830f106101fe04b807e81e3021c078427780ca16d2138c4ed04e209dc59a422f851a08ba352c7230fb11a7e4748ae70a65094e58e84ff00a2094a1e8c8cd07a101ae03588cd00d6018c1e8469b8f4a07b458e468b85fa1a5c6ac8a6d12d514a67a6833b867614a233cc747101d19462eb8a830ee1188e20080be8c1f1f3c30945fd8a922ba4573866689af135c26444f389e613222f1cd9f0bf916963078f4484f32c6c04e82788adf2c6c665881f0c0914a624184b715d20bba28ec4870e8e147443a89648a3b1d1c24389f88a0700341a480890c8512866b18d650c2a2c740fa86fa893b2c64048829312ad109e65a8b191636332c40f8398882f108c20f879087ef175442643c58dd22c921bcc2ed06f10e2e0b388a486db19e41c2809886bf05842bb434f842e29842568a4281530dc4054836c850f0aac143434d817a19020d6cb25118e06b21a5c5b911f50bd627786b2851715e420b41af8026005c0d74281880a0ebc05f427d86f60e0413e426b94c225620d7c45915fd05d60ba821a82a7165c1c586f2824b1d6410b40999b6636d4145828505020e2c44f402d861e00b2040c7f70f860872016cb1f01320a8c02885271b3e00b45738b2b02a6112c593843f164a3c8c2228f551efe2f1c5728ae31dc22ba404084ff1d6e1714305858f1a7a09cc089800b0d3a0494728834b163232cc43989d305fa1c9c6cb88570d4209ac2738a7b111a2f2c2de8dc9084e290444186a5035e2c9458c887313a6109449482f516322acc40986cf12bd0bd6458895d129e23ec35684f4835f332c1af8e651ce23a1c35586b3120e28f44968ed91d862a645388e5905ba06bc345836b116620e410e845111de0fda135c4ff15d2163c1a58ae315ca2c644e98bc715ce2cac0a9844b164e10fc5928873084a11142ee870b04d6109c2e8874d0a52194410c88c1069909ae5738b2b02a610fc592834b178e112c5938445027a24a458f8099054601441058ae909fe0eb41a7865507061f7c21688eb013e0f1445c88ff05ea106c210826b04ca24d21fbc23511690d7e4c8834f9632274c4948b1f041613fc112862311f6057c21684230fbe27741a182ed069d0d2e58f809915ce2cac10581530096168c04e869e824b13fc0168ae90b1e2b9c5958153087e2c942258b27088a2f1c5728ae3139e2a0c0928b1f01322b9c595820b02a6012c2d1809d0d3d049658c845510e6188c30e8425024a17744dd870b06950d3e4bf83c50add0a0e43787150ed904f6592871114b6177204cccc902121a5c08984ff005a2ba42c78d3d0e4e365c42b860b163e149c6cf800b0d3a2c6c5738b2b02a6112c593843f1e4611147aa8f7f1dc23adc2e2834f1ca21a8409e8cc902121a5c08984ff005a2ba42c78d3d0e4e365c42b8b1f0a4e367c005869d02a611145738b2b087e112c593834f1ca21a8458d8929146627c41058b2508ae3d547bf8bc715ca2b8c7708081082e372452088830506139c53d888d05e212241bf837d07020e0c1bd859701320d0c11a8655145e027c47f84330ab60a92141c60b0d4a39442e28eb71a7a2c6c5928b27088a0d7c1fb886f0e2a2afc33d828287ef332408487271e4606bc16e8e59105e1aac3598907147a24b476c8ec314e22a621afc4450e7a0d7c42283b8827b2c64659884310721a2c4d388830d4a372416e8e59105e1aac3598907147a24b476c8ec314e22a6204ccb1f0416026447f855f0ab62cd4152828f0d1e04f40df82ba85070a0c0a7435f84162c94222873d093a10a428e8be5157e17740e48a9d04990d3e58d8929146627c45928bc715ca2b8c4648a83024a07244958645075a2544317434d92be22c2141c59b11821cb213ec28304f90d2e016892915ce2cac0a9844b164e10fc59284451592115c57484ff139e23242c387df067e0e0c26489170912173c4a24337925227c446c425385461862113c55f084200220a9c30f15d221240a98ae7165613fc28581a5069108561a6834f072506162a48a6482a72ba45738b2b163e14cc2a44125964a24a44e788c911b2161c501815282330a6411340578f421daa016c02d15ce2caa016c32115d213fc5718ae5178e270c4dc89c113921114225843f08b22c9c592802d00ae0fdc1d7888d043e013c3208ac908a21f0458c8873084a14a428185dc805b272421f8b250896116422b89c113722f1c5728ae306422ba427f802d139210fc592844b164e116422b89c1137a2f1c5728ae306422ba404084ff0e9e0464273888d150629ec24482f10a460cdc1af838306ce2c6c5198b1f042a203439282350caa28bc04f807c8233272422c845706422ba419b89c313822724222844b164e10fc5928ac915d2) (ReplayFast.packedGroup 6 0x29820ffcb2705d210d20f1c205040607fc0f1879f10ea198a4fcc9f90ed52b3658c862108a92a16028848a8c931164324497988821e4a40aca85163516be40a85ae92ef25e44bb491f8536168a404c4ff116a0d223cdc0e901c22a0c2e789508403159456684c283fb139c26d84e5164a22043cd41df840207f40ef82051012247a59fc26d163d1a967aa8b291656082c7bf83ed147a10fc3524b3d96520c3c4b4492396562ba4105892308962ca259dc8f904712ce622589229667399430586a88a53236c294425b8b2e096a26bc4f109ad2cc62088338965f0e1c1c24037806e03da39ac8f50e692cb639984c896472c746a7861515fd2c5e42b8a408317062c2ee4b15963219dc31842c989be0b22589c93f0a9211762978ba708b90a3659486df174e0a32504ca090cdd277e4ef8b288cbf235c32f46858d0a1642588c5cb10992a7654e8eca8df30e9437c46a38d46399473845ff85fa17fa524c8830d5239c42778a48961b2c944628a590c652c0e1058b1e94df23bc09b8a6f03a12bfe6ac8a6c8c6718cc5924afd888a112c32b431b8636136247fc0870c85096e47f825a941b15942b08b2711d61e741ce4631941a2c62259cb190b7212ca21bc63116490c4e5928a010625106e59088930a4104ce204841b02660f7421b48d191a222ec32f4afb9b56370256fc43d090208723eac7c30fa91b7e59484ff061e10520fdc1fb0dbe0afa435c86b1635179658d8429057e179256cc09f0a492b561d68a3904392b2e47a882095932c9c46a8199032e0ae21edc3db05a20f322c6c58d09ca16d444b821a800f3b2c76683df000e1c920e2c93d0389248e595856109851c662a88922855f0abc595463d8e3218f2562ca1d16392b06593885b13ab1e3c3c5842906ad141e10c856313a906ee76583df1d9902e60dd8d3c80cf1c4432840098a0e0022031c067011e018c05c45098a120b624fdc37b13f50ce6048854906712a3676583e70c560ed411a8a8c92ef25dc32b46338c662f3431c47718e2a1dc255ec4ff11192ac62d18aad95ce2caa553c89310b515d62f985270ae91e563ca8b1a81a7112424980d28867099c2194a9d8e4a3b324f1c9e3098a11aa54dc72d107b2a0c38a883c83df07bc59a454f8a9e202a0b2c16508e51bae208803d0dd5134626d84ff09a12a3e30d84ae8863175c3b3437388620dca498c931165129762a182ad05aa29742394a878a02212a532c30f0e8e2c7427f8b00949b21bc4084a438b7a142a51fc169055928be272830f0075281638a895092f70c3c4bd45299e7a1b2c29449fb85a20d624fccbd70ec927d6664804b19650b9e0108023061e0d0c17384f70b4100d60d1831b006917be59484db0bdd261e2eb88108e5703842b1872a924323544ca89868f632c742f387a1073908ee49087b10475076e594831f0a15076658e81d916aa076a4f4c20b0aed1f563fb87d50941277631580030b21275647287489393111430844cd89ca00f42664833873e160439e480f9066086a361ceab1d8a1af448386c9101e1b0a4d5c4e9131b26ac76b496b8b020c844a2472b8e9a1caa4b2cb2b158214ba4aec3151155255e27d85a492a31cb43b3484996520c94424494f805a2ca24a2c39f0c4524d622883aa92672ab459545658aca2b54593492f821a042c40f87a9163524962938b1e9237175c43986a682d705c40b582f88e8308642f4874091f70c3c4fd42b38566358c08982731a7a2dfc6b246fd87062492167cb19007e0b3a185c30b0df91a9656f8b2a82eb05d458e468b81ca1a92140c30d05010c46188868a8dd30c4437447cb95fe2ca236ec6dd1635140e10885028e93280417b422990de08a20d7c1af16511a3e3478b1e868f0d1c595458f8e922c8220ac58f1651090e20a82428e632b2c595448f891e2caa090c121165519962808a8e89872cac261866485370e9414d407f817601fa146c28d1651110e221873085f30be458d432386461f2a104c20915611d6619287588cf724bc33d45918b223b2a478c01d00321282466c023003e1282463c63704312216214821d11aa195a37ec2cb147e1bf2425cb290a162dec26747b5863a3b5476b85c51d461a42378c873012d1a6e405839c84772a2c11d4685846a18aa33fc71104ad170e5598ab9166d10962128b188b533b2c436454d821a15322cac2d7079d164676683e70f69153658d85b9043a18fc2ca4525963617a433f85c287c70b5437843d980ce16a219cc2cb079d07860f081f104ad0cce2a683e30d0907d627288de838715241cf83ce826304c415d417583ae0764024817481a7060c15040c1818219dc2c840d190e61d1c42540978e8e0152034cd631aca07c434d8069012e2c845738b2a812f132459482df012e0a8c58f409786660ce42708b1f012e0f8c06880d3014a1084004409787b2149428f825c80d31a6c59481a7164201a40e180970b4625c20e1cb291ac61a6c0e081bf034e01a40e18ae71641070e5948b2b0b4600840fa82110237221458f40699652358c0e081c30d3635940f8861109c20ce419988c700d2017c1f180d30842046a463c1a5034e231c1a483d8918f2c845738b2a917b2b9c59543d98a92023c1ec469b9ac6359434d8342814b157c05248b59652069422c82de91572ca426d843f0c210a6e043829a808b2a0c02248a589b6))) (q (q (ReplayFast.packedGroup 6 0x26bc08e8b1b19961a2c0978ab71236293c3f68d8882af2e243d8815716422f1c1718ae515c619e450a87e90fde1f8c47988d712ce161c23187a30f3e272c5c141579b12293c2ff8ab7196a33244ec85d7063223cc0bb88d502ae1e744058a1f02de28e20abc39d12ce1ac40ab891a82ef2c743ed897d038a1aec2b1839d02ee1e7c2a74b898c2a2c8469e8ccb0d162adc4ec8a4f0b0e36244798a1482fb3c942eb8ae71eaa240c7bf8ae9142605f43158ed9125a236c3e389231e692e163058a18891b3dfc7aa843f0f8e123479a45fb9b922c845c085ff170a32d44798521135a17ea5c2c5ff170a2ada5c3c527100d2e0630a8a5117012e1665a8abb1995117e2b2845e9707266c59b43419cca3a8c7aa8e5b105639b47558a251d8a1d5475f86bd05fe24b446d83411e5213a476a8ecb1d9a0f9c4d18389032123765188b1e86773b0c46e833a9703372458f8d9f16ff369c5bdc52707ad2da64a084e893c31a2c58f4593964a23a43728b268a532c845738b2a87ef2a0c02a880b07ee08720c9c69312823b6c18e82ff0a5106467aa86e516d1063e58e818f11262c820c7c001163a2c7c2c98727031e2c9c0c889f1163a064c10089e10fb605e22c9c20d042600940148b210b262d125bcc2c316ef1ec44734841812221021d0c3a1163d25e65948013001e06844bc4b75887e2ab25b9cb29064206ba5a8ce5916a11c2610c88e511ae1c22345cb191636207c65a8ccb1b92185469e84a91b3d039607a80e50e2e1a2a268c43f09a12dc614d82168cf321bc33c49ff813e140a13bcb250a860ffc13b4155801e084c0aa498d9cb6180a4a0c941131922867558ead03563a8c4e78e5090eb2ca44508ba710e923de22289ff05be23dc594472783521c9c58e45218a422c825b5cb6b0d552dbe30a8ab7149d26a613389a8904b09a44124b6d944a2dae7328e6c96d33cd43e34abb93b20c62511cb250e2a2aec54084368e7705a438a8b250a86091a2d3ca8308610e561ca85a685fb0bf45368a230e7617fa5b3c557155614ba32cc5650ac219625b2c55b0abe20d25b1c52716592d8658d8cc910861812575ca6d1052042227ccb2909f222d2290c8730a41263e4c787a715d52d6e5418b5a870b2c7c4748384871f0d2421a438593fe2cac2b084450416130a0a9c153071e165a0a9c38502a52d7e5a688568b7f0c7c2df8216933708fc4cf899b043910d62b0820b0869261e440898696bb17fc5274b5b8b9e281259fcb3f0c8d2cb66ce8a4e95bb2ca42728adc96032c7c6cf8527134b369c57b48219656082c594829b0b4616c44ac47419602353c0058dc9134a2c0458e8b1f10de2ba45968b2b16520c3c6a78b5912d22c9c5e384751ca22c8c5ab86971996332465a8735168a1d643e787cd135a2d6c2b185d70e8e22fc41087410e2e197a5adcb2515da10fc0d08a34934b2d3c4d24b599b9234f430a827315fe2d52580cb1f16522cb45958ae90dbe34f45ac81091992012c404830f09fe11d472888ab164a2a0c38a886f035e0a6c10b85a30e7a07fc5808437121a1d9a084c10914da288c39d8ab696b32ba436f8d3d04e637245aa4b5795f22c8a577cd3d0c2a2bba346c60714a218543468d3c962f1a6458b4b5590722d344d2c64f10ae2692069ca0301a52b063c68ac085e72be41794a259d12289254cce8915311aae74486aa91a73a1c54c46a391a61a8a5a9c8d31ce5220e44186a296a3220c73949a79b7e269a16ecdbf05b90ace1598d94969f0acc6cb400b8566002a089c1131b292d360898d969073044c005460990721822337c8390cdd181e41c8d9285fb0bf4303469785fa1a5a084c1090c0d23462738501099d01a60348b1a887310e4594457591a20862188c3110ae923f647e8b2881e30054078497992f22ca2589cb131655134618784d092bb25745944a15942a2c82345c1010d152d165a28b2089af135c5944a85950a2c7205fc30d017d19260d0864895db2bb4594443388662c7a4bdc97b16511cae072872a83bf1bd40ef45af8b5e2c6222ec45d165518f6501863c838b27c40e24911922624443b347718e8e202c3b84b4b91e61d2649c8748965b2b9c5904a0590de2812485cd59121629b258bc64f162d269652089a4962f2c5c4d24af982121a5a23acdc908fe11d408982b304e61a5c6a88d4f1a7a042417e8ccb196a11f41468b2a93c72c7c6cf852715f5242e14488f10f86278a23acd9f163e002c293869c81ef0dbc07b446d856636240058d950c9d107e51988e684f32c6c20f827888732c9421c889f08ea11b247ec4e51659140e0098502914f23f448585868843082c57c41e3910e078a19cc339042d0aa60488549114d09de59282d5073e09da004c2a908420022453c20f114d2d2616a84d884f32c6c0288278806f01ac149816304360dbc01b44c591de04dc26281d08127024c2bb49418d26250243dc3150c21198e43d866290ff21fc33141fb83f612d25a3c9f10b0d2d16341841a967300fc01e876686272c9455f8312923b2ce4595408d963212b41b7808d12392d0e5e382e2931b3a8c349898c81e32c643a780f096832c6c2f488930f29289e22282de91c72c642eb816c90eb16f4264468d83ce2c7229ac8e3164d10d62a488e9089614d21f1ca271cca1a32174c09100ed02fe20280be840b10441f142039662) (ReplayFast.packedGroup 6 0x9dc35e8a69120e39b43528e59125a0f5c76c8da71d9a0f9c528833b87c21282144cec3120e3b6449686a4850f295411b406986322ca43c682ab00a601a45958aab11ee159c1fd40698dbe077c593806916520c5c18c878d0556014c38a8b7309fe2af414482df050e0ffc1cf845702ae2b4c58d86bf0d722a3c58f818d085e15942b38494831b1cb444e4069831a1b7c034418d95ce2caa034cae71efe21945718ae506320cec751878d03be2c9c2c48f3516520c246a882ab10e2014c69e88370e2a2adc4bd848b09fe2af479182df050e0a0c41f8069088a06343e282d90be217641818a930cca0d5c52c84290e8a14c425a86fd090208e21d9c7c509010e663dc8a9c87132c9c3ed8a96856336444d24289927224f4396871509fe2af4069883f11c901a659484ff061e182c7328ee11eaa394475b878d1aa20c2457c8d5915d62d3c00582ab00a6108c35f87df00b201a41f3828914a237241584341828a04fc3b2433b805a2ca218ccae916522c9426d8b75061e1842184cccb0d823322175cb5316d90b6e16b81c284ef3a8c36140e381c624d211bca7b0c6908c63058a2083bf2ca422582ea83231c542d3418f807a114458a417d8d92286419d41779d8a064a0b9c5090bc105be501844882af280c288412785aa150c1e740b581c6039c1184041887e112c2538b248057049c5928529087e2c84012802b00822c7c5748ae7078e226a020c1a3034e2c7469e82731646353c0158127004a2c944518cb30bfe2e046e48b4d10ae29047288e5916a6136c294843f0a8a1b5c16a88df13e602d40208b21113609dc770800b0c9e0c044418ea309de164c7928615163e367c75b87af1efe055c0b78d890a522c94590802b024e00944518b190cee226c20982d5087e136c13b8593034e2c7410f88930b06285444f8439127214040c78b4682af332c2548603144a29c47618eab0d7a1d5475f8907125a2ba434f843902ad05be2948b1f164a3adc0d181a7163a34f41398b231a9e00ac0938025114632cc2ff8b811b922d3442b8a411ca239645a98b19087e136c13b8ee10016193c18088831d4613bc16a8b21113615142c98f250c2a052c3018a2514e23b0c75586bd0eaa3afc483892d02de11f42c1869f08723dfc0ab416f8a522c9421f812709b600ac13b8ee11d4637240d38b1d0346185469e8d4f004a228c65985ff029639441398b23170239643018a711d562c7c75b8b4d10ae29045a98a251d861d544968f250016193c180888309de1af448385271b3e151436b82d511be27cc05a80410b262c8466582db128213a45748ae708723d5457041579eaa0ecc2d4830882972c7c6cf852714ed04be2c08a30824f2c845e385930a52069c0d1802500561c9c09781a3034e1c9c10f802b004a009c01485290b26049a097cb19196621cc4ec88e111c6052c5928b2115c62b9458c8bc710e623844ec88e3025a372458e8d3d04e62c8c5a688571482353c005864f060232cc2ff8b810d4611545738f7f1eaa2ba421f8f250c2a1d844a389551b123b3475b8e6515b604bc7328ecd15ce3dfc7aa8ae515c62ba44438b1f1b3e28c42938923149e3b844fb8f351cb620ac7368b6b15321acc76189071db224b446d87c70b4a23b44f581de825f02bc50384c1160e080477083b9025e1b9479a412f82de2c9458e86151a9e34f430585ef02ae234c28088ef10562de4097416f9d863b6449688db0f8e241c35b860b15e1052e6e48b1d1a7a09cc5918b4d10ae29046a7800b0c9e0c042ff8b810d463a8c2778b2516422b8c572812d10e62b9c7bf8bc715d210fc7928e6515b62e140a58ea3170a34f45738f7f15d23c94592861511262c6c6658b1f1b3e3adc5188ec31dc21af41a089070952337c09b86f70d0a3b644a1848c829714841068a071dc23adc76186bd120e136c2f7814b01a228fc2d6414b8322140446d82c3125a18ac76c412f99960e62096c4fb11da1bd42d24127825e273c58e8b25087e2c845748ae7178e237458f88a9078e24fc1df80ed025a2c845928ae915ce22a41dd843f078e0aac449812702ad04b622f82e3041a130c29b855f02de28cc3d88b4713e2239c5bc8a0d0f3a1404468850f12ce133c2eb8805051e05cc26980f30ac6052c096881482df2c845738b25087e2ba426188a9078e0efc1db83bb163605bc11b84ed02ad05be5908ae7164a10fc57488a9078e0eec0938157964a150c21f84db0dae04ea097c4111d462c745928b2115d22b9c5e388dd1dc23dfc5728ae31e4a34f41398b23169a353c6e4812f0556224c443885d19962c7c42b8b55156e22a45208b81127e1a8c75b84ef02ae26d44dd8e65024e2b6c1a08b8513c23b0c35e890702fa298c2d283890dde120448d815b0859055e5928b2115d22b9c4548eb7127e3a8c46e8ee11efe2b945718f251cca2b6c1a089e113b2161c21189eb116e16945c28ec30d7a241c24688db125a3b6454e868514fa284a097cb1d164a2c845748ae7178e23747928d3d04e62c8c6a78b1f115224fc6cf85fb1d4634f41398dc9164610fc5908ae915ce237458f8b55169a215c5208b3309de399422f8eb71dc23dfc56d834116422ba457388a9127e367c46e8b21178e2b945718ae7163a18546e48d4f1a7a248c172852701da27dc17181571b92149c4fb8b21178e185469e842313e2)) (q (ReplayFast.packedGroup 6 0x7f66ac8aea83cf3c8c75b846b0c560f5c3598adb170a2a520bbca7d0ed10406479893905ed0006574800100d2040411087cf0c362a3c2968b1b165213fc16f8ab100961152080c00110e205dc592810110ce0644573828d1655040603480010a5a2c9c0bb81011649079614d812483270414085871e82032ca427f8ae716560a3416f8a9b088a040407488bf11e6197a0bbc06916520c3c4bd88ab0a5a1f4459540e39b3e038c58f41178c0e20a4528408395f22d7c22481e71a7a181c580407b96be2d545208a4880cb2c9455f88c1116101064c481e50ab614ba000c041097a2cac00085811651000602083ff097a2cac1cf830d00021e1c6a881171b3e2c7c7bf8f35164e01a4438805316523d542298b730dbe253c3938a6509fe2c947918d3d1d46111422b84c913be075c2c4871504e62b4c27084d50682356458d8cc915d62d3442b80650c1639946a8800b04e60c341ff839f15a633246ac8aeb169a193c72886a10d5213bc58d884309fe075c33b8871044a043420b84b90a4602a402c8dc906fa0d0c659875b0faa0a7452082a500f6020c18884a916ca14e422d87ff030229cc4508ecd02ed019603289ad151e1cb20bbc6b502ed019659284290e6e18e42ab82d71176019410e82350f760d0c0fe845110f10006474804107fe12f4595839f164e2c7c0008193164a0c34088821f01d2038433b806910e22ca45b986df104e20dc5028611129e29ec540844508ae168c171827915a62b944dc89bd0f2210a416c88b105ae1be216cc7eb156a204c353419388a62caa07dc10905fa332414d8cb2800312f4595867700822c9c0348871061a0b645928ae915ca270c4e089bd16523d545b986df09fe34f441b894f0e2a0e7c1ff83c11b920b8c3e687cf135a000438b80fb15a61f543058ea31ca239941398cc902122d3442b8a41136e28646cf883908d61a7423f86a909de2c6c421804107fe12f4595839f164a1c545938589061a2c7c33b80691d6e1e44761821d15821af46a881930f6e1b64429887e85b3114c5954041955a253c02042a1821227d417e418d8096247a0bec8591335010658f8b29061e13fc33b8b2700d221c4146873b00821e2c3bf87470a421e3c22f876f11d208343e687cf09be252c08888ab13be08644e48457164a071c46b848915860e84329404196521cec75b84ff1dc201a40298d5108c6075c0c6886716520c3c146873b00d23b8475b8d5108c613fc02981d7031a21c45748a2714ca12f47bf8ae315ca2c9c43a84db164a162479184df068213542708d3d04e63d546e4860b1cca3a8c7288f351b3e0c0c08b82d90bb22a4c3a588e509fe014c0eb8d511ab23d5475b8e651d46332c66489f1151e1aec151872d085e10b415088d70aca060c00481cd02fa29b46b2882d0f8a1204332804086072adc0848b5f16aa290435489b709de286476182770d7a1ffc4838b7b147a369c4968a5106063b621d0c56507410c0e46687f713b906361468b29061e13fc33b8b2700d221c447482e315ca2b8c26889df0a161f343e78b2506820a0c41f818d0fce11143e287bf05b2235c2f885f50bb20c0c2a58a930c9619941f44463851a34f4139873b1b920c3c27f8b270a5a06940d3820d0fa21f343e788e9069213045928589000212242458cc9053632cc17e85ff08c5122e5938b250b1209cc55b810908c72d541e7445f8efe1e0a1f4c3570082296452b874509021bf41f48aae88932944580406990c601a2157cb2b0896160415741cf839e28a21e0c30f112e27ec228882683273c8c55b8ea31e6a2c9c7bf8a511b4e2dec3ff8eab0eaa3afc0c982ff14e628f4254831d19663b547658ecd0d0a26644d0884505ae0f045118533088a1cba000c00108ae2c140c6443d9b4e2dea13ccb1b0c5209e410b4439922a22ca1eacea314310e665348a9880d32b9c595828d15d201a4438839910ca06421cccb2900a60aac3c68ae709fe2c94595843f10922c7c595843f0c3228d21a9c6330aae165218cc6071b4d0c261cc862a85d70ffc1868ad2850f10440438126849f2b6c5c241ef9d960f9476641819cb20baa034cae900d105f66a8800b169e193c23f86a909de1acc4838b1f16be06045208b271e6a26dc2c4817c839b3b2c766868507ca0f7c0f740e394a22dfa034c06915ce2caa034cb29061e01a40cf802d1ca21e346a8800b06122be46ac8aeb169e193c6e4847f1a7a2adc18c81a7101222ac57380e313823b8421c844b164e162422440e395ce3dfc594830f11563c8c03481a7033e2024393802d039a3994728878d1aa2002c1848af91ab22bac5a7864f1b9211fc30586a91d4613bc33b8d3d156e21c418c8837034a2df47aa8eb700a62b8c14384450896115c25d8b270b12112477083ff137a2b4c44b8b1b11121abc35c84f5163e367c5af8213148226dc50c8ec30d7a038c2a3856512fa10f4584846b0faa0e0452886851b4e3b641eb824e850f2b9c5948069034e2ca44048b1f0a9214ca127c2ff0ffe093a071c715050e1c9424084290cba0b5c1a9881701c60f52224ceb7079f3cd47bf8f231cca182c3548ea309de3d547288b1f16be29044db8a191d861af44838a3d125a3b641e78eca88732ca40348ae7034e202458f85490a650fee5288a90879f149c7518f7f1eaa367c5af8a41110613bc4db8a191d86) (ReplayFast.packedGroup 6 0x14403d8a830e2a21bc3b3803f038e0b065738ae9165621241a485490a6502565958b29164e112c48e88490129063659484ff15ce2cac5748b1b163e094c14d831f0582063452142c180f621bc38a8b2915ce2cac58d8b1f0536094c18f805115061d9c01f81c715ce2cac5748849069215242994287890210b213bc311043909662ea8796838f115c2d18489069901ee03d8b28832b137c265407b832a01ec59381c7163e0b140d381a509122b9c1a488e90e61071e59388e903bd06565738b2a80f701ec58f8ae716560c3c0ca88e90a3506565738b2b058a069c0d28489069223a4398407b95ce2cac146807b032a071a0e5c3530c69071e5738b2b09fe2c7c0c6830f11d2142a0cac07b009600b45738b2b034a2c7c14d82d080f7071c03d830f09fe2c6c4498ae50e8e1a0c4f8871510de2b9c5958ae915c6045c16f89df12f621ac2cf844505821db40a78633043a1e043bb819480f734f46648d51156e00b4751860b1ca211d473286a909de34f4664810904e62d3442b81c708223cd41878ae71efe2cac2c48ee115d23d544bd8f231b9229044db8a1904ee072c3ff880901c600cc3e18f551cca3a8c79a860b061e3dfc72881cb151a3adc03d41c7805a394423a860b061e13fc0e341cb965622ac16d41c79d46372469e8cc9021209cc58d8e511cca069c5738b2b034a0d242de868313e221bc79a8f7f0b123b845728ae915c63d5414388ab1e460b6c55b8d510396174c20d8893038e027c31f820d10d609642b28eb700f63b2c766899d12e6202c57e894b05050b6e75b83ce85a310441a483388013157c004412d92ae1bbc09642cf85aa0c6a0c3c74d030d0a1e00081da84df12240ef424380f21452104c4e30485080e222870c822f01a40ed40a38d2e35640518605022e10f20ffc26f068505ce3fb87c302e5079e67086f719bd032e22888de8037008c01080ca8033006400d80ca83b722f402ccb1f04160162051c0a305f9067628589df0a1a1114586417392c212820a2c20f0692080a09fc28712b904462f48368820318ec30b860e812b07fc1094059929e0164594813f028a1b7c27f830f10de1c541a0884d0e4e277a02cc09515ce016436f8b2909fe0c3c2f78b1f123a3c8c7518b190e82399430586a909de22d465a8d3d05fa16242088e510d2e3adc0ce8727034e20246e48b5f148226dc50c8ec30d7a044422284570976168c14d8cc902020f3c770874f101a05cc3158685046a22ba0ceceb7012a2b9c02c86df10de1c5459484ff061e17bc58f891d1e6a3dfc791860b1cca3d5465a8d3d05fa162458c84111d46394434b8053111a117c6a885ff033a0e7c4048ee100663724546807a833b2ca427f830f123a17bc2c48b190e8232d434b819d165213fc0eb830f0992138426a82df08ae24742f78f231d462c643a08e650c161aa427788b5196a1a5c37f874f0a46168c406841d039a2d7c3598dc902e506767708dc9079d040665a8b19156e0404182411196520c3c27f871510de1844582882708be04420b9c60b1cca3d5459484111d46394452089b714323b0c76c82ff05b60c7476a8ebf1d561ffc07184a105a22102088c11102e60b3a080cd51125e2752059c03d08220b543758b9506a102565948b27163e2b9c48e4059965200b427f86df10de2a0c38a834108be1e6c58f8095061a2c9c58c805300b202541868b2715ce3dfc7328cb50dbe34f44378a830e2a0d043cd82fd163e3b847518697163202cc0d28727034e1d9c1a48dc91b3e2d7c5aa84c114822ccc277819d088a168c0808b0d1eaa088414d89ad0e12332438287a90632079a0cecae709821c54541873d121a10da059c09513e20c345938ae71efe13fc65a86df1a7a21bc541871508be35442ff83410f360bf458f8ee100a6075c0ce8445087e04045868f551b920c4410e863f03b61ea422c843f09fe39947518cb50d2e2c6428f85171b3e2d7c5aa8a41166613bc0f38da714a2045c3ea8cc9041202ca0edc495127e10b431b8ae315ca265c4cf8328833b13fc16f405996360a6c1518253063e076c222843f08ae168c0808b0d095a12244d686dd124e075c02c803f08462814188893d0d0e087431d819c83b7094c57384ff03b6069c4ac41db84a60a6c0ed43298e5a15ac141431190de1f9c3dd81c90e961d9447288a685b73dfc2388a3c833b185c30940959b3e2c7c58c839f0606332458d8e6508023a8c1868b27196a1a5c34189f115ce3dfc2388f231d6e270c4e08ae315ca3d543a480950e4e067c69e8dc910de2a0c38a82fd16aa0d043cd845f12ce2d7c4d68d51141e2904381830916661abc35c84ef19c210b435986071b4e2dec56d8b851d863b6417f8a3d063a3b5475f8eab105612a43fb8555062102565b98ae7073e0c0c58d832109fe014c264850b13be115c3a7881d0832107404a80e10bd22d6c0eb84e3008102565738471088a2c34200839f00a626b404a839f033a138c11080410432124c0eb409585b621bc38a85570682025410c872d01a60aac5a143118a92233a04ac637095e087404a859503910c365948ae7089621240ef81a512b10b6e2008a830e2a166c04882da86070c8431142f79252223a034cb1f00022b9c034820d123a2ca2034c677000201a438181de85b339b41cc419d8b460ca40ce42a595222dea14ec3e31d55))))) (q (q (q (ReplayFast.packedGroup 6 0x7c007808c852b103c14a871883d31a5c0f4830c83fb2d5c57c81fc81433d3c05042099e9a0822241cf4d014111be72d8b5284473d54111427795e209da235c6ab04ed119e277827688cb2bc435944638d561aca1f5c6ab0d69034e06983ea88b729441f543e387c63ab2152ca691d5907be22d82a4800f07bc003419983321bb2230c57712b50bee17d8b1e888f111c595408380f6020a22fc19911590d4633b8b20868313dc1a042f190e60d42074c2f1163d038607480e088b701ec34644538e8e276c4e68b37090e29ec141444996522c94498802b146910f63d3864687fb0ff458c44399632279421c443b96422b9c5954115963219d408a44179632220438a85ad130e1a14315838100aa28b426f80ca810324044cb808087fb172c3ae407b80f60c3216cce5905b10fe658c88810bae27641b943e9919a1fdc26243e599662c6458d8cc9108619ba1e7c6270c610f060698da686a721b437d8352827f04fc59443b58a72156c22e43a188ae14ca1b9cb190c3611ba1adc1231e450d4e34989aa857b2a7c15e423b94f208ea1a8c79d0e221d1c32840678f3a019a1a6cb1b13e21e421a0c50109fe2b1219cc4b30e22119a117c265045d0ca6594830f11550b4e2c18b28848f23a4123419989b60c3c169837b06b5065e0cc89bf032d0c9e31f849e848f2c7c1938b2b164a2ca445483a5087e154c187824702c2111c0158930864f2b9c590413f8e6604fa0bbc48702ee2cda0cbcb2711aa065c508432388762caa18dcd4f06362c7218fccb316c22c6218ecaf716c6269a18dcd3d0c2a2d7216dcf2b05b5011676583b5008904de09b81e70d0901163158685008a0152152cb1f0c2a0a9218cc2d10d9a162479b4123890a048a188c6f906290c3634b8b22823f00f408f4309969e215a183c38113cd0c0e59484d509e50b8e23282e283d307a417e42fb81c609a40b942f995fe201a178cd9f16be242c57d40db81b610641fe42e388c20bc2020cb29005a010215ac2e314fa0ad209fcae90f250106573813f16522cac1d283a309120104592843f10a104fe59484ff165601045928ae9116a04fa0f4c82915fd07360e6800303d10bce0ed82ee80f70424414807a85c7033c387837312cd0b0679482c083d33b2c766859107ca0f7c0f442df860e1b2a16dc3071e7d0b4646d86ca8583236c79f42bd9d8a3b6a13bcec30d6d09ae41c864e8017002c32742598d32193a111cf7f0c0108267bf848283b73dfc25b41d995ce2caa0e5ca0d16390236008808c835317740e5419d8cbe08620c9c86f0ee1018e1358b2a80c3262c4c7405b80b60184031419195ce2c82070c0e116b5054e597815281e3004c078418d92762c4a0c3c673030d05d62bc8208825f04bc595416f96862c820b5c0d30c1105563938a26824f083c32441178d121caa079c7270e7d034e17e8606810f05cc374404180822ca203dc2f314d901a627786b480b318ac3db8308808301ec2c2802d031a049c27f807b0642045c20080d3088a01a458d8b1f00b2115c22c839f0e9e27c41fc868315ce106420e8087033e0c8c10485a3042601044068263013e0be42e9860d055607640ba8251000a13345b389df032616e42b480f0810f01a458d807b0802049c190839f01a6115c22c874f13e2045c02c84ff088a2c7c437871501e62b8c5a58a83057a021c0d3804f0c8200fc408876512a2075c3dd893d0c6e05ba043cae50e2a21bc22b84451636168c1098221010e098c39681cb013e062452a8a5702a903ce0348cc915f22c6c069845700f611643a78401073e27c408b8059024e34f40848b5f0e2a21bc5738f7f1d6e1a0c2258ea3088a2c7c3a0860b0f82168c1098221010e2034131809f05f2174c3068d511132222455b8e650d5213bc0798e5106423c8c2738a7b1502225c7aa8a9d09423724359844901c606043ff8eab05f503ce0e58a5914b616e42b480f3007e1d944a88151127210a40b584f4831b2b9c595416f84b208720aac6e105f1049e03d8b1f15ce28c208bc0d3164e112c55640d3805a034c5738b2a81a701ec38a8b1f1066049c1cf8317022e1014069843705ae2102093c39f080a0244093411789ce1842069c07b163e0e7c21a8b2680d301ec0348ae7165501a61cf830280b301a402c4095914e243c319407b80f62b9c1468b2a80f701ec43787150f362f1c5738ae901a61d1c4b3877b012a2d2c50a4095812a2c7a069cae716562ba45e3807b031a27c458f80951696067406988650e5a045c43440d3833a01ec43787150f362b9c5748b29163e02545a589ad031a13fc5958bc71506053c0aa8445087e0af40b781a7009e075c17187e70556087406988e5118d05be5948ae7165610fc5418715088a0af422c8ae910de06440ed814f0ece1e6c5a589ad163e27c42d1834904421254384856502de18f410e863f02d625fc515890d0c650556574886f0322076c54187150ece259c5738b29012a2d2c4f88b2b15ca2f1c3cd8ae30582088c00b81a502f606bc0aa88e5043215cc1938461114e2d1c32284371396183455a82ab0351071e58d89f110d106a62b581d8833b01ec5738ae916522c7c04a8b4b031a27c427f8b2b10de1c543cd8a8300a2094c14d831f038e06a43a58a4309361cb40eb819d11ca111431b825904ed071e5948ae716562c7c14d8253063e) (q (ReplayFast.packedGroup 6 0x182c0748ea3073e10447708b45041a24745938f350b121ec402282f5120e1b24111817503b6120c4fe892d0fae286473289b681e320c47288b210e8237240208d4f1a7a09cc58e861515fe0c2452088831d6e182c665808d16a23c8c11e85c508ca03a458f819116520e7c7708907059616240788b2904162472078cf350d92088c0ba81db090627f449687d701e20e62165cb270416247211ecdc9164201046a78d3d04e62c7430a8aff061229047288ccb011a2d440c887411106182c0748ea3073e3b8411e858905962c7c0c88b2904162472165cf35029239943fe423d963e06445948b27041624720d8c86d0361080e364823d04050a4659484590b6103a60748b1e83630cc453f82df036109c6483892d04c71b24101c9fd0363088c0d841ff8ffa05220fdc33114fe1b34111850f02e900ae0158a3683f324b44fe81b18906076c0bac83105dd047e73286a881e3332c6e4808d1cca1ff205fc581017d03a659480e91642010418781b103f602cc3a182d7079203c458d811f02ea083422e8565125228cc5928abf1642153c101869e82eb03c45908041163a2c6c44986830e01047e5738b2081e30c3c0fd803d03ea0dfc1be80e90e860f2c1e183c9059610443ac81f916560a6c0ba8213126e0ed42bf811f112209c414f829101e107ee0d8830f01d22c840208b1d10de07e459581fb16362d14474820d115201964f8806483f707e44188b2b05360c3c20881fb08ae11642d184ad006628dc25d856706a907ee59081f91656152434f41f995ce2c820d8c1b1165610d459341b195ce2c82074c0e91651052650c8a4b081e0af416840e9906203a2078c4e50b3a07fc0fc40e99642010458e8411061e154c5738b2b0e7621bc3a3860b1d461d047288d4f1b9222a45928f230b12124c0d8803d0b6a1d0c0ba81f505ae0b2c0fd844508b2112c79a81e5163633244498b4515f20bcc3d8820d01d21a141da8a411cca220c4db8a1900d2098c5908041163a21bc58d8b450f9e1a0c1bf84111386148c0ce841d06ca162c5a088fd029203c2131cee1120e1b2411182ef03b6120c4fe892d1d6e1f5a0fdcb2100822c7459284930e8e2cac543873d086e25a456e875f04420a6c2158b1b11261a0c4f887b10ce217a44728717142a235c1c441b19642154c0208b1d08222b9c4548b2510de1d1c59587411ca2353c6e48d3d04e62c8c5a788571482220c2ab844503622c84208830f15ce2cac2ab845908ae0a6c25685a3006628dc25d856706a906c658d8cc911262d143d8856b1642010458e886f16362d143e7845908ae1114249830f0822270c4e0874f0a460d645908041163a21bc58d8b450f9e08343a38ae315ca27c434184930e76104413188ff0aca027c2a38525093e13d42ba819d036205c440582d703f61dbc39b88fa86b3168c10f8033033a0b5c26c835909760d9c320456b9dc23adc7518b210082372404681811a9e34f455b8f2316560cec48386a510821fbc49682d70fae1c34315456786fe2cac2088495051602442af855b16ca2244585455796422b9c59585490a65154e2a98b2b086a2c9a2a9cae71641107e275860b14950dae44987b1095e107a032cb1d0e8e224c3d88b250e2a21bc4948a3300ca1fc41b5821c80cb043c04b84af00ca1114468454f963a1d1c4498b768a9b202c4b343b5876a2caa274c4e91651152e305848a8a771c5444084b90b5a1212066c0cd16690b3653d87a30ed5098e1108263013e149447282cc8a6f1914283453195062c32297c0e10a19044669e8b6e80cb2c743a388930f62124c214880b00ca04441ce452d925228ca046cd9f163e02345bd4129825200e41c085f68a5317543d087c900ad0b7655b82dc8a2f0c346a78b1d0c0a145a0c9c5d50325145e30a8a448477295411d4511963627c4110826315b2141a19bc67b066d143e05081da847308e40af897e8a1b2394080850680af175402b4509939e187c4b644fb957e273c464853a89e70384283408d96ae353c58e8d3d0c2a2adc5224081811a020217ccd3d04e61f5c2458ecb1d9a0f9c3fe89a302e60be20f5c1eb043513be38e8a5b0f3a232a276c5d10f2d0dae1b5820089d310fc49843e9999635446598d3d0bfe0fa458e43fd9632274c1fe40a1890602841ad87e489c727f424142d1920e24b4168435b86b63c92005c4d30015137e159800a89a707a45a742f383fa2d3a168c9fd05a20bca16ec3fb16f62cb416e448b8fae0af42e2848a89a30a9415e8ebf0f690a1e31f8286895712ac41a44cb82061532260ccb30d2e0c345af8a4116aa220c3b08e508147367c0518b1e87fb19d41fe40d38d2e01ec5a6845b1052034a25ecb2508762c644e984250bb9065e50d819704390cee23382f503023b2c76683e70676038a25ccb1b0daa0c9a25bc98d05390fa66cf8b1f196607a458c80e307d2028a1a5cb190cd60d2a1f5c5c507d50d4658c89d306a21d8c3ae44b390aa299c32344af8bda2edc161443b91d22c9c21d8b29163e2c841058ae71239101e203838e85e7120c10482f2894f069c109449b875a1eb4030448d829613aa245cea314951216405867f043911ae3f280a0879f0f3c58c440f9d6e11aa18ec3fb0639021e34b807b169a09ac06986a11482220c17a84671d963b341f381811346021a0f7cd8903dd02364ca8900803f) (ReplayFast.packedGroup 6 0xe7c175423396523adc24481a7129e09e41d28ea31dc2060414441e3963218845908881168a1b5431f875b0fc6078c326899f08a5089e75b8e51131a0e6424581cf1d7e29cc152421396520c3c21d84cf04020d040bb4209825a2ca41878dc919661a5c69e82fd169a215c5208b5516322c7c0c989871ca2220c5908747082e11143088d4f0bfe2e04101ce5116a22ca41878445087604b458f81930fa63cd42c4860b041615243c2852b1d6e3b84232816f1d463994032416f960e05ba0cbcb1911022c843a385ad08760a0c41f8485142a23543b9865a83272ca4592843f09b613a416a854308d201b42244177910a10ea096c12d164105be58c88811652189c4c283cf077223ea0a1cb190216132a096cae7165503c63f184ee81c32c9479187f504c502560838a83032500ae0158b1e811b11bc50c898d096e011620782bd04e100ae5948095025a023459080450f9a00ac3e88b1b0d060cdc097408d812a10fc590812d0fa208340158b1b1d4620c40978b210d06010458e88931152130c48e8127127e15945938f3515c6023204ac83100562c6c4f88b21008a2c94571812d0f9a1f3c2b187d1041a1a0c0208b1d123a2c9c2798ae50a0e087c3a98b410a4a2b2c0af82bf012a0114590812d0f9a2c943e787d1041a24745938507043e00ac0208b1d01e2115c22c85a30e9e144204ac0e1088a25dc04a89c681c32c8409687d1041a0382096cb21008200ac58e8b1b11261a0c38041278f26068c0cb40f196420e7c2a4869e81c3130c14980910a92049a015cb21005620c457387590536168c070802b10621d6414d85a3034213942b940e18692152429940b38926141a015cb2100822c740228747016621bc0b7820d0fa21f343e780e10a8610fc10188310d3e13cc01580f0824713ac096408d964201140208b1d0e8e21bc0b787cd0f9e13cc792867915ca050c7708eb70ac637246a78d3d04e6185457f830914821f445ac808d15761a044f887b11cca2ccc65a8219085e17fc31f8b8111da05da046cb2100822c745728dc91a9e34f4139861515fe0c24520874716b2332c04686a3024505de56d824f02b9050e58e862b02ee11343d087dd073a050c33142039642010458e8747016621bc0b7820d0fa22c9c418891c81c32c8459280e10a0e2c9c418891c83f7399403241f99cca093a0e7c2ff040502ce59080b3164a150c21f88310d3e02cc01580f1964a10fc26d830f01e224c2096c60b0731048e59080411a9e21bc0228b1d1dc2048c4f089d91cca2b6c127815d1e8a3d1c0968a6b12361884400854c824711bc17a8e65024505de7658ecd0c5626644d085290baa2a240bb40b39d6e2c8442e8831008a02cc5738041163a124c14d8895110e2f640e78ea303f21d642d18197078907e655f88c912522b8c07082b50a12141a0e7cb2110ba20c40598041008a2b9c4b58ee10536073c3ac85a30526082c0488549024e222a0e7cb21163a124c5a588c315c62b9c6e48d4f1126332c5ab830914822be45aa888717b219e40468a4d107a14bc4f08a830d4617541fb846f050610a431588d50ef21dcc3d182f51cca048c79a838514a6073c48c817c8363182c232415d8fae24b44fe848303b605d410486c9120e182c13b412792b205741198126832f25e451a417d932a0ae2088c57f09fa089a074cd4f02222c72059c0b3164a2c9c2b08b2110622b9c28940b3964e02cc3ac8406816703a46e48b2100822c746a7889319962d5c1848a4115f22d545998e651d6e01140598ee1164e13dc2258f3717b219e4526883d011a27842ea8adb09d618ac23181231d4613ec305883b0732122c49683310d92088c0ba81db090627f479184db061e227a091c4eb170a107c2a58ebf125a21b40fd40e995ce2c82059c3210b022512022c04516422b9c5954045808a02cc4188dc9164201046a78123008a2ca4187829101d21d641a4412399922d5c1848a41163a1d043058045167a2c9408f8747164e048c44987b10b123c8c594830f01d22b9c0be819187761d0a0becb3d1e6a3adc01e8b29061e182c7288ea3073e10445468ee105ea399448389b70d92286411187d703f1048e4188b29008a2c6c3ac80e9061e0a441a4406583020192022c831008a2c94594830f01d213a4592843f09b60b3c078c2ad00da0d22022cb1f008a03c4594843f09b6064438a8b2110de010458e8747061e03a4208893f07462e6c16a82cf114623ec1098349167227c442682cd1502282c4188ae50f421e7c37284e909862344593806d0aca11cc143819681e320c45908ccb1652011458f8191061e1b9427485ef1e6a140457280f1157e2c840208b1d164e2b94074893f087e136c38a886f0e8e0c3c1dc83bb077a0e8c1678a35114623ec109806d167228b442682cd040211cc52e8a1714161e843cf81970c4a05f41d840f1964201046a78d3d156e37240468b29008a136c09181910e2a3adc728874104e62c7430a8aff06122904441886f0e8e0c3c30580e91d460e7c20882d51146060419d8ee111f62ce44268e6515021e8402c80658ffa1f5c525892d1d7e06c2022c831164201040788b1f03222ca41878045164221bc58e8b45041a019448e8b26808b2c840208b1d01e2224c7918b1f03223adc72887411b92353c69e82730c2a2bfc1848a41110621bc3a38b29061e))) (q (q (ReplayFast.packedGroup 6 0x3cd40008d9f0136028c21486a304163adc041886510ce1d2c3a6815508f61e5454784f304321cdc319809f0db6394455a87fb1176060419d88131202087425487b9131a12dc046864709163afc7708183039e123c34781bb0149020e5948b2115ce2c644408bc7025a1cec04084e700522c7441880870002026c75b820b196634f46a885ff1636210c66480d30d2e0bf45a6826b1b92290418080a30d4610ec1948b250852367c79a8589129e3a8c7918ae515c620f414180831ca20164254818106761f5c0b982ff011e1b24111817503b6120c4fe892d1dc21e141cf83ff088a06a204dcb19020a041c0a788650b75020e096883116422b9c0148b1d010e3cd4594808109ce0ca45928ae515c62c6441e82831ca2016404140879652077c16284a71239020e4188b21163a253c7518181131a0a7415e8069087604b41948b250b123c8c57381cf1d6e3afa040cb2100522c7458c8831025a2ca418787d300022b945718bc715ce37240418087163e2c740968b29061e13fc58c862106522c9443a883d11022ca41878b1d09fe13243088457091202741518225034e298472887d31e6a32cc34b8d3d05fa2d3458c8857086629041a1808111be1b5449a4081996634f46a885ff16522c740d38549129e0c3c0d78349091202241e88eb71d460bf434b8b4d04d611fc441833b1b3e149c11e8ee108760ca459285891e46182c58c8ccb07d208cc0468ecd026e27dc4d080810be5021e58d89f10285020e5908bc715c62b940968b290e7620c40148b1d06522c9427f830f10ea2b9c26481a7111615942a4894f035e0d243088457091202241e880cb1d6e088458c883d1ca211143e980011e6a10ec2c48ea31e4632cc69e8d510bfe3724305842901062c7c594830f163a13fc264812d0c22115c244809d054606bc11e8ee1034e2c844a783491d6e29841948b25163221d441e8ea31e4632cc69e8d510bfe1cec6e4869705fa2d3444088571482394465986971a7a0bf45a6826b08fe220c594830f09fe132419d8433120e1a94496809b0fae060407182fb1ac606fc13040839636332442189f10106028c3a88b1f1b3e021c77089b9138627041ff8187038606a416b8a7b0cba1b140ce87ef10062484382834a810f060465986971a7a0bf45a6826b08fe220c0438907011a1a94254892d1aca01643eb40cb9632220421d85d1029e213453d81510f7a1c941d585af10061fe44e68745047e15b204dcb29061e0f9c02c834301961dba014c12d16521cec5908bc715ce2c644408831061e10ec3a38b1f0326026c594830f106204b401484e91e46146c79a8dc919661a5c69e82fd169a215c5208b5516322c845738b1f0326261c72888830e8e105c21d84930b121cec4408d9f0c2a2b945718bc70c16149c75b8135021604340f181d119960f041eb8b5108ca04e4273883f11ca040438b84bd1d4606043eb81cf1d7e292c73287fc8273182c5948eb71ca2149c6598d3d07820f5c5a88465061e04b42748f230a363cd421d81930b12132427f8d4f0952089a09acb1f16522c84573812d04160c3c418802909d2146c21d819309261cec58c88810e8e16b45718bc7085204d42738283107e121447288d50272111457e87370c662b1c3f789630a42066c15587790bbd04e621d8b210e8e2c640968b290e7622042d6848511aa10a41058831061e113c2fe82010cb228040cb4135825a2ca439d8b1911022c843a385ad08760c3c58f81930852082c28d8987099208242638501068205dc22b845906ae08742b28183000a222c12f800d04ce09a42cb83430d9d026e58d89f1168a1f3c04d84e709b620fc29d87170fde1c6a04dcb29163e2c843a38b19025a2c6c187819313e212e44408cb31a7a0bf44e88b811b921a5c5a6885714822d544c38e511106105c39d85ad00bb2ca458f8b19025a082c48e8f351ca22d444408b4508760c3c0c985890c161fbc3f182031d6e13bc109817708ca087421f8ad7035a3b8475181fa80532ca401484db1e4604b439d8b1916421d1c273883f11020c3c4188ae7163e064c04b84bb09aa13846e48cb30d2e34f417e8b4d10ae29045aa89871ca2220c20b843b0b1216b46cf861515ca2f1c305820b0a92248c4d885fd040214ac79a8eb70abe0e941d181390f96353c2ff8b8116a2119411384a919962d140f187cf0e2e05da014c83116422b9c5e38209025a2ca418787d31e6a372465986971a7a0bf45a6885714822d5458c8b1f0326261c72888830e8e105c21d85891b3e1854572860b1d6e00a4085810d03a2017422b8459087e3c8c0f18ccb060a2e045a884650466353c254822680bb2c7c5948b2115ce3adc0968549041620c418787d31e6a372465986971a7a0bf45a6885714822d5458c8193130e39444418747082e10ec2c48bc70c1618443c2852b1a9e3b840b785ff1d462e0419d8e6500c900a658f8b291d6e04b4105830f0fa63cd46e48cb30d2e34f417e8b4d10ae29045aa8b190326261c728888316421d1c20b843b0b121cec44085ad0c16084c21f8f230052159456b888b1dc2069c6a785ff17022d4473282d902b900a659484bf1632220459087470b5a10ec2148b1f025a0c3c32b817705da235c11a871d0f3a13bc25985a106862c443f187f910a6114c04d81350fb2285454782210556168c014805c847b) (ReplayFast.packedGroup 6 0x27041f9817102be10b2005cb19163619a4553400996422c7c5e38035001600045738831025a2ca401480591b9232cc000812d051a0c3458e8035001610ec5e38b190c4e21c44e9814d031e2ca418781f5070619543d5803b1996353c1bd8009021e29bc30280e30e26134c42b8a41098220c45738029157e0f3c2e284e509de1d8c101818a80b32c64313887113a6053455f843b0872051c17b403b978e2c6401a800b0c4e21c44e9814d157e24a4000818f087604b41468b1d09262b9c004883116520c3c4f88b1f0cf600a402c805d03ea04541c183690e2e1954460870c806b2b9c096883116520c3c0c98b1e80173a8c0058001025a0a3458e8893006a1d1c3d8843a806b04b4000828d163a1d1c096883100022b9c1468b1d08762c7c58c858f0f9e00d41058b2908760c3c14884450e2e087c4ac403581e210ec10e8001025a0a3458e8b1f165210a44188ae700522cf40bb8565006a2ca445d89ad043e222a01ac7ef0fd21972005cccb006a32cc000812d051a353c2698b1d0f660c3458c81e70c0a116c0058dc914820c0421d858915ce00244188b3d1e6a182c594809517022c7c728805d0d4600a45a88ee11e46052473287fc806b10ec58c887100120004096828d163a20c459e8b2909ca0c3c21480350e4e1d4c37180f315da28741ab821d02ee060c00285650076276458680b3122a0dca01dc001025a2c7c59484e5061e00ec10585ea806b332c00480350e2610ec000812d051a2c7438e8235021e2ca44188ae716322c7c0148f231b9232cc6a784d3061a215c520869716aa16245728ae310e22cf479a830f05221394305879d09de019c259884f1ca2017408f8ee100e610ec6598b191516399456889b70c0a05245c087fc80e7287416184450556212c2638111034606e40d981b7069207d434f837d06ca0d841a185390a7e04c44f64035965204b44188001163e0c3c14884e5006a111426381a30692152434f403588760874096883100020a3458e84291996002459e81770aca2b1c594812d106200045738b1f005210ec298812d16521cec418800115ce2c7c0148f231b9232cc1468d4f09a60c3442b8a410d2e2d546cf843b0b122b945718b3d1e6a1394187860b1632394401d811f04ea017477080351cca26dc0a487fd07ae145c56887ef046d00d6000812d051a2c74659830d0d2e37245aa8831167a182c6a7811f165200145738b1f00523c8c2698857148210ec2c48bc716323cd429082ab006a2d440a48e650ff900d66cf8cb316520f5c581851719be01d444580ff01f200d202ecb29061e0a441cf83ff047a115c185884a80130024590405988762c6439a80b280132ca4096883100020a3458e843b16362c7c5738029061e064c249873b00123a8c1a883fd06260da2004c60b19660004096828d1a9e134c18f830d163a185422d800b16520c3c4188b1b163e2b9c0c980091506394435088931cca1aa458c866b10b6139401d86851b922e04520805c805310fc093400999660004096828d1a9e134c18f830d163a185422d8b290e762c6458d866b087627c45718ae5061e20c458f8ae70326224c2f2885b167a3cd43058f230e8e10ec249858915ce2c644188cb30d2e37242c78b8116aa29043e786a30052270c2b18ee11ca20022014c43b1632162c38b85750c6a08743f084ee801339945a881fe80032c7c5908009159a39441128029163a020c0288831129e3a8c59484ff15ca2b8c5e38ae71b9204b41878b190546021c00080810e4e21943a5874d00e623941a187df00b232cc34b8d3d05fa2d34135847f1aa217fc58e8b19021604340e88ccb01a62904441812d16520c3c0d788810a92023c77084ff00a210ec11282a30e4e01cc1a18b090fbe021c79a8329164a1624791860b1b3e0fa404687db09522b1c6b289010eae026a040cb21106204b40148b1d06522c940048b2916320204273828315ce021c79a8cb30d2e34f417e8b4d04d637245668e5108fe040c085862b0c420434041843b0b12253c7518f231aa217fc18781af15ca2b8c42b8a41110615240478eb71dc20bd448386c9044605d40ed848313fa24b43eb818107d2038c1a5863f1ac620b44d983b309e9026e4e6816c80b304340858b190b722a82004cb1f01062ca404084e700522c74096873b163222041518009029e13b43938a84801304b44188b2115ce00a458e80871e6a020c00480511652020426a84e1129e3a8c1948f23164a32cc69e8d510bfe13fc18781af15ca2b8c6e4860b0a92023c75b8ee100b21c9c3a581d70136073472880a280b310ec79a8b2909ce1624096873b1b922c8458c883d0506394402c809c814732cc34b8d3d05fa2d34135847f0876162442b8a4111060bd448386c9044605d40ed848313fa24b43eb8a191cca26da04eccb30d2e34f417e8b4d04d611fc5948eb7041613842738b1910ae290444182f5120e1b24111817503b6120c4fe892d0fae06040718d6302e6078412e80a516ca04ca04dc43b07f213ca047cb29073e0e8411e408380522c745908bc715ce20c40968b19163627c458f8087010600040a14083996634f40148d510bfe2c7458c8b1b10863324069869705fa2d341358dc914820c044f88b290102139c21d8831025a0ca459285891642253c7518f2309fe1cec5728ae3178e2b9c440860b010e)) (q (ReplayFast.packedGroup 6 0xebc03e821684a7171455442459d6e084a11fc39907d508f62a4806a82cb0d0c19a833d02c908de26d804b0886110443d4233963a353c4f04227925a0bfc06141358c2a367c6e48d8907ae081c0398109196a04d466540c39e6a2c9c5928f230b12030a032c7fd14963afc43685f914fe0194366835b08d605d2111cebf06a5087e1cc848a8427119413b85c507a908267518eb708cd081e58f8d9f170d058e3cc8162835b14144ee862c83370aa41a481ad042d05fe0488549073e1004052417999922adc0a541639b920f5a07bc52d02f102b6593819b164e15840bf80ac80b3165c02c853c807b10440488293007a0aa40b189fb01ed080e1378b2883ff0a6420d41fb8b4607e604d8adc835b084403f80bb011215240528036824f3a8c00440c38d92049a03ec029018601f2093c4e302e9037e009839f0a921604107814281b7120c0ba40d981be036406d40af887610941234017965210fc07981268023004400b80ae82eb06b40ba41f395ae0fd20f7c5db165107ae2578b1c803f008400f41e7928a00a20edc44503b503c6078802882230a9c08841e392d600a202ec05d005104d6169813483c3082c07989b0805300a459440799b1201e20dccb17166505d60dc817483b7140426741a9873e06a459041d1809e19f20e7cd51163a010423641cd9aa22c740208d89056500060008d8919661a5c08941c38876162412341b981e6076a042c0f30109038607980e0807703cc01d41b781e6073a0aec0f302b901960798064801303cc004408d81e602320d9c0f3076906b6079822283532b9c595419d81e60c8a0cdc0f3055d018e0798062825f03cc097419781e624720c9c0f31041063e07986a4831703cc22e418781e6248a0c1c0f312c905de079893282e303cc261416f81e60d1a0aac0f3160d054607983c6829f03cc3c2414d81e622a20a4c0f30a65051e0798958828703cc49b413d81e6222a09cc0f3092904de0798254826b11f4595413381e6199a098c0f30a5504b607983ec824328cc2a7411d949639943fe41158af61502080ceb70b8a291a07fc07715e503e603b83d881ef12b407b40a5814a0f4a079cae7164103c6061850281c72c74129804b16e1031620882930189035e2d5898281472c9c4a68656808f2c6c25680470b7e0d8c051402b80560002051c0a30239034e2068394819b2c6c4f88326819334f4139879900e62bfc65a8d510e8e034424240c790e610c2059c20706bd00c6590803115ce2caa018c0cd018e2c740648b1b0d0626f42cc80b300560c8458f80d30416116458d88930a3e00c2069c20b0b02123a066c5810b322c7c1058784819710fc04d813e819302cc1908ae71656160414885810eb20a02018c2931656160458d85490f0a00c4042845704f624dc399874f10310316412858c8063082c149858108021e142a48031010a168a018c0c500620a4c0488af50e51031e573828d1655021659580850752030c03e822d04821172059cb2112e200a62c0802881630c3c42240af86922cc2052c0b11081028e054836e813b082c58f409b80220054418809b1656168c58f8b2b002e0044105895881372b9c5904099869a206a04acb25027a0d0444640938a0223444258096811f10a4405821d0e3a2cfa03cc3fb00f101ee58f85271b3e362457c811313c601ea020c0410001021e728860b08ea1aa2041c36d070e0262040c109163a353c30a82dc80f70424158407995ee249203acd8915f2044c5ab88571a9e2c7469e8615156e0c72039c2fd0f3229146c485ff0082353a033c07901250176200884080b3024414b8551045901160f981ea80830104590403581aa035c066402996422b9c59480290896048458f402980522b9c5904029873e2ca418b802907fe152412280c9018e168c2998b1e80530e7c0148b21006a2c7458f800b087600041238b19163619a402c842913e215242018b29062e082c24a853315ae157c222845715fa05dc1768235068220bc47e837704920fc44ff847880530e7c6e48cb30d2e00046c48113006a215c5208e6516322c6c4218b1d1992353c18f81ef15b62c5c59986151a7a178c0148b2110e6224c3348747015e002c21d8b2915ae11c47918b1f1cca13ac09183eb0b8a182c21d824716323adc3eb82ff0d4a24a44f8872109a223ac1788a7280772ca421f893280532c6458d8035163a2c8443988930cd21d1c0578b2908e23c8c01440359642253c01a8ae7164100d6594831711563c8c2a4839f16522c7c299845708b208f41cf828d005332cc34b80011b12044c4f182591b9229041808b1f0a4e367c6648b191636210c03d879907ae1a8c75b8ea31e6a2c8421d82470b1234f443983e513ee07e42338e650c1613ac20f848b1d7e0bfc0e786a51d963b341f384d1134626740b98a73056e2a0c2eb89d906723542004ca1914960112000cb21001210ec000812d051a2c745e38b19005224a40808991006a124c17088c107fa0862014ccb3000204b4146830d1a9e0024081843b02162c741848b1f10622f1c6e48a410d2e2d545738b3d1e6a2ca458c88710c5618843058ea3005200d47918589092600ec770805d1ca2047c75b82f5120e1b24111817503b6120c4fe892d0fae286473289b680bb2c644388621087627642e6850c80b32c6458d8893069900ee21d89b9137a) (ReplayFast.packedGroup 6 0x2ca427b830f0b822c7a036c747046a28ec04b86f106de00fc075405795061d1c083805707ee01360b48228804b2c7c41882e500d627c458d85491652082c012829910e608a410a839b16320a6c2d1857300da051a012c01f000600ac1338269068639943058d8900d627c46658af9022609ac594802910ae02a4016807506021aa469e8d4f156e2e0456d82451d6e09b410589bb15c62f1c4188247164e162479a8a830e8e27bc18788c90b8a3b8402a80cf004a104402685d50bae00fc119812302ba023c791815509b60d72026c247150601544f780cf13d623244e789170ed206d43cf8963096a170c55240258e8e27bc4e78b1908aa02bc2eb895f0ed22a944b1401f906202a41728747165201ac4f88b1b08460c3c00f802b0a920c3c22582c50fa6146c19f8375009a29840668062803f02fc2748b1f05aa136c21f8247150600ac2a4830f041605344d48151045a08ac1d2829902d205840698431004a007c09d40d381e6111a05fcb27005602a4172824715061d1c035854911922c7c10580be819b01b411540bf845a08ac14c8169086e1db455c8ab312c502a658f80030056362403589f119962be40898b290052215c58d8dc9148206e424e8831002e3c8c75b80a91966082c2938247167a2c9c2c48f35051a152473285c51dc2367c1038adb02ba048c4fb8a0905ca0bc452f8267098901ae57180031252273c2c388f3120a034c0358861017d01ae00189cf1252161c21d85491652024406c80c100d6219c04d8b1f015228cc066406b81ae000c01580911252273c2c388f51206152412388c9071601ac0b48b1f01ca10dc054850712a624aa06cc9051206091c01589f90e8e2c7c0b481191099035e1058b1e81a7034c3ce80031252273c2c388f9048e2324572849b085a1e8c3d0879f0caa056c0af896d156615f2069cb27030e2c7a066c00312522ca44e788e90b0e23e4481828d09ca0c3c1238893073a179c32a84290e3a0b1c33088fd0bde076c11085dd0e0e236205fc24700062c6422a86770c3a21cc328870b11b102b60018ee11e46241c0618253125902ae187802b0516091c2a2843f084207bc1a180d305c627a2054cb2916360c3c3ac88310325029e66581091b92362410340a3805a0c32050c02b0552079204ac44b0185023e1238a8300062ca47708445087e0724791862b120e1f5c49680c2811b052c046408582162c9c0828047048d016679b82c10b120c6406d401b8c16122a00cc091071a0e4400d801900b1020675b80030056149c6c48ee1048a087c4968331031e01bc28f87cb01d227dc0d5807d87c6088a037ca7f0d9a02840ba405d96520c3c474896880a72ca404d813e809339441184041861e20c43ac81fa806337245204029805a2d5a013cd4f196a15bc0158dc91b12052a011c929163a1d1c1b5401d80063b843fe860b0011003e59484db087e15144188177026614b449f8565061e227c45586e70a02008a001cb2900062c9c58f85610896160409b81a880070c840078727163e00742c08b21005200c44e2802b041610041cf812f02721524048843503c6053c0f981b3164a157c222845908ae12ec25f874f0082207406c853d01ba000c02981a7091201f44068085013e092c1288045053201240b48b1b13e2009c2e9877f037901260e9804906ce090c10d4053800605a458f802b041600a4200800f0b02053c25d804101220e7c09c855f0a9206cc190845908ae1d3c06c853d01ba078c58d89f1088a04bc59281f3086a00c44e2872716422c7444987b1004e00fc012814300fa021404f82990ba606f44e084b10efa035c29a4027963603b43638a83018e259c564809701de202c2b480cc800700a4200802b001e160458f820b029e12ec02081e3163627c425f845708b211141cf81390abe04bc59281f3086a1524190801d13d2165c1208153000603c403e8489004e2c7458489c10145011e0878711011d008e0f5854e801f2c7c2c0839f001e159409c400f8b022c7c1cf800f08ae15240a4400f8046003c06f402383c633240118d4f05e62c6c5908b1d11260c8458f812f073e16046e480290e9e00c4015881d1a7a362403a841d08321d1c55b820b086a02040dc814f164e11143d88047125202540904047963e0e7c01584351e6a2c9c2c0820b029e06cc01480910a920c840978e6508023a8c02e824f05ae08240238b250b12111430a802b1b123c8c75b8dc909ce072431587d7036e3afc20f814a808f010429e84f10991010601482970229008e2c08029163e0e7c020820b03660c840a7845908ae1d3c06c81390abe02442a4828b060614f2010c7b115a90076590802902fe00b458f801d164e112c0f38581041602b4096832b07de142c01380a8803b2c7c05383ef074e0ea40118021005200ac1058b21163a00741a183170e8e079c0bf80050b02203c1b8837700a602ac05f8b1b008e044422c81e10a16133c248806d00de0a3c132812b053e27a407b82bb0a322f443d2887d0cd902fe58e8747112614b434d40a78042079c18b8b21163a00a40118343080a1d1c0bf8005017e2c6c449852d10160e740298249014e02ac0c241e78a0213dc07bc02902fe2c840168b1d01ee224c0f340f7805205fc590802d164e2c743a3800501ee079e19085811636079a059c199016509562a482e880fb)))) (q (q (ReplayFast.packedGroup 6 0x244252814680ab1a0c590403d807a08f2024c8e91679011e00380031dc239940248069120e1b240018ee102ea120c4fe892d1d6e1f5a021c091052628bc07f402f861a0a3457740279652001c187802b0a920312003c0071641007e0858046800f009c02a806b164e001c021802f13ae091c2a48a830e8e244c0268ae51396121c563801f0f3e1e8c51d805713e226cc03881570e16217c48840718a6e2b7c2164027963e001c123804315061d1c01789131476276458c8831004d015658f8247000e010c5418747005e244c51d89d916321a0441880268087082c58f402f848e001c541874700d62c9c0018549005e1c743918b1f1062007c02689050bae173c58c88e5168e009a00fc01f005601ac5938b1f1d6e149c6c480071a7a09cc08989e31b3e091c5a587231186152402b871d0c56399413582e515061d1c2c48f351d461ddc3d287750ee62c8c08b879904322bdc0e383011666010c074831b199632d465989f10a6e031c09486d30f120932021c2f5000600ac29385491dc22a8c56d824f02ba1f5c791892d066226a40378dc9159e06b2017c00700e232d457782470006152402b802f021a010c085862b00d62c9c02a8b1f165215940c68ac705ca2b944188ae3004e02245a38997090e0362038c24700061524003802f165201542b2818d00d62c9c5638a830e8e2b9433b85d7009a2b8c3cf87a3090e258c24086ef1676271a021c007048e2c6433b8074805f01ac5938055163e2ca40158565158e091c2a4800715061d1c5728077000a01cc0178055048e007c0158549000e015c087862b118a2ca42b28eb700d62c9c6c48d3d04e6044c4f1818d158e2f9c732826b1d463724520830116660bd40218003000e0b940358b2715ca15241238b4715c623e406c817d090d010e6658109040e093c04785fc805f2c6433b85d7018e238402681690f461e94230826704d2165c1a18043165200bc418813c808720c4571813d0ae2010c0384077848e00ac2a4800700ae0b943a3806b00f22c9a039c247003e00ac2a4800700ae043c31588c5000a159475b806b164e2c7c2938d891a7a09cc08989e31b3e399417286151d460a644398077163232d44a48141082201cc57788770fe62bdc07e8dc9060a2e040dc85fd049e0bd40474055848e00ac2a4800700ae0b943a3806b164e015446a8079048e001c001854900ae01ac593805511aa2f1c03a8ae310620bb41728ae5021618ac04b8225048e007c0158549000e0b945418747165221cc2eb80c70ed209343d28b1f04ce0d0c042841105160c3c2a48111025216842cb84f107b61bca04bccb515de2c7c0138089133e265c4b7848701b22d1a03cc21d07ee011c1cb4027800e32d457780030056362469e82730226215c30a898100f209ac1808b331636091c00f854900ae18ac73282e500d62c9c2c48f351d462ca4770829b1d6e0bd45c08adb049e05743eb8f23125a0cc411b89a9004e01bc27581ac8113000c0158d89000e34f4139811310ae3994123806b164e162479a801f1d463b844f8863f1d6e10b449f82051e4637240444085963627c425c407595061d1c58c88730bae05b42424055848e01ac24c8055048e001c54187470a92045c2e7877d00990156123806b093214040018b2716520c3c41885ef1e46007c0158549000e015c7328d891a7a09cc08982e515061d1c30a8b4b0b123cd47518ee11d6e0154571806b164e091c24c8a8b000e2a0c3a38b4b15ca03d450181570e16195c564885f14ae06244a8876d0a3a24244b189970471015610c81c51636332c084885700ea175c58c89810822029c01f80791b922b6c127839303720a640ae80550c5501d6001802b1b1234f413981130212215c2808b29061e20c42f78f231cca09ac3a382470b1215247708a3b009a18ac3c08d4f00ea2adc1808b3317020212044c1b9040e2904042cadb049e0572003c01f1652025c22c8007065a0cbc188400780d62c9c594809708ae02a421f8f2315c600ac00f8f350a923a8c00383a50112297c1e88eb71cca02845e88dc90182021405f40a1803e000c0158247012e11140358e651b120a346a782b309be182c2a480891d6e2ca422b80a914be10fc7918ea31dc2287458f89e304ce27746e48a4106021aa417a8907018624b43eb824f0142081a003c247003e01ac593800315ca2b8c0158831052a025c2228b2908ae23f42808a1d0e66135c27e800708b213fc0578eb71b12353c15989e309be10fc7918ea31dc237245208301040e1a8c17a8907018624b43eb8e65049d0306146860b0056152452f8ae51652000c0158d891a9e0acc26f82470b123b8458f89e304ce09b452083010d5202841038adb049e057476689dd1342266452d8707087902865ab830d1992028465940bf80563624123806b164e2d2c110828d1a9e0acc6cf87390182141c2b185c90c56249457d801f000600ac04b806b1cca36241468d4f09be182c75b8b29087e3c8c7518ee11b92290418086a905ea241c061892d0fae093c1038b570d02332a003c62b0476001a057cb57061a33240928cb28153082c58f409790622ca404b8211041e0c540fc40979652152409883a3074a0c3c56e406b80d6082c58f406b9652112c03585fc80af040c02b406b8ac22c7a026c9f9009a2132012c20b163d007e035801f004a) (q (ReplayFast.packedGroup 6 0x3b8400d892d0662030c1a4883116422ca401d82110195006e75b801a8063353c0038e51001a00ac6c482b310ae37245208b510c16137c350811f0062332c73287fd0732010401b88e9165210fc0038e51001a00ac6c48d4f0566215c6e48a4116a2182c3fe809d09be1a8408f8f35061e00ec0b883a3074a2c7c6cf80808063001458c843b000e182c594830f16423724001802b1b12353c15988571482137c72886a111062c7c4188017048e03440078f231dc200345a880251cca1ff411f8907073200f4129892d0186065a012cf23000e39440068b5100063b8475181870302047412282bd044d003e3a380071ca200345a88893007a000c770819d0bde003c75b82451e6a140475182c30302047431582bd1d7e24b4198886d00dd005e00b8007167a39440068003005636246a782b310ae29045a884df0d42220c3058ee11e46009473287fd073208fc48380c304a624b2012cf23000e2cf479a8e51001a000c0158d891a9e0acc42b8a4116a2137c35088830c16070c77081271cca1ff2010c4ab105d00165908003005636246a782b3000a008442b800700223adc73280870c1610442a48ea3001a2ca47288ee1004a2c7c6cf8527053600c46e4821716a2060417c80b3042624b419881870185009675b80071cca021c0068e510ffa2ca4187860b0822000c7708033113637247918a4116a2084c10f8907125a030c0c38b1e80432ca43ac802e802b001c7288475110600340c0846700063b843eb892d066200ac59480b3018500164188005004a011a002c007002a2c9c3058e51001a3724001802b1b12353c159885714822d4423a888311261d1c3d88f3512522ca47708831000a1aec73287fd073208fc58f811109ea094c4c983ad125a0cc404580ab01c1001600188311652001c00a8b27061e182c728800d1b9200ac6c48d4f0566215c5208b5108ea220c3a382470b123cd42e288931dc20e743d281291cca1ff41cc80050a0217bc7918eb702b900165938ae515c6224c3a3839d0f3e01843ce803d0f6224a44f88b1f0a5a008427a81cb000a027c12d403d84162c7a00acdc9000e353c00a8e51001a00ac6c482b310ae29045a8860b1cca1ff41cc84751106010424e800d000e394473287fd0c16332c001802b1dc234f430a842714e60a9415e892d066232d401e800d000e394473287fd0c160a940018ee10092001c20880030056152430a8b29061e182c732881f051639441238d891dc200940238eb7020215fc0378f370b120b7c0ba848305820b6c79184db1692229413e80830aee07540b0804280933cd4080806e807b00340038e511cca1ff430582a516520c3c12380031dc23a8c2a4841116d200f403783e71e6a3cdc225858905be05d424182c11e46228c452845f092e0592021c38f1b3900f600680071ca239943fe860b054a000c1238ee116d201bc79b858905be05d424182db0d2a3adc3484015805636246a782b310ae290400a809d009200f44188046807b001c59482e7089639440068b510c1639943fe839908ea220c02080031642027412380d11dc23a8c0488411007a292c75b8f23057a3afc483892d11d20b24036862b10da010a024c0071ca200340158d891a9e0acc42b8a4116a2182c73287fd073211d44418041005602740038e511b12353c1598857148211d444180370079011e00384110056152459484f708960c3c0b88183099e05bc0aa855d076e02c4248828f04aa156413f86ac80870164032404187d6082201ec0071652136c21f830f00560a2c20888a31692229407380b500ae15fc13e4037848e2c9c2c48f35000600ac0038e51001a36246a782b310ae29045a8860b1cca1ff41cc8ee11e4602b40934015800e00dc0208015042200ac01e404180822ca2017c02b002200ba01bc30f165100be208819a8027362458f8d9f0a4e058a006c00d199600ac6c48dc9002634f4084820680532ca422581df09f2069c0a34013851a00ac6c4800d199637245ab8206801b00ac6c4800d1b92081a006c029005e011c0038e51006e220c0068f351652112c0098b29061e139447487d2802734f4577827319662c8c04e8583164200b41508011028e004c1014037800e394423a40299d46010c5908049005615245948007061e028c0148cb31992024420881910eb2010405d809b099a298403f8036809300ac6c48dc9040d010e6e48d3d04e600ac6c4804316423a8c0168b2880872c8c103402f808632cc0158d891b9200bc10340438b8a00ac00883e71d9a3b2c1f084a11346267459482471b122c846e480431a7a09cc58f852707ae367c1038135019203ec59184e7054212242d1830f098d010e58f802b000e15247668ecb07c22ca41058042808f00ac6c48dc91482278c08982b304e6353c1468d3c801b014c0068f230092011a029cdc9005632cc6c4802f040d01261238589164e01540248cb500ba37240158d8915de081a024cb211126091c2c48b27165213dc187844b1e8a3d1c53a87f513e2026402480d10b061484411820d0702168423b8170801b23a459480070056136c21f854500d201ac594800d164210fc029406b80d634f41398dc916422ca40158d89005a2c8c103406b8022024420882d51692018c0128307079a05842bb80b708e501a61878b28801b2ca421f800d002608440a340578056) (ReplayFast.packedGroup 5 0x1c728800d000a11d401d8ea30302002c20880030022152475b8b291dc21f5c49683310186008400a84db1692018a00dc55904aa06644ee8f230fae241c49680c2802f061c58f400f963e2c9c0c38b2080170c3c594400596520c3c0028b1f1062002c59484ff0829002e6e48016800b2ca4002843f1e462c7c001802b0a4e36240008cc915f2044c13580071ca232cc58d8b191086215c3508ea3001a3b8469e816b15ee220c0c08209120e0084496801b1cca1ff2002c831163e001479a803d0a9204c41d183a515ba2c84003800100162c6c0158d8919922be4089826b1ca232cc58c884310ae1a842938d3d02d62bdc4418305087600f42a48131074a0e8c0e18b291b9200a4244860b001e0092014c615000600ac751800d000e39446c48ee109d23c8c305808c800b00f45948831032d00065948005164200b4594800500023724003804b1ca211d475b800d000600ac6c48ee11d4600440a2802f1a7a09cc089860b061e13fc02880311b3a00a41f3884715f629040c0803b0fae24b4198802100660e9447487ca80670004208802b01221524594800500960514008834f00b60f441998131034a0a3c1ee857f0b6500a6000800700560044594800500960514017830f09fe01440188d9d082202442a48ea316421d1c1458e5108ea00a45948005061e20c40d74029895a0d2410b8205108202940c583d10c8603e404f8299051e00a42b28b2909fe0c3c01585490516091c01f8039066a0d14426821b0f421e740f680670aaa14544bf803506f100a601483810252011401a88b88053000c06a8f231652001c187860b0056362469e8273022637240068e51048e3b84251828515f629044418b51030200ec483802907be1b1c2ae8f351cca0072014ceb700063b8476687d7125a030c47480288063104404885491652001459087470096091c151829b0b46122410b85b7032a05ec0b481dd0f4a01343b68257007e2c3a000c02b1b12000412c81c3000a003459480071ca22c846e4847f10ae0274520888316a200b475188e900520ca479a8f231cca0072010c43f0129001658f80071ca200343058003005636246a784df0566215c350804100763adc5a880371dc2010c0198b29000a0c3c274811116322c8433b803116522e9c2bc802b0a92082c003830f05aa1b44278816709ba08bc01081f5114a114420984090de61182021cf23120e030c496821f1cca1ff2020cdc9148100ee4418b51048900c6018803780662ca418788310a3500ce58f8b21030e00340038e511cca1ff43058003005636246a784df0566215c3508dc9023e29045a8839900822ca401881a10346))) (q (q (ReplayFast.packedGroup 4 0x32cc0f4860b0f322bdc1808b33051a34f42ff801315b6093c004815d09d63b2c76683e7134605cc6e4814a801b2c840c38b1e8017001c59480010022038a003cb2100022c740168b28800b000458e8831065100067328001000a2ca40168b208003000458d800711262c82003c003005636240008cc915f2044c13580071ca2215c350800d0ffa002c00289290b8a3adc58d89f11652091c770800f11062d440d885490c160c3c10f892d0662008400a80011992000c0158d891b3e003c58f820b004e03a429380050b8a3adc57c811304d6001c72888570d42220c0068b5103623b843fe860b043e24b41988b211b9227dc0d5807d00de061c79a4015963210ec042885b0b0600f40988201077e23ac00f822d05322c84002800116362ca412380930045003e000802b1b12332457c811310ae3724520400b80022c6c3418b20800b000458d80050d062c82002cb21002e001c3058001007a00142088e5108ea3a8c75b8cc9001a2ca4001802b1dc22c7c0138d3d00f6060401d8015000e39440068b5108ea220c3a380171e6a000458d8893001e091c2c4800b1d462ca43ce82c711d217bc7328f230039005600d8747001e2b940008b1b112627c4123829903fe23a457180151d963b3431589a30c5e171c2f2815912ea25cc38b8656802b) (ReplayFast.packedGroup 3 0x2c7c75b8001039a278c75180051e46073c6a88d891dc2372452083011666004c0dd8b1f165200ac008813d0abe156c0078091041615240008b1d061e0a2c181853c80270bd448380c3125a1f5c127820703fa002c66440118002073c001802b039a278c6e48a4106022ccc003800f048e003459385891e6a2c7459484ff1cca2c7c75b8ea3000a3c8c6a88d891dc2013c19281d7099202e400880bd199207f455b820715b6093c0ae8ecb1d9a0f9c30589a3001205cc24640119652000458e81d1001f091c0068b270b123cd40008b1d00063994003802b163e3adc29381cd13c6367c75180051e46073c6a88d891dc2)) (q (ReplayFast.packedGroup 2 0x102c05283d300261282001c0030056001c2a48b1f0416003c5948001163a00440d381a50692062c2af81b30032073c0e689e31b9229041808b33033e34f41398247001a2c9c2c48f351cca3a8c0028f231aa236247708aff040e2b6c00484eb001605e2009c05f02350046418800f001a399400380030056) (ReplayFast.packedGroup 1 0xb2103b2001c0078091163e082c2a48b2900022c7400881a7034a0d240c581b30abe000c6b18d6511e207dc0e081bf03e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000400088040000040200000000000000000000060a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000400088040000040200000000000000000000060a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000400088040000040200000000000000000000060a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 85, 86, 173, 182, 206, 215, 219, 234, 251] 0x8000400088040000040200000000000000000000060a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
