import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ae27c4b817) (leaf 0x128649276))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459833) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e638c59873)) (.fork (leaf 0x17e27c4781f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2844e88d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x112a23)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc8250)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc758723e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1171b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe2dbe24e)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be36c6589b)) (.fork (leaf 0x2022043c841) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4568a9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xd5da4346)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x1722c454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(bitC h 24 1 5 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x72064)) (.fork (leaf 0x1622b45288d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdfdb824c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1161ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd259d338)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a22c448889) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb2d5e2ba)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xcad8e240)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1722d452895) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x128820)) (leaf 0x1181cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xa213c2684b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd9dac248)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xbbd702de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023f4768dd)) (.fork (leaf 0x15e2b45582b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12c828)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 11 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5a034)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e80c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459833) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12681c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a839) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224446889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb0d5a2b2)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe95cb252)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45788f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x120810)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023846e8d9)) (.fork (leaf 0x10f18d) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe3dc024e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f636c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd7da8248)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148860))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf0dda256)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x13e2744d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec598a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe0dba24c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c457831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd45a1246)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d22a453889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10c15f) (leaf 0x121892)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe65c5388)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1101e9)) (.fork (leaf 0x16e27c4b893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbdd742e6)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1422644b889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746a89d)) (.fork (leaf 0x15623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdd5b324a)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x122814)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x129822)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf24e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141852))) (.fork (.fork (leaf 0xd219431845) (leaf 0x124818)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb7d68236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1161fb)) (.fork (leaf 0x1d22e454889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x12b8a6)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13a2344580d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc598a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f89d) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe05b924c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x123816)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11a804)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12a8a4)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10915f) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe16c2784b)) (.fork (leaf 0x10e1b1) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x12589a)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbcd722e2)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xf3de0258)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6704e)) (.fork (leaf 0x1622b4558a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b724c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646b859)) (.fork (leaf 0x102a03) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce38c63867)) (.fork (leaf 0x16228448889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xea5cd252)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11518d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe45c124e)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4d897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd8daa248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb9d6c236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x10a16f) (leaf 0xf1ddc256)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12781e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043e841) (leaf 0x132834))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc48831) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4b81f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xee5d5254)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b235c6a899)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcdd94242)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x10d18f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe75c7250)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x16e2d459893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11d88a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xf5de4258)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61d439833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x87)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225c4a889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc05792f0)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422744681d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c638a7)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac738e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc838e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12620c09803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1762744d893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758730c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d4598a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e891) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe2dbe37a)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0x20220430841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x114a27)) (.fork (leaf 0x14227c4781f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd65a5348)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11b806)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x1d22c454889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12b826)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x79072)) (.fork (leaf 0x1da2c45688d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b22844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc3d802fe)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdfdb836e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd2d9e33a)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15229c52889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12a824)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21dc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d639c71863)) (.fork (leaf 0x15e2444788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba16c2684b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12581a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12c8a8)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1422644a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xdedb624c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x131832))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd159b244)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe9dcc252)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d432855) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x120890)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11218d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c62cc51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe3dc037e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda19426845)) (.fork (leaf 0x1e22c456891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd85a9248)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb956b236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762bc568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf15db256)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c69897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f88e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec59893) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe0dba372)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd4da2246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d895) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1111a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc6250)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1111e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11d80a)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e478881)) (.fork (leaf 0x1d62b45588b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xf55e3258)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc39853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746689d)) (.fork (leaf 0x19623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xdd5b3364)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x122894)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14224446889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63cc758e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1298a2)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c63897)) (.fork (leaf 0x1ea1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x116a2b)) (.fork (leaf 0x10e18d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2cc52895) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf37c)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f81f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x124898)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1181fb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf05d9256)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b44682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1141dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc59893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe05b9370)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3785f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c457891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x123896)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x16625449883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb4561234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc758db)) (.fork (leaf 0x1722a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121812)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1121b1) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x142854))) (.fork (.fork (leaf 0xea19422825) (leaf 0xdb5af24a)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbd5732e4)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x149862))) (.fork (.fork (leaf 0x1021c428831) (leaf 0xf45e1258)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdf5b736c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a83d) (leaf 0x105603262))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd1d9c336)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a228448889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xeadce252)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xca58d240)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x11718d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe45c1380)) (leaf 0x10d1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xd95ab248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a815) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10c16f) (leaf 0xf25dd256)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1141b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe25bd24e)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x2022043c861) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c457831) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0x102159) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d22a452889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d53a8)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b235c6a859)) (.fork (leaf 0x101177) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d239c718c7)) (.fork (leaf 0x11018f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe75c738c)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e638c69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x85)) (.fork (leaf 0x1d62bc558a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12d82a)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a450344b38e461cac50f44af916a22dc19244a5886e103a21cc439137e282a241c8390905125618a82fb090f0ad415b831a890b11f44098483907a0cd2240c9a31332105a23fc7d90fba0c9223eca0f101e0b04409447b855a0aa418d447984b6101a159c2b305620c6a23bc29f054a0cca23aceab1d750fd61fa8cea88e70fd4674447187ea339a237c3f519c911b61fa8ce286d70dac5fe446b86d62fea234c36b17f1119e1b58bf688cb0dac5fa43ad875a2fba231c3ad17d911861d68bea88bf0eb45f4445d875a2f9a1d7c3af17a111661d78bce88af0ebc5e64455875e2f2a228c3af1791113e0058bc0889b0f045b7444b87822db2224c3c116d5111e1e08b68888b0eac5a643b187622cf2221c3b116750ede1db8b2e87ab0edc5964397963e0f541cb8b1088830f54586443f93fe1dca21ec9ff0ee110ee4ff85b8883f280c25d440d93fe1292037c9fd00dd00ee4fe803a847b08f45084409933213b43614407861a0bea201c53513b61c5a200c59b0b3a287a1fbccfd0f0a33fa1faccdf000233821f9cbd30b6e2f521f8c165140d03ce50080f101e50fb6503804b14190f9e45c88bb064904fe09f8622807f09dc01f827e87bf28143108a8b0c3d0f765a28b47077313bc50443af978a0cf45e343ad97c62f94078ca0701e21744505439997a629445ea438797fe30041bac125140d0dae5f8834117e5058e5d98bb114962e2205ec0bd1739002e0058bad173a0d7c00583bf07822eb40b18b5f16de2e0400583c107562eb40b18baf172a2e5c5c48b7d16da0f745ae435f96e629245ba4163973a2d5451e8b5680170f7c0b183c116e20efc5b183b916a60ec45a1837506d60e1c1cc83ad06be002c75c8eb715a5002e0058ae086bf0d7c57743ad875a2be21ccc399160d0e1e1c38b1686d70dac5934375875e2cd20b1c3c1077e0eac1d883b7170a2e1c5ba8b6f16be2d845ab8b4f167a2cbc1f3839706ea2c3c5888b0b15fe058c57e43e7963e15ac58d43df87820efc1d58b9917362e241ec8b8116de2d841eecb4d168a28ec5a343d997122dcc5218b7487ab0f5457d833915f90f561ba8afe87832d9419f8b66877f0eac1dc8b5087570efc1e083ab072e0dd45908b2316362c3c5888b0b15fe058457e43c1876e2cc21dfc3b1167d0ee61dc83b7075e2cca1dcc3b116810ede594800316550ec659b833b16710ebe1b583ab16490dae1c3836b16290e1e1cc838716090e661d6839915ed0eb61d683af1d6e3ad456843af80162b7a1d6c35f15d90eae1b5839716250dae1c3836b16050e1e1cc838715e90e661cc83ab1d6a3acc56743ab80162b721ccc35f15d50e5e1b5837516010dae1c3836b15e50e1e1c383971d663ac4566439780162b6a1c3c35f15d10dd61b58af106ea0e1c7578ead15910e1e0058ad686eb0d7c572436b86d60dd47588eaf15950dd60058ad886d72b9c1afca0115c5002e4fe8ad480130024544800a86b70024543800a86af0024542800a86ab0024541800a8687002453d800a800f0024533800a800b00145178006868300145168006867f00145158006800700145148006800300045138002867b00045128002867700045118002867300045108002866b280c4ff8a1a866728044fe8a18864b27fc5018a16863727f45008a14863327dc0054301938e002a179c9c500150bc64e1800a85df25a400542ed9152002a16fc799000d0b763c9800685831e4400342bf8f1a001a15ec78b000d0aee3c38006851f1d9400142718ec6000a137c7610005098e3af8002849f1d54005424d8bca001a125c5e3000d09262f08006848f177c00342278bba001a112c5db000d088e2ec80068443175c003421d8baa001a10dc5d3000d08662d58002842f169c00141fd8a26001a0f9c511000d07c6287800683a3143400341c58a12001a0dbc505000d06b626b80028353135400141a5899a001a0d1c4c9000d06862638006833f1314003418d8986001a0c5c4c1000d06262438002830f121400141858906000a0b8c4810005058e23f800282c311f4001415f800e11ec002415d800e11e4002415b800e11dc0024159800e11d40024155800e11cc0024151800e11c4002413d800611bc000413b800611b40004135800611ac0004133800611a4000412d8006119c000412b8006119400041298012117c005411b88b2002208cc4570011044e22a8008820b110c004410388820022080c3f5001103fe1f9800881fb0cfc00440fb867a002207cc24f000903de126800481cf092c00240e38492001206cc247000903461138000819f089400040cd84460002065c21d0011032610c8008818f085c00440c5820a0012061c103000902d60808004816303fc00240ab81f60012044c0f90009021e07b8004810b03440004083819e0002040c0cd000101fe065800080fb0324000407b818e000203cc0890009018e043800480c30214002405f8106001202ec0810009016e03f800480b301f4002405780c6000202ac0610001014e02e800080a3016c000404f80b20002024c057000900fe02a8004804b01440024023804a0002010c0230001007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd042f346978676019234ac339004d05ae0b58a068d1f0e0c508437986f228421bfc37f14210df61be8a1087f30d541fc416782ce281a0a7c14f140905260a48a04828b0514502414b829628120a6c14d140916b619e85ac835f06bc505421f800e087a0d8c1b11415187e30f8a048c33186450246218c42281230dc61b140919de1ad89f2853b0a745064295852a2832338c989142519be4c68a12801300244fc4653930a284a26ec6b91411116e4c78a1288af262c5094449930e284a208c411142510ee19d84dc876f002422d435f940a284406e821b042e10ea048c45701222eec5d88599176502463298449173a0d7c2248b9d0ca602441db8b8f16ee111c0b483dd08860f5431b8441161228cc585435f97122e341af83b681232dcc0488b748cd736842e78da2828f051c5024667848a12da04fc0a3013e0c6a330c71f09da153a32fc66d0905047e503811f01d20fc2288c49f0a21197650380e502e605ba32dc34f06351966004845a8caf24e455c89308c6f18dc58e444988922e92213c4271cfd19562138e7c8ca711245d343dd87ba2d220b4c16916b119464a989388c9f39644ae8e5a8c9b353c1538d508c9732243748c8a8c93368441f8da28c8f00141994645998a081c6614643992e32646448c8b18fa298c63a46418da6282a31fc2f914820c0a31ec27f146209ea31dc23b058918e611d8a0e8bf702940f1416d82da281a2fac9971326287a2abca1113322674507823b06f514ee17f8a7305f1133641d8837143d12962528a12894f284411d842506f50c1e18383270605122650584ff0999113e1ed810d0765112e2fa85fb064911164f084a6840f081c3a58a0a87b307a40ec43c183d207641dfc19d03360c6a197c32d065e0ebe27f8584875b0b5441f8a0e85330a6450643ab8c12182c1924399867212221c0ca11072a0e021b5ca0b0b8a1b8c36b40bd8fca1f84192400b873218e41b583ad07622f841d7844b088a002c1d583bf07822f045d88bc316e60f6405e8b75176614ec5a340bd969a2d8405e8b751766155c5ab40bd96de2d745b68b83172a02f45d44445888a2df422781631721112e227816308962e545d5800b178518e61c38c0a8733307c60e8639181a0e64607463987622f74231846b08b30e1c60443b188b218e42248bab0762112c5cb4639977e11245d28b9d177a2ecc5268bb088930ec45c98b9107b20ede1cb8b7887630e5c2228b7e872f112431c863b07620edc31b83968c770f745a5463982d22d6a31bca0d140e2c6c0268b188c6b33440038cd28c67342c0028d0c8c63283468c82691a3518be6ed88a51bb9141e5088e4f079a3942213ca110a0e39ec2138e788a0f141c509462d9d360d6c74e444d9d460024752444b888a2e0c2268169077e2d7a222c44b0c5a0f74222462d82d22d720d5c1ab141505a65aa850116ad0596248854a8113281c0b2808902d118ae19f83328c5322244418a1e8c3b000412c861c8c4f08cc162461d846208a230bc6bf1411170618b830d0b82153a1cfce2f073e38c230ac51b0922122228cc5190a360c92303ca0913321aea302ca090442086c35d4603901a283a300c6b7141106ce0d98a0a884f109c5084415882a284a2ffca13135e22b44c245fd940a045c1e181488be3187450245e58b1217942f7c593066917b6052832d05f903de13f803f14220e0c1bd80f701620cca2f5c0a505f917a650688a5053917962c481b70b09178e0ec81e314ca1c5a2f0c80f141d177e4a38949142208ec13b45dd90a6215c19a443f941e11f4407823d087d176e10485d98212076a0e0cc890382322a2ebc66b0cce287a2eac6690cde287a2e9c79d0649174628f88728a0f39e473d85071336283a2e7c84f10920cd22e6ca5302d5172647388ed143d171e27789848b8722c445783248b8313a45074297852e28322decc3b18a116e64d787f30b571e0c2d4c833153620b22d3c817141d144e1a285128b4b20cc54e88308b431e0c2d043a1874228722bbc7d30aed168e4238a1e8b4326bc25788dc8b3f398c1aa8e648b3b297c0ec44f1840213c22cdce2f1c6223cc47a83348aef165c4554573866a1dbc40b4571913e12e22b7c2fd14ee0be22b6cd731b1115ae6f483431bd514fe742853e8a8f29e420b45458dba282a2a0c34b082114162828e8e8a7f1414746453d9356269450f45158f021352289c42508311446390851d0a99142e50287210a15143e45689b10b8a2362286c6e30db9142e2fc8225940a1874112861a87d70fac502421d843a281226bc51909b90fae12582470c3103d61f580f483e307c426b4509926e2b1c49a439b9c5e0e6c71845079cf210b473d45059d120d5c745421d8436087430c45038d361a6419244ef8fea13ba278c19303ad136643f84d889df1fcc192416f82de281a26fc1f3044e0cd226dc54b153e15220fec1fd06690e061bf8a6d070113664458893141e0aac17d44d785820cd226ac831158220aa0dccc890372322a242c485141d0a6e14d8a0c89a7281439085f909a1104e2098a1289a3281424f89470c35133e12b825106350af641482bd105d133650589b30da5132e19e868b0b6616b2264ca130d16131e4cc8986898b282c07281b289871984333848289830cf42d985f50b5912ee3c18828897320c455b882e896f26bc3ed8828896b) (ReplayFast.packedGroup 6 0x88e12682230db115ce5078485090613ac2b948718936164c2a8485f89060cd43b786aa889f164427a858a877b0ef4227485789f610ea1e8c3d107652156445849f10a713b4394854a90a3079c0fc81dc885b268c2168a0e83a313740e886168b831644273854e8a8b15145054099862a16442e04095812a026418d483f8b8a1b62410c1931021203e212880e903f28140a48a4f029d207624983988bef17dc2f983249037125c1cc434986920d1c18d427984f229ac13e481789d216442a7450d9416171428648158e3a204e2fc87168a8b13cc3728545154e1b4a408c09b0f390ffe1ff880e8b9b281c2e684b4901f10b4224480d84b60264093465b869a196a106c9b1141507fe0ff820d1439202611786a0900f00a404c810b0d29144e2898a12900b036c0a648038e2e064c39e8a0a8ff706640cb831a8ff300b43de47e184661a823e5c2310636035c1a981970f8303a434e4145828a29540a347bf82e605dc19947bd84760f2c13b47b986a61ec6212841a8f3b08040f4810903c510b62168a108f37281401981770295049e01581270d291e66296843a84d709ac136831a8f2f19fc504428f90fa0c8c507426f84de0a3c46c47959c1638923c9ce0b1c3d11a66fe8dd108d11de66d38dba8eef11546cb474d9afa365a3a0cd7d1b211cfe6aa8d6a8e770fdc69f47399a5634fa31acd2b1a8918c631a86308e6b323c6514727991e32a2386c46518f11c2e6318c788df7318c63f445d88ba3142022c045185919166098c2c8c670114613446d9826309a22ac4550e8235fa22ac4410e7e35b2220c4410c8a355a220c3f70c6635021fbc3f7088211542368cf487ef0fdc69644418cea110439d8cba8ceb18b439c8ca48c5b15dc39a8c908aef11943938c7a88cb11943868c6488cb11743858c5288bb0e1c2328c3c870f011422e8c28808b11441c38c14804f003c0068339008a133c0134093910e0d0c2bb40658676024c035819100c9135e3fa84e106761a3427d84d686b71cac1ad8889129626844f944ad914e12b22ddc9630ef1167e4e087768a0f27042dd44bf93c61bea19bc9e3097d08564f0867484270854109403d866e00f21cbc3970e990f561cb8ba107aa18b45dc4451872e11442cf8ba2884f141c21346378c6e109a3a3c5070e8d1e4631b87468f1f38b471f478d9c5638fa3c5ce2d1c791e267158e3c8f0f381470c477d9c0a385a3bdcdc708e11dd66cf8db48ee736746da47719b3e36ca3b3cd9d1b651d966b98d8a8ec735d46c447619a9635823afcd4d1ac11d766a68d628eb7119c69b43f5995e0fd23acccb107e91d5e6438c9a8eab321464d4753990e32723a8cc5b18e1002e0058c488e9f002c623474d974211421cbc74d072e2dea3a6cb77171d1136749844c88d73a4422644639d263a5a22cce911d2d02460488c3087bb0244617400b8122002c61943b187ba305a048c74d08b211ac231809107622f7a3a6c3dd18351d2e1ee8c18889b3a5422645059d0e1412213ce77084d1d1e73a84268cab39cc32a47459ce21952283ce4d0a0d18de72585068c5f391c31b44739c8611ca238cdd908e111be6eb846e8ad737542b5862f1bc515ae2b58df08e8335a439fcd530c8b34f4319c3f71a51119e67d846688c333e4230445f99ee117a318ccf308a90fde23686310c6633c41fb8d008c6718cc68746318c6234721faccc107e9111e65f8446888732f4221463599721102236c73b08da18d465b8645198d18d631a8cd48e77328439ccc8d0e6b31dc393cc610e1b313c385cc3908cb309422ec387182111465db83d4870f18b41c3846508ba2f5c5da8450870f0e1c601462d973e167e5bb8b8a82d32c2c0b44475961205a2226c475089a18b4750444d889a3aa223ac4750b3e18b474f459f889a3a9a283c59f1cc2141c72b459f8b3e39aa31bc6371cbe141c72a46378b3e39a2239c4731cba141c72944738b3e399a238c4710c5e379a238c56b1be911be237862f1bc911be2b58df288d311a43178de088d315ac6f7446788ce11a41fb8d0888d318cc68b44678c623492230c46108ce0fdc68344678c663452230c6311a45117e22f846107ee3412230c6331a25117e3188d2088ab115422f83f71a05117e3198d1088ab18c468f43f587ea11543228cce88ab18d466e444788e6111c3228ccc888f18d466d444388e2110c3228cca888718d466c444188de11043228cc8888318d466b43dd87ba11a40488bdb08c10f761c38c0687ab0f54233845f08aa2f621eac387180905a6223816907ba110c1ea84410c6d18e61ad89cb13e50e0e508899d133218e41c140d3867a0d2406b80d28c2b0ce430a4229800208c41a382288dff0cf408e80eb01a51bce19d84d68ddb25044a989368423081c10846eb8a9a2a542a946c183b229640ee46bf94121b0454b86be882f105c50944198832284a36ec4171425103e2078a128db7106450946d98db6282a36bc6d714151af635e8a088d771aec50446d58d822822369c6d914151b4636a8a0a8d87001c3ae46238c462812162c2c5141d1ade000876686ab0d544b7435786ae2722358c0050f35114e1ad84528a2f0cfc28b46ab902a283a352c811141d1a8600082288d3f204c507437b86f6284234ec33d01a50b0e1618a0e858f0b1c50742c98592283a166c2cd141d0b2e1658a0e8bcf))) (q (ReplayFast.packedGroup 6 0x39e073833294d7282c639864b18fa324a4faca05093e27d245aca2f1169261e4cc898694d307040dc8a1c9237282c4ce891b03f9299e3f587ef064929963f784fd08751bd6158822f04a2223a321cc990c8631cc63e468183be28fc0eb43a189220e621cfce2f1c620e7c1d0463b99121bd464545b7895e1a02147c28f10f618ec50740dd81ba16dc5024a4387460ccc4798a42949b26645264a5d9b5e38e46e18e2708de295e5178e12859329a41644a539366264251cca0f059a28e41634a5181d206aa526ca0f149a08ec5084a4d941e0c8416646418e7a1902525c71f09da152a524c68713322642522c99909b9290e001833494831e0c35b47698ed20cd251ec7811059082e10583f08d0326bc4c840dd81ba2842297c311055e0bfa1e8c52f10ad0656340819514150ed61da83d08bdf16442f749e184760eec13b45898b122a642c64235846a09fa4b1c0f90665229e1dd8a108a83284c2128540809b0134506477b8a42153a352c47b118d193e50789991311169e50785a70d490fce508864f12c50ec61f98c23140e2814607894f076230ac61f474b8c9e229a31bc64f0c6d11d64f0877a88d311d44f0846888e7193c239456b93c215aa318c3f30e950fde44e863082d30fcc44e816907ee351222fc89d08bd18b61f981690c5a32a2230c89d08c11d6e44e875a87bb0fcc1ee4a3b87e60ec2022c16907e60112048c3f3012111560b4889d07e611546c8473b82d20fcc44e873a8e1b0fcc0b4870c8aef0fcc0b48576888305a41f9889d088235aa319c16907e618ca33ac3f302d219d2519c16907e618b4651445d87e605a422e438787e605a41c3445187e605a4228416387e605a40b1446587e605a42328c7e8ea3002c3a8477787e622740b487768f23193c3c844278c9e109a3a3c64f0e8d18be327862e8f0f11d43c3477d88ea1df2237c9e108dd11c64f08dc908e128c623a8e00945f11d47014a2d8a46149c1924a2b912219da514c11d02420c6a513ca0f064a28643b685e0944b1a1c33f8a0b0402077a511c6431443317463346f58dea1bc419a4a1b8d4a2ad434f4a198fce1fa4192498790f6261a50bc02b04f12856152803104f9280e4ec86c09403096412e831a93ff13dc41649fd976616645d849fb96e614845ba49f9824627de10081de836f20f40db882e93eb1ca430d49f382d20fcc22e8c2293e30a841518a1c93df11dc120829c93db12c4246839893d7281c10080ef02d9078633f86871416065410081e093d328343268d5c8cd330d44a786691409279e3268d5893bf14143a2853f13bd27963688aaf0c811a063408a0889e71b9427986d693930c0c17f826101291d3e38e8a0880170fcc3a789e51842278c4e4800a93cb0f7400549e3929e303223acdf7116637e21f9ca1117a62f5423a83f3141111d606e8a0482d3278c0b484a108e9278e5028475007205a24f0cdcd0646372a4efce99089927261d8809090bf217c50744f98a5e13e421d49c78136231a4e2c123024a24ca402c1731009176e04685da938726c445689908ed31da43bf86b6857f0afc47049c186220c12299c52f0a660c924dfc3250b86172c26048839106282a4d6c2c1057620ca4d2ca05064a112c2d981a28b0f00a434a41a5833e06942c349a38b66186a4cec58b031a16124cdca13136623f2165c3b909da0b2a4c7c593093621c44c6ca930a99262e2ca8597143d2626507823d130f13b42f045a7952a169a4c2c4f90de5260e394849f09b526061e68a1092fb1654392855292f3281424f8947089608924b9c233111d25c6251849f0d2a0454502496f940e011c50383e101de04841f8496d8e5e1ca40ed81091409089e26e82270d79223e12186a086470c8c4478a0e92d700b434a42bf857e23624b4c41d0835259e27f86de80ef10dc20d406580ee0192033c07300cd23b610088ec92cb13fc41449639c521e3c4538e391c760e6c70d8e2292c3097412c890692bf1dac35b4183986a060c61b495d984611b235dc157103d10ae1e383d58856114a1cbca090d762a8c35e4163872e058c1ea495b9ab2255e6978d4292ab30d43328c36881316d43948408929f30d40bd8c36805f281419987bf005e207a4a5c4830b5212e43c084f50669252650285b50cca1882497c83d09ea20ba493ce0f1c4524964b989711265248622c846a9223317c63348b9917224422eecda10bba368a48dc6d30442190248bc947126524463b686b6921f0914414490b84ce098418d4907831e064418d490583d204240ed489d99da08f46774395872a22720e2c833038a20a2481c1ed03ce28722d7c5af0b5923f622b8ac70ce123ee37088fa907f282c371883e91f71b9c50f48f99b0a23de6cc8dae80cf019c34b48f19b5e370a476c12303ad23ae0238806848b091435048e58342062c2c348b781360c5417d825d04b20efa0f7ca05116e07ba463c31105f5230e04d831505fe28320d1c61b0346188245ec941128a287a45bcaa30be122d670988ab9c4e38e2454c32d0c7d0eb61d68332914f1e4431785050e8a116429f846a913b0e4c50e45db83d2176a44cc6e50669224e1338261077d0bfe17f8a7505f5221e6338c7c8c3f19b430c41ef8c32187c0f7837503b507f627f882f057a07f42c548838dca13dc369487d89c210ea36cc1d714ae0772247c48f0731) (q (ReplayFast.packedGroup 6 0x43c50344df89ba137c35e4b8581ae1f025c1ca0f0fae21ec34f4b81989606546264a23941631d46408a2296ff284c21282ab08212df604d831505f52dee5098541855615025acca1316b2103a5bcc28b04fd2dde11d87b9004209da5baca571c4d2dce39a83f696df284411d8b6e96e3128401c8a0496df10943474b6d8072152a5b5c23b04fd2da664481bd19152d9e10180a50db12d9608e8121090d023e196808f05f92afe4168abf10551ade1928a670d6d2d8e15c82f8870f27ec5ce89fd070d11464fd8450924331a463e892096c328c46a34b5f884a0d2c2a08a610db52d763878c9e96b71e7c3d2832496b329fc20a4b578d061a14192445193fa11425aac8a509fe13525a9c939157624da3dac7b50f6e152a5a8c6090b592ade46f8ab711c12d3e193830b05f92d3611e823b130d2aa61848aa8903b14a440e46d581ba1b525a5c4431926329a05ac0b506652d0e5a18652930f261c5074b4981ae0dea030c2c500c20b325a2ca0f09da2d12076c0ed01a5110e58e844287ef2c741fb4447963a111a3accb1d0eb10fd658e83f48e772c7439d4441963a11025a3ca11084a0d143474b45941e26642f04b439562116a5a0c321141d2cfe32d83bb07652cf62b583f31c0e383a584ca0909da2c2259dc20103ad1a5605180430d29108e2118452872303bc1c84b39809a0fc24b8c04712e12cde24f8a04966b222c24f854a916b284c4cc87db0ce11d8e6978d4916661d746b887631b0a1d9c6cc8a951b5e1e2445d88b50e952cce6a489e8898f284c3f184c69663284c4ed87ed0ca528fe28e871f0e2d244664b86430c9624424fcc9f9147e23b2597cc350cda30da490cc9518ba1c2a3c7cb1d1c361bec6498ca7088634bc6a18d591ade36046ca8dab150e15ac713878f0e161cd41fb87390e7e1d042348e111c4638ec31784270a0a248429f865508e638dc7038792948738bc71888f514852a3e3118a8f0c412cb61bd80dd81ba2822595c15902ba217a594c005066913de2418af309ee12e2058c0b10d1d2c9e00b8011090d2c9609284f096471a2c3468324964311dc14c49c38cfe270a1d3c3e5074e24e258fca130fee194a545c42d084a19ba1e6c3cd1421298e5318a8b102d2c7665a872f196502460488c231855290e7178a431c610f961f28a0c9637149c40e4b1994121a1c4cc84ed01ba1c7c26e4b178556231a58ac23104ed2c4e2968531064905e6506804b065a0a520bac17902ea2872588c4e308752c3e50f86e7133e1af2586c829157a20aa585c93b155624c201fc30d047600fa584ca0913321ca43458ada960f0efc3dc869c960b36bc45d8a569607303c3228a05187e31044a78c2108d92c0604d81e90b3b16740ed4aa584a62a924dbc9b700112bfe10382010da5204e4ec873d0a3a204a57ec9d907561cf457dc51d0e2d2be63f984ba95ef0ee42a9439980720e6257ac3ed07e12bce24183350f0220ca30ac1330c292aa61898a1c954b0c341814a6389d216442a8461588961852517c4910aa51d5e6ac864d14191d4e3ab87531912322c6408c7514c631ca4d1c7a9126522765ce89fb02c5161e2c38a0506721a54192803713451eae5548a128f0f2a94508477d8f421eaa23ac4750f0d11c6238878688bf11c43be44438886117a1eec3dd188502460488c448f0f28bc3c3456b945e3852233c56b1b4e3702230c461113a119c69c4af188c234d2518c4611a6515ae2b58a3088df37142374acb814e2b2a09fc4a1027d0f961f28a068e5f1cbc50446898d1217e438e880292e709841548972954f2a9c5044a538fb6294a526c42d149920164028a0489e713cc5054aef868e25ca4b6c71f12d922e63cf88b884bf1a142728798824f097c09349bf827a26fa549c04315251bd61ac86f487a31fbc1e84a43874a290a50dca1b141d10ae18f842a8be71a0c2d985f30b5910f611e843c80df0ee403746698cd230da322c6310c892bb6103873d03b527964f28a0a95d71ea43d3832495d31f5c45987b91426275c4cc8ae7935e116a572c3c7078a2872571c0ff14392b86343844895bf068419a4add81520bea56dc5b309b922ee6e1846e8993284c45d84c8838f071c17d4ad9916622b42084ad78fba13ec25c4ad582422b4e023869495a30f3c2294acf94262aec3d483e70ca52b3650987db1332266e33f899a959702a418d4ac994260bfc20880a90f712b1e24f84a104ed2ae619583028177026c05d4ab59416080407481b2956727c413f46f389c61bca47ec8fd14252abe4d086769553104434b87b8954f16c437186d4954b0df434780dd079a186a03bc19300ed294e4cc867f14a52a8e4df83248f730d441a9831a8f631ec43dc8351063529b65048a6d09b9122e2458398953b0cb41824a99814e1a5a4dfc135025a19ec4df4a9588ea1df2549c08b0216161a548c38708ba16f44a78c2091e323c43248a0e809b01345034a899b562a1e5188dbf0ad5175661a85d5186d2a162a78a8b0aa12a0e39e87168f571eac13f89f11419197e61a8c3712aa197a478cda105b6368a3bcc8f108dd11a63bc846894fb28741e98179096929ee3d383aa8ba71e8c2e94a798c1222c44984a7790f621ca0a7ca05029e28d40a6442d885a2822539c67d09fa21f2532c52509c219f45324a6f8222045418d4a6d955e1802134c2691419) (ReplayFast.packedGroup 6 0x262c5464c658c9631d2627cc4f07ed18ae7178e310b360e941d1862a98c71ee46044c618c3a2b2a62dc0331729279e6448c8b037a279a4fdcb89181e28145ce89fd13f5307e1438a348383041c60441b984a606e40e08c57183d3166509819316b106fe6448c8b0c7606fc0de864698af322464581bf037a11da62acb710a95314e0f281e298a31ee45bf4c4f98361cd21bfc37f14fe0de2626c7b90c39312e6938a0d1a7619345fe4b1d879613b450980a701520bdc17587b904ee2dfc58e8b7108fa1a7c2a885ef0b8a23841798c4991d2262a5eecbdd0a95311e1298a0c8193055c0644adf8a962b7c2a7472589da16543928bca988b227422885db1711310e6078a050ec7281c611894f0ec530fe04d83d8987b350c6174b99940a00d45cc4c3b86820cca61cccab088d2fd601a8bf4809301240734c33987e2ee2616cc2d04ed08d614f82349863139427c4c2f9ab22ef2616c28304e930a66498c288ec711b42de467d88861d8a27cc67d09f130a66a18ca7088634ba49dc937155a24ea045c08b1c61307645d8dab1839179e37185e6984f36bc54a88bb181504066ae8767176e2a546c287891b320402612c5bd18d1307e5548a34983b2a1c5484c1b8b7a1c2a32ac4730a7f195429f4ba79a62350a52ec70b16e50fbe6ca83e99ab22ef46c040f581ea2ef208dc53d1321032608d83e50191084e6398a0b17122e7438689fd14661cd43258c5e842331a45d3410194ba1d2a064c10101920fa4108821307dd2e9e6398a6b18fa2e9a60ccca70885305e2de8c6918f9305601982a504f51c365c48b9d13fa1c323a3c8bb0f12295c7138e390c5e1d1a263ca131646131a559c2531565304e17582769823256c5de4a3584fe28d413e46758cea0fda605c78914ae22ae455874a824f0d4c3dc8a0111bd022e1d183a50665010e021808b024d16c62d885bf16a130260cb8b84980f16d438e82250c42125c1248b570d7d0cde19b84a8980b16d435f4c039332270a58ec42d163a104406b8486980321dc3d0887297ff26844cf8a1e8e7f0c9412fc4fb04bd1cee39d864d0e7d292645689d9135e29225fec7390e7d1db63b68a4097f719ec33e832497f3054424184f50ae12fde41e8a1a97eb0c5413b4bf393ae131a570ca1313322b825afca1305562d7a5f8cc890dd2322a063c1d7018e076246dc78111b52fbe50383db14192fb607881b292bf12642c986ea8eff1dfc4af48138d26204a056c0ad04ed2fae502849f128e08925d5c68f06fe10b45d548db91e6236a5f4c48309712c463c085a893ff20f44ff46918d222c425f3c9a9143d2f96103868097c71e045f0c8f30d612f7e01c8ae297bb06842a7432986520c2417e495b9a762834693864d12b52f6e191887b05f52f6643d854a962313f45884a9b835a0c923ccc32310f60bf2271c4e309f61e624f3c6e9066503d669d8a0d1a62350c4f3400991460022038c0f500e1163e54d858e97af2bac5eac89f10e5122e1d5848b06492f4e28081b297a30cfc19a4bcf890620625e6c2490c012f2e3758b71165b2a34596854e979319fc4d888fc96f32de41814a278d161a345134bc79646124c26d8a070e5e289245cc7db0f0622e24b4c43112d12f160f281f903bd2f0e39d873e97672ecc192414d81ba05325e0c5290926152a5dfc5cb17612e4e37286e310bd2e462928a7283f707940fd81de930b19f44c246db83ca10be0fd81da883b284c20e842f0db51b2e36586c911b12e0627f89bb16191d163a2853e81ff17242f740fb81fe03ea571c27704f603f457140fb9552287407d8302967b284c20e84310db92c76216837a8ec72e445c9876295232e4c59e478f97262e443c749fb970227ec54843f397260fca4f9cb8113f627ca3a5cb930e951cfe5c8873e82d32e044fd8b1d02d118b64fd8b810c591d965c887648adb2e442b6404593f6011222acb9113f62e0458e84548e7727ec5c0873a8e1b27ec5c0870c8aef27ec5c085768c6727ec319467593f62e0433a4a3393f62e04519445d93f62e0422e416393f6058a2decb810b7911965c089fb08c9002e5c0800b18b231c23bbcb91170227ec58e87768a0b2e4c282453f972614fa5decb911add2eee5c08c5697732e0462a4bb7972235c25b6cbb716da09fa5dbc88b0946152a5dac4ed0e3e2eb40d0854a975b1c7c3308bad0dd52ece2e185cb11b12ec624d8493066a170c15f4a6194261b6c5308410975f14742f78554844f089c24244df88fa137a523c2fb148e0c0a5b6c32316d90be619680a505f12ace5548ab291331b8c44c4027805a009a5d6cb71165b0c8c13b469d81ae1a72051c02d0146009a35ec6bd0d7e10b459648df805a1a5210dc8df0c02091c10d8ab69757037426e40e181c21a725d4c9dd0a561c5a46fc221049a237a4efca111426107436d81050d1d11065c08b9113f634ec220474797261d1c4ef4811920e20425d3cc9518be1c2a5d2cb8113f618cc2de89e308b9123e258848e97471c9c2214ba1940a00d45cd4b9f879a24ca5cdca0501ae2e661e58146818b03e40628332972f1cf433c8814972b0f2c13a4b939d0226f47414b919aca2e446b287df1acd2e4650782af1acd1d465c08c570ea12e3e6418642971b284c4ec88ad0cdd2e2e2128a13085a203c5628456951b153c54685528dd31ba40df8a0a970f)))) (q (q (ReplayFast.packedGroup 6 0x1e044138c8881f72814503810901f6044c0938b011415044e07d8a13115a26bc7368d27140a281c0848c9f1c3619246078a3b01222eec3a88e41171211445818bb918da1d4c1fa875b0226282462e88b5159a26640ca8a2518ea288c22d8b6703f607ac65589d713f6111c490870b1462329c2218d2f166635245db875d0eca28447038a0d079636dc69383e307a62acc0dc81290e6a0e7c1fb86350eae2ef46c38118824f2b3450441198ee22e44613411381f6282c5668a0881f72814503810901f607a404d8035187e076c0e18a1081f728145038109023222cc4568a1114120f2c27681270402064c2788c09167a07ec0ef80a701521484500872f03d6121c62c811315c62f7c5b684db10f603ea093cd27193e303c51d80910ea22eec5c4845116062ee4636875307ea1d6c502811918ba319c5c78cab088e28c45048a6b194e110c6978d490eba2ccc5db87651416192c6398a110c923904621870b0e6a0fdc31a8757177a361c3b88a0d0f1e281c45884ed141626142e18a0d07a60f8c4578519140a28441e588ad1166042443d889f17ae2bac1cc891f173a049c0528c2d0db60b944ef8aa8873319246938c9f181e28ec0488bbb171211445818bb918da319c5c78cab088e28c45358ca7088634bc5998bb71416192c6398c430e161cd41fb86350eae2ef46c389fd18462814503894f0882360c6cd8daf0ea21d4c1fa875b1a921d743b28771115a390422a8a0c84270bdc6094127941613fc4dd84ed16e20e642a884b10abe27944658cae82332814503810907ca049c100819309e2077c0fd80a701521484504872f03d613b41098a1107961ee46048acb1402121c30e8bcb12d21e142c98119062e0c3426d8bdf0226120410d8484823328d408c83028eef0f944988c8704d209da109c4ed10f60bdc17584db007209dc1e58a10824f282450589bb140a281c08483e509da084c0938a11079632cc6938c9f181e28ec048875117762e242288b03177231b43a983f50eb6282c6398c81122232ac2238a31140e049c5088c5d18ce29ac65384431a5e35243ae8b33176e1d943258a05129e19247208b9d13f627f461181690eae2ef46c387710f1e2832365cab711c617143c085ee824f084c52984ed141626ec5028a0702120f94654886514220f2c62e87770412075c4b68195033a2834093802715d21b2c35e47779a4e327c6078a3b01221d445dd8b8908a22c0c5dc8c6d0ea60fd43ad8a0b18e632044888cab088e28c46338a6b194e110c6978d490eba2ccc5db87650c962814503894f0c9239045ce89fd184611040b48757177a361c6c187711b3636bc50684559cde31cc693894f193e34ec32687771b5611bc2388a9108ce363422a42139a4e327c5c4845116062ee45058c0f147602445dd8c6d18e632044888cab088e28c43a8875307ea1d6c5028a07129e192472080a513f631a41088c23194e084c22183f71a5e18d43ab8b331a922ef45db875d1b0e1d943b88cb11416281429080a9014e294c4dd83e510f632a417b82f505d6274c4e68a3514221ee458e83bf0c3a0a1c5064cb1942228343c7cc5d079636dc505864b18e6349c64f864d04a62e446d788bb08e2363469d878f1aee3186155830d16f12e466c68d9894a713b450589bb140a281c08483e518c228441e58b9119662e445038a0b14a6349c64f8b8908a22c0c5dc8c0f147602445dd8c6d18e632044888cab088e28c43a8875307ea1d6c502894f0c9239044fd82111846329c109844307ee34bc31a8757166635245de8bb70eba361c3b28771196132ce10481d712da06540cd819d1402049c46f86bd090e0efc29d861d114a1e14365c6cb105132c66db8cb097230f945038c6114162e4443d84ed1376147c27f8bd70b9619ec4f282bf06d6081c2f7896d0a9d31865058a531a4e327c5c4845116062ee46078a3b01222eec6368c7319022444655844714621d443a983f50eb62814503894f0c92390405280a7015214844fd8a730422308c653821308860fdc69786350eae2ccc6a48bbd176e1d746c387650ee228443dc8c611b6e32c67378c4b1b06366c6d788bb08e22a445438dab1b1a3652630c2f705ea0bac5eb8a35141a0cf41438c608a4b14942948324995f20d42e2848298030c4423d82fe8bcb227c600451789ea145a2c7c5ef0b1e1792654c99913ae2644346868b17ad28f64dd8899090628f2652ca11084a0acc56c48ab8f1222aa651cb5b0eda0c92650c7b914c12ba6449819d0336121c1df8ae9048916f62de86fa993b36546d78c1c9937094c2f64bf982b62fe264ccc5d146532461558aa4932b272c4ca845a991f2c8c45a45d193ae1e8444f85d097af21ec28f8bd6991b11dc13e4c8991321b5a643c3cb142123e65db88f9117532161d88bb898ff356c5de4ba1940a07a40888ba098f731946494c79862a0a02515c9cb12861cb45154c77940225aa527c5ef0a321542347c96d09b5046608c80fa814328443478a4f06f9009e050802698e310b421285e098c708240f14b85820e2e12605c03507960c545008280961f099c631890a8d8f381c60540c9940a07a408a8029103e03240ed44df885a109426f46c591321b1c36282be8c0f284c4ec8ae08a8b151441f83348c0b28244cc860511c2091c12686068d772c3c50441c3940a04240e186ba98df) (q (ReplayFast.packedGroup 6 0x1af45d586e30916226446d86c9147906e65058c75037231f46498cad088e28c4255868516ba122c6538d8d0c5619f2255c8ad1426282450883cb17ea22bc4588a2d175a13b438f88b304be170c24583390bc20c0c530831709bd122e516818d091512a65068a0514220f2c2548035062a30b2254ca05019200e44568a111412283450383e307a612b445788b1145a12a450584bf1a7619346938c0f147602443a88bbb18ba31ac3a98b8908a22c0c5dc8c67171e1d643ad8761037231d463e8c93195a111c5188d471aba2edc3b283cb04a62eb472084aa897f21ec44f88728953282453983ab095112b65028a11079609a45fa8c0f147602445dd8a05007222b462e8c6b019228342568c751902284450582690c9a34ec3a8875314120f2c45788b11a4e39045c4871f145a13b42288bad0b162c0c62b8bb9192e319c3ac8c7d0eb6324c3b08cad088e28c46a38d5d176e1d942558a090f522bac5ab84e2895739bc5098649095512b649188af1162282451684a8807300e406486071411115612e84be8883110454343b19cde1152085c10b020e0c6a177ca3307ed00e65048a0d00720f940648a05006a0c5461683cd04a628d414582ef01360bf21afc253062a023a177c93b16a6097c53d403981920f9401c82ef0e2a1c4449842ef87ca032401c893b07622ee45c4845118860d7c4ec89dd139e27547378a091a7628343268d27181e28ec0488751177631b43a98c69171e1d643ad8761079a0b946bb856d04a619247208bad095a0f34506825305de2eb2256cc75124212aa1afca0901920f9401c8931140a29e47038a11141a094c49d83cd182a34ec3268d27181e28ec048875117760ec45dc8c6d0ea62e242288c4318d22e3c3ac875b0ec2281c1e983e31c3619247208a49175a39bc1af8253175a0f944dd8a7307561e0c3bf88d90b8a17ba1afca0b18ea06e42568921027632b42238a311a8e35745db876517ae3174385835f0b2618aa177c67913761c7c27683cd07ca1c942cb86bb05de1b2a25fc10b11bd12b6498825f075500e650480c90a3a283401c80c9149239bc1298d3b0c9a349c6078a3b01221d445dd83b1177231b43a98b8908a2310c6348b8f0eb21d6c3b08649140a390450883cb175a12b45028a0d14220f2c01c8d3b0c9a349c6078a3b01221d445dd83b1177231b43a98b8908a2310c6348b8f0eb21d6c3b082e51aee15b45068a0514220f2c1728d770c96094c60a80c9175a381c6db8a491cde193469d8d271c36192472085930c56317437d8c93195a111c5188d471aba2edc6c28771152a1e243a58e391c4e295c45d8daf1b1a3662256cc75124232b42238a311a8e35745db87650955022e0458e2e895728343268d3b1a4e32b42238a311a8e35745db8a0504a628441e58c151c0e36dc70d85930c560b946bb8d850ee22a543c4874b1c72389c5c88b0489531c7c33c873d0e2d110e2b287430ab610fe26684b886bf36dc393844312b62ef46c3877117222a546d7874683e72234557403981921c7c2768253140e28dc50283e513ba21bc42e87a70f52153c2a58b570072068420684a9095612b425f85070b3e25440f9825f075507ce5a98c8717521ddc13d8109040e093c186829f087e267c4d0894d05de2adc078835f02de1afc3df86c503e6088437486f88bc30adc2f0468f8cf21c5a316c1ab00b606c2302c02d0f71178624387b90381162e5b6827a8aeb324c5d1451b98f6248222acd9b1b5e22ec2388a91150e11066d583999b1a3652172c25318c1086e1558406822718b422140fb8326080c2fd40c9940a281c08480fb1602282c0648acd141103265088a0b140a03ec50385db09fe042461f89bb013606740cd80c90f720efc2438a0d04c2230c122889f161903ee07d8a05140e04241728a070226080450281090326086c29081d68437281c07d811307ca064c100888b140a04240ef84f114121cbc05380a909da263c2e084db151a28443dc8c091596121c1cc821b194a2b6421687c90bc1086e0008a0909da064c4458109043626bc5e386048437064c0848411085a086c5068b0f04890e66276888b090617bc42f876f16fe266440c42e5942626bc45688b91426222c50488b509da06545e34127884a0acc530411394160b9407d8a07024e044a172cacd141107ee50589bb0b8a2adc12686d6824f28144598a0909da22bc4588a0b1376222c08484ff0a3226144c785c30672124c50684db0e5e049c50584ff1376081c4f285c51196120c416412783be06540cd83bf11260dac2438483048a20b2089c0fb140a281c08483e51412044c10480a503ae25b40ca82e503f5044e2768a0b1376222c27f89850226148428d8ca30b9619ec27989e506d6081c5d8868e8227282c276898509fe26ec445898f024e081c3628399141613b44c2888b0aca15442498113027a328a1ccc1c31946124c26d872f03be06541b584f6824f222c4c78a0b09da261427f89bb13ca049c2e585c51146226c5ad8ca30eda124c26d897d149e1cb409442e589da282c4dd84ff130a15d428d89e50b96328a0fdca0909da282c4dd888b14e6152c24d8493194604f4553811309ed070e50585cb0cf61b5a094c7810b92238a093ca0b09fe26ec4f2858b0b8a17bc2418781106904663dc84108227282c4dd849b0926328c5d985cb0cf6) (ReplayFast.packedGroup 6 0x1c942c985970252151235ec03907ca282c503848b09c623ec1418a0d14121f5c3248a05129e303c5c484510c8a30cc6398a3b012231b4640891100161d4c62e8c6714d6111c23086790572094c28e864d07c2386c3f38e6f1c0e390435e86e50f6a349c3938b79146235dc69d83170ebe2ed42b6859b0e951ed637286e313761f7444587b514962efc23f495b8936164c2a647e98a4e1ed23f3c7e90fce0eac4bd428389c600e450282b90fae0a0c5064039940e00e41f08a0c91f7281c1ed8a0c8d7b1af4504475189361532271ca0b159a2822245ca0709160f84506448b942225cc01c89851c8226545068a05140e23ec5ce8db70572327c4a78c0f188a19146198a0b18e628ec0488c6d1902244461c8a0918ba319c5358c1915e2192c005875308c2042448e864d171227ec6c6875f13fa1d4432487db1a7634c4737895b18462ccc37c8d770e761b4c3658b9109161d9c271497b92fe25ec49849958fae00e24c2ca0707b628324b9ca130fb600e24b6cd5d0da523ee052820911f5256e1298c91061a109410d82910152029c3dc88df159125465b9864b141100e65f78038920b026c482494d8e5e07a42768bc0923b22dc61f48fb91f61b6204ec19d013a1b62141c253006a0a0c63c48fb865a02944498b6291f3094c5be48df833a066c1df8a010d41236e6338a6a8eb713fc41746f9941a34ec3268c3c857f11ec3ad426184c21be2111c8e1057e088c19a475198e61d44505446391162d12226c4630899230e38f8ba89183277429a85e491730efc3bf46bd89da1c7c35e488d885a2664530486f877e30fa432cba318ca044a416c44708c113ae2758bf6904f36ac237477f811a1dfa40ecacb09e11c6e38d854e9027045c580480395e2351a3f2cd5d11f11f4e6d6846e8e5b19e444c86be88d713b438f8a6c88b31bec28d40a388b211aa04fc09f01461cb23e3ca6b18311ed6445849314951eb654084108f4722cc5bf478f84a62a723c3c80709291dfe0f4810918c51de60b1846c8eef357436447659b1a1d023adc30d148d1d2e6db864d088e28c46a38d5d0d921dc454a87890e9638e47138a5711762e446d7472784a6324418687268eb304244fb47578cf228fa3a8ca0918ba192c52e47479b3636ba39aca970d551a4629186908e5b0cb4243853a8e4f0a2c51a46f9856a223a374c4cd0ae11b8600b8013160d1b6e39088128b6322c434185b088c31d6423043f587ea118236bc7590eb514161fa875a88c7141423144598a0a1162369cbb70ec91b2e5db8d868d932edc6c243dd87ba2eea048c0911775111e65684468d8b31045dc46ad81421e1a34dcc511425049e0938a128cfb323c50946419562289a314c195100518564ca8a128c0f2f24509459f82be2caa296c12b0c2914360ca8a2487ff22cc1ff450784d21eb20fac72f03e907ce39681f2883f1f9461841c186a607021fbc4e113090e9e3d1881c868f0f341d3413f81ba04fa0fdc34712e50326026841e818b01e40624027822a009a01cc1fb019214c401c424799320fda01cc0c903f61c541f280c90072091c064852d03f5138e3bc8474848f170c1238656897f170c651448b9b02366c6d7874d18390dfe3dc8126847f0dfc50841fb94122814064803903f622b4509823f091624744ea8aad139e281c12f85c31042282c33c89bb091e13fc39e84a90a1a1b4c2a288c11196120c3b786b10faa1f4c47d448b891607ec4568a051426281c410823e8917282450681fb019200e411f83e5141619e44dd88ad142622bc45885e504be13fc39e83ab0b862d6c369809b0e2e002449a848f0dc21b9c44c86ad0d5e12b449f862908f907ee1f280c9007207ec24544ab8b9612a2141c283051618fa245ca1313b222e424585fe83f70f940648039047e28340fd8a051042281a0fdca0b03f619e450441fb941626ec0fd85cb095107ee5058691048e195c4ec8a1313ba222c65184930956026c25681fb09da28220fdca0b097e13fc0fd44bf96562eba256c2ab06220bfa255c71f1411091e304860b194508fe01c80c907ca08fc29185270b86328c30487150cad08fe0648039047e22bc12382e51411091e11f88af1162032401c888b1412292c24984e3064908fe064823f0e1e091a172c88b1496124c5ab424780720f9406482e5127624fc11f89d5139e12b412384ab141112b601c80c905ca1db4504888b1496124c27183248957222c2768a4b0cc2126c3e384831032267c4c544a9941613fc32042e5819200e43cf87a505ca2d5c50442e5819200e411f84e305ca2822123c5bf156e091c5a842e58f4a1e7c19289d5139e222c38f84ed149619842d887b509361ecc24182e5133e262c2f7878111ce1ac2172c88b0a961ed424d8bce847f00e406483e505ca08fc50442e585ca2822245c69b0756195a172c88b1496124c172825f0b850b9653c825f194508fe3d2823f04be170a11fc79f0cae097c1d541b9847e1a8201ccc0f147602443a88bbb140a00e44568a1318ba31ac3a98a0914220f2c7378e07115e22c45038d270192386c3248e41141a0f8c1e984a913ba24746db82e504a635dc60a8bf517121c7c51684ed08a22eb42c58b0305162ee46338b8f0eb21d6c0dc8039019212a45068a0514220f2c1298bf5141222bc4588a2d175a13b438f891d11660f944dd867914e6))) (q (q (ReplayFast.packedGroup 6 0x284411087a9049a0f9c26b8a08849b219c43687a90f4e215c4d7899116462822110ca1314c210b42128c711412283c23e823d013631645428853087210dc39485ef158e16d41e683cb0c020934110824911c2248c1ef48579422282c433885d10da06a43d3821904961e8417a82eb04d2215c1dd8a09085a2d3444680f690af14e404d842d05ea0bac5048ab1169a22343948ae9079a24e442b844a8cef26b419a424b942221f447f8919043206a4436886305ea217443382eb04d214e412582190352218c17a886714a22b2c19e8a0909f22baa125ca0b14262984638823d084a283c504842d08fa026c62c8a8510a6298c21c86770e52165c2ca85ef158e16d41e589590495294630e878512cb26ec4b2487d8f4e1ea443e8b23141121f60d4809b10ba14e454285950b2e1ea4436886712b2254c42b85b70bea282210cc0a7015208644368867135e1e9c3d488b314221ee43298b2314110a6e1528278852b0d043354219942602a405387b9142106b614a83f1019e020456540b588ee0a6a012c16d004a02d20d4c21915960cf4433853915d606a40d6887d14110a76505820114a10a6e506829b146e0a7210cc0a701520bd4175821909da282210cc219141e00041dc886d10ce22cc06682c50f5228443dc880f1536284a10cca0f002e00041dc886d10ce1ea411782c5176608645c58a1097670ee41628a090f52283c436886709c22bac4df8a0b1422203c591812695372c8c5044731935e20ca33bc7310ced086610c8a9a904717bc41140939082226c0494bb18cb60ef24faca05128e127c2854825940a112c4a389f4875b368c47883ac9047208c412858c8e9f1a643a7897f158e12ac5a4855b0b2617bc2e78514975728143908ac70c352db611782c48083010425a49f58b6627d258dca0f062201ac1624adb8f4a0eac58d42038406241c0eb48c18fae2302523c5cd02da0104523402582da00941f8493595b624d252aca5502cd2dae030804905992d761dd8b6a8453090c11449178bf2245a5a9cd9b0eea2a543c48791089a1d143178e391c4e295c45d83991b6117a650688a50bd228dc14d4b498dd6154c2a683b906460b125a2c9d708212cc6422884d143d2cae1528c5a963b026c2564b1190fe263a587c6491af12c1e28d8c18960b0ee41624ab3913e12ea522ca451411162e31e858a80bf017c5594b0382e62c0a4c3ca0f0fc6261a581c0e502d92bee5a48a1095d30b1413b83b918a903de03080f695c7282c39e89e48827104c5094adb958624ca564c72f03d2152a2ecc1e90bb12b1618d84cf156f28a45694a33940e042451942c9941e0b241634ab3941e01e416488108fcb18c45038c2318561f92432cc671446320c488405980b20174163481b89da21ec2a7481180f2017c1634643864a14cc40d451b88a218c46158c3318d2119428d8a0884d71a1421d410d82b2126c5d74029940a281c0868c0f147602444a78c23185630cc6368a0918ba319c6418643088e11645358c431022058c006800f005209ac5ce475b8aee2192177cc7505dd09ae18d826b0d29060e44f875a82ff30d461b8a07030605fa4f0c30d13c12ab650989d70fda17fa2e8c87f0fda1742554ca13135e2cc23cbc19516761e5c5054aa782ee01042e64a9d9596241c59d43c987920f52540c2ab163d22a62fa88a8889f2294196844e88af099422b49a18a6a1a3a209c4370825115e5408a13141226843ed84568a93222c24f8548897f11fc25f4a978fae2f52548c2850c7902c6058837a9293252425a4a8194220d2c1ed812307760eca32cc32b086a1962244c0f1091129ee15e8898901b081c406468f8e7a1a3a539c535172d29762f78a8494a715b43b34a4f933a07f2523c0e5066528ce0ba816c944f025417d4a2592aa2cbc19a49a19342276450947af90761eba4ffc5b30e7d27ee6038a0893ef26ec4ff41798f0a05e225bc50107221e1425b49a193420d2c50849df89062c4419a49a184ca0f6c50883bb02460eca4cfc8a50605265648181e2930b28242da862104921afa396c5b50e591d7e0b18451173a1d7c5c4445794261a1c4cc8456843f087c50e497f8e422bea4bdc123076505fe0bf833292e725545978af292bb010414b47af906e120c24e87ae87df2a1c1f78daa91f72294196891a81bf035406f86e0836b06d44f8424b83461884579824b0492198c26688a986ae287a41ac68315b51cd62b984830e691cfe23f873e901b03c41f847e78cc613321cec39d07f11f9628387b593c630ca3d7c5d70be11d7e13288a88e9713fc2418781137620d2393c32b05f91c964f683248e2313ec4144585809a012c2c245bf8f0a0a622d7c4370721141e322895d0d890ebe39e83ae89c712bc52044ab8b7e16ba245c0471019116662e8c6708b2282222bc457158a1122235c46b14111116649844685070f2c5084271916624c20e1ca0b137612aa01cca0500720f2c50841299462295c6a387e4807300e4094886704e209a414184e305720f942458a07140a282438f84ed141a0f8428e8445141626ec3ee82710f4a1ed45ad8bb3104a070a222cb790b160c5c1398a4b176a05c4283840d088a1eba35ec7110e2a24c2094ca0d07ca122c01c828304a6147450383e111f6282c50486790e3e13b45e587d90fba26ec1d586bd116624c44ea89cf0e7a) (ReplayFast.packedGroup 6 0x35dc73786491c0e251c6938d2f16663524364875d1b321b4c6d787711176117c52b83f31c1e2a1c6d58d950df236021cbcb8908a2141c4fe89f308b228242768c5d128a2504390895f0eb6044c61b866918ea184c5cb86790dd627542cb86ba83fb02a40e481d303aa07342fd853703a6075404d8ac1140a1c845688b351a4e308c503895f173a07f469d853701362b04506864d171211443188091001630342838c6d0ea628143908ad1166a349c62e88650dae1d844fe89f308b2111c5188d471aba1b4c5048a0708ae39042fc8c2312be10b42128adb1aee1774364877109062e0c6db83971a76283432684510c6202440058c0d0a0e31b43a98c5d10ca1b5c3b089fd13e611642238a311a8e35743698d770d921dc450484571c821a1c33c8c75022634bc37c8d8107610e5e26e83971c0e2a5457186db172e1b9c4ea89cf08821be4697875b186e175430885970dd507f65738a09140a28342fc87210db61cf433c84110dba215c15c89bd090607f42d484870f0a037c2f48477067e277a573ca090a6e074c04d8a050e42257c60689fd0a7a36dc5738d770cde2dfa573ca0d0c92115c7208ae28a7b14dc4ee87d70a7911067378db71b022e446d788bb14ae0fcc2208e0e95c734ec506864d01362e2422886310122002c2838c6d0ea6317443286d70ec227cc22c84471462351c6ae86d30d921dc45048c75022634bc37c8d810cde0ec2089c9f318ba1c2c228850708b228245d1811317e218ec002817e906b20d45044ae18f82282a56dca09140a16d45e683de8fcf130c3f34ad189da2822567c4ed14112b06509866f14112ac62488b71028d0a6e50988ad053514f643d889f022221ca235c9530a79100e2d889de85cb1ccc20141038b8a293a07eca1107962812070ca1303a610442128a0f141213b438f83170a6e292c210842d16b2040c50281d503922dc45cd81470292037423584dd141610d4565800105ca2ac407e8175140d035606a80e0956f308c5038b8913fa2e92559c1ed03c519665f886588087058c2288b9d00862e22558c4ed0b152a7e4de89af16b106f60de86be8a93215439484ed153e152232cc64b0c76282c0018b6906650f5e10283d70cb12a9e3ed852f141d2a6e5718be513c9179e2da85e68dc322bc3704a938f42298a2f6c2690f4217b45064a83942626f44dd86dd0326282a436c09107ba28ec3188c21188a303204bc097005621b20b6ca0702da28dc0b74a638bf2277449a4a5b89fe26ec5594a51833a066c45b84870056026c15a8a0d158a281a524c95517a205fa523c693150528ae1df841a8e4f094c3934a198fda194a263c7a70f52131a4fdc5f906ea2cec50349ef85fa22945c049ad8326236e5048c5d11b5114e0f684529313065434384a48b5b19ac00183ac84db22e41368a928997096c4bd437994260efc1bc414d8b5a132c0a64413942610941a28412930b0aac507497793de0cca4baca2909e11eb61298a0c8ecb00dc13c4653935e0a6c55886528bef1cbc0f48224882b2a1c3b28dac86f3284c3d6841481f328142fb861a81c7038c07c8378929b1384546492396e2154a487ca1314322b8247fca1309de17fa475c51d09d2222c2c88895893e1c842aa47af86962842339c72f0e3e07621eec3dd186a024451d8c0f181a296c61b417b940e28140bd86728943283c186889480772814250803a881b2dc420644438f5e2812127c24f08850866128821891c3291c50346438ba6190a3adc75b141121f64fd8a048e6b1cd4507411388ba044a43bc7d717ad146e3498afc88bb117428d486d80222ada431c45d160d04360aa810c90af261450244e390ee253209dc13b09c517963eb85e4904b04f4412477d82562b6a3b6caa7140d1d5e5818a0681bf003c06f44eb89d6283a231c463141d1c6e39e87568dc31f643b6466f8fb629222a3c00f0dc1103e5098547081d1126509866f15821122114c25104511a4613388ea86b3265c515426186b209822e3c7dd0d21097e3ee825e875b0eb46d0447d861a1fe221cc19317890a6e5738a12850f04cc09e8a13135e171a00ec01d003205fa135c5950e3509361e68934823717d408d411182222822125c03305350446088824b0222284c43688670d1a17fa125ca1310ce1ea43d38b23135e2b3a10cc22f183e20220a2c1451409044643182f510ce2834088824d1416092c575833d15960864134822f048a259210cca0f09da2822088c86710c60444575833d1596283442e82f50f420864134824512ca282c0c981a9140a14e450883cb1412084c5038b71021208042a58ac90e3e077a126c26b049a0cf4565822f141e13b4504426b95d61384504424d941a1e840d48a0505ea0bac1348a350542092c575833d15961a841438289049a10d42188a07021217340ba81eb15a21084508424d85ea064c20d842d05ea103c45687a70f5221b443389af15362642125c4e1141108661188a10822313ec50681a9140a218c17a886705d609a429c843b0432284412683cb10ce10ec12581950f4e1ea442e811104d60fdc504426b941625a45048b2304d62d645bf8411178a10d44c484210ef909365658231121d092e0ca842d12ea1042110cb6d141d08660ca843912ee103a0d4c21910ce06a450484f9137e2baa10cc86710ba06a410c824b05ea0bac13485391416)) (q (ReplayFast.packedGroup 6 0x14506405980b2282426b83e680b310b4212844880430c8401a87bc800b282400289d901c2283c0ea81cd0a6e1a1c38f8a070042017411d805f01360c3403d85f90db6282c04380e1141e0c3404d81d5140e017c11d871f0d0e27640e981cd077201645c287c101ba186c5d58b71022209e2043c923041a044413c407b81c2283c186809b0476281c38f8687000a27640ea81d30a6e28141e5820d077201ec02c40799c0e295a02fc3bb07b60eca02ec021140e1c7c343800513b2038450781d50a6e0724054809b151a0ee427084e700f2281c0ea81d300be07f450381d303aa017402f407988f626bc56588ad00b2000411981b9048a2a2c19183ab058e2d24288895b0946124c502881f064a0ef43df85b112660b6c19a87b30f6e2f84050405f940a134c36d80dd15c1017602f869c8043281c38f8687000a276407081d503a614dc0108947140a026c54683b9010e1c7c0108537000a074c0708a0f01362a3427083b9015207540e483cd140e251c4028a050d0e27640e684a30926051c0a483e701ba035c0bb847b135e2b2c5458001046606e4163851b064a0ccc03c805d17da2d42043c54d0646016403dc69d03fa017e5c283d080b302a4507847b135e2b2c4568a8b0c4d00861e6871f0d0e00140708a0f03aa073429b823b015a08341dc80590432021c23b805f004210b421280d480430384507823b061a0f3450381d304ee0b0c010813100f2017450286db156a0a2202fc21903aa07340b6807b0a6e001438f83cd01c2283c11d8059010e02b410683b903921a1c0e982f108ee283c215823b079a1a1c4ec86db115a02ac1b8805f05ae0c34161405f941611dc15082a3141e26bc11182ab00be0b2420d8063086a087a178c81f004209cc144842d084a0352144ca0f08f60b1213eca0f08520b5c1614223941e2c7c18682c481570e0c5b78448810f02ac043816c8433038410c8a0f079a129a10cc3cd0aae1a1c06a405984fe0c8c02c420d92462cb206ac9af171902b619080ac80b309ec5b8863d0a9900164ec81d503a6164c2ca859700b2083450285f90db61c844a08945141608644bf87430ab615945038a1f141217d41118059041a28144a085950b2e17e44ec81d301c2283c1e68947043225fc3a18a090bea251450f8a070aca156c11d86db14161c842c981d501ba137430b82f10dee1bbc18085ef061a0ec401f800501aa2ad4199805d105e1fdc16542238f82276407082230b6a0ec2111c9d901c2185c37783b084331a1c504420d941222b44d78059079a16442c989d901c2283c0ea81d30a6e1a1c38f8a8b140e083410c893f1286088c565823306f6037438f86870b2e16544ec800104fa091426b83ab147e1d0c2ad85650bea287c26a83010c2d086650389af13b2038450788ad0d0e2a2c02c83cd03aa073411d8397061a09fc14f827d1012018410c828905e50e5e02c89af13b2038450788ad0d0e2a2c11d8acb079a2bea111c9d90d3a2e140788a0b0e7a291c480822285e71efc25a427d964e2c7a106ca07135e27640708a0f115a1a1c0e9820d1596035c37f420d95de1bd458f4041940e05dc02041fd970a083202cc397015209f42cb859513b2038450781d503a6073429b83f3159611ec11981fb0372091445689af140e0ef4328893907ca25640fe8a090d0e1c7c3478a3f0bea2a2c2ad856510220164030882b03660c8c078863911ba0bcc4c541fd940e1efc0fe88e107a303c41e843f38d3a26bc07883d1170a281a1e8ca0b0d2612a21cbc27d03aa074c381860b0e1218245038a0909ae0c940008acb170a122434e427d84fa1a1c504427d81c2283c1cb823b140a17e44ec81d5039a0f442a18b71061a2784563811104f90f464ec8a050e4214dc2fc87170db615942ad8a071416164c07081d503a6142c30d80dd0f820ec2088c2a5053e283c186823b115a24d41a38111135e2a2c5408061154a0ccc14680888763283c11d80a9061a2b2c23d8245135e135445685cf15160b321cbca050db6282c39085f913b2038450781d503a614dc26989f501ba17bc1cb868714110e5e38b8a070ab6157c2b287c11596000411982a903f609143be84d5115a26bc16f882911ba085c27743778fee0aac26b84af0ca508b627083d081c303843378a0883fb05b43df814f845a06e207ec591107a145a070ca09013607f41cb81d30a7a2cf45608acf015207540e4871f0762121c4468b59082210d421083f30d0620d426e814f142628440e98411084a283c18b8a0903aa14dc0e48a4b01fa03841bb8b71028d053e06e8303141a0c9c0a78175140d0fce1cb80a9158207f41d884871596000412f809b0e3e14f45678537064a1fa450683cb0c3a08c42c5828506060c5c070849109b50ec60e08a06872f282c4dd809b14121c7c2768ac103fa282c1cb842d14da037427f825f0a7a19e405481d503a614dc0e484a901e2085c34e8acb090e000419283cb0c3a2ac43c28a4b161a0c8c4cf43979416074c1cb8a0b0cf21c7c05481d503a6097c25480f10d3a2b2c24380010a3610421cbc9bd13661b720acc15d02b2057c4dd89de83fb14dc04d8a05181a074c0fe8a07184602945ce83970a7a36dc6c689471a4e2e2422885070c6202446368c5d10ca27f44f98459088e28c400587530dae282433783b11c82115c50643b196fe) (ReplayFast.packedGroup 6 0x24d450687bb062a026c2f587a504d213b45078377138d17ae44a859702361fdc17f45dd93b628622ddc50713b2194a283cc9f0c62024460685070a2e31b41fa8c3918ba21922d5cc3907e916366368a228b17096c2f54577981e28ec0488a05140e32143bf853d173a058c3b1402b8056048412e86948aab058c318453d98da31a45c740fb941a03ec29e8a3b01220d7c5ce81630a0e145c63686d718ba219229ec53d01f628ec048800b1412317463587530dae21942aa4565941631cc32582e08aab32142a18a0b18ea320464b80e1186630ac61140e197e2007459780e08a87277453940fd8dca03f229fc2370c7914f607d8a3b0122327c282853780161d4c62e8c6a8a2f002c636875281f703ec31880910016145c07d87e48a2f31b43a986d718ba219228acc6d1902244207dc53d02c614dc28b89dd181e17e428a8b9d181a07a4504871b01f6282a29ec86d193e144c28245379412284c28b851502c62e740468c0d03d2281c0f08aac8a2f28340b1808f1739144e00585130ea514566068109140d144e62e8c6a81d731cc505800b0eaa1d4c3258c5f18d5034e07580d28a17222c2498ac88a0713b452242ef8aee0bba11cca8f140902860508b370d59038e11c80e3058d0cc62dd8896841f2844507823b055603da0a6c20f06620532177c95105dd13a65048a050e3a16d435f82490c451396572863c895f16c4192419192821942039c7230d8501a60348073055a064454c413d8fb216aa09dc13d09de04ea01bc037006a186a254c4ff113e20a2253ca0914262c2448744a38a7214ac0eb44078026003423d840689371c7c2768bae891331fc69d8738859f0b3c19941ef893a07ba23ec861105108861dc84e516820882105ca0700960f841054473884e062c2c6406f80c201bc162446d941613fc47d4449863600b4562444193ae300a215c2550246017a214c52b149503b648380ed0635109e4c6855083bb1cbc38e81dc8847115c503441b94220f2c507823b15f60c3423e847b01ed103e227809905f90fce52a83f0871b0e340d543e39a7628343268760811f0c54129808e8543281c08482a087ab14ac5ec43d197e6284a1e7ca2916750ef619182fe876f1fec25243b38542281a1d8c7830d6d0a5614a83ac87530f2c2fc8a04872f07ac1e7842287070c44513437b8eba34ec6a3437188a211b210cc0ef04310da615585128417281c077820a820328c43b08d470ada04021b3cc9f135a30621b2c7d714ed0c066158c3285e726b422342f19c5e0d9450842e78f5214b2172c1930eb108164d787db132107e60fc820514390b866408c9685b72cbc52442d789da1552169c5ef01550b2638c82e4854303940b9816c841b0ee410642898ca6284a020cd3b15e2351c3ae89e90ada1b246cc8775152a1e246d788bb14ae389c71c862f084e028c29f84731c6a388c7078a871b5601046ca424d800a2842055c71f0155086610c8a068457227c4b2422394ca0eac461421987c20fc20feca05093e18620eac7ef0e21074e39e8966839b284c21b840e8393094c186847b045e20245528285146906e611581b8835b22cc1d48b9e82ef283423b83e112ba25da07ec4e901f905361f183b6826303c40b640cf86823232066c93107ca0fc2020cd2f0081024e3c08822810331743ad405b835606c402d87be801326d43a18959001101661f28af480831be46c04005800a0104509835106a62b2a02bca0f047629fc5bb805700a20b12020c0a7039214dc0e680050152026c052817703a6196c3f987f5075627643dc83491c3622cc0ea81fd0cae0f944ac895300820b9c19182e1035a01343be84ef0a06112450489d90e3e16c42e08a3f131e0cd439980930be9010604d80a5000a22cc054865b13b20d240e485370f72386c0bb81d303fa1fcc3fa83ab0cae254c4ac87db0fee01041b38369079a0b141668933077209a43d283030a0622941e58a0513ea1c84088849f151a136c399855b0bde2244598851480830014054865b13b222cc0e48537039a026c052817703a61fcc3fa83ab03aa1ee41a48e1b03fa195c1f28a0d0fb6283c3fb83d501020cf4565890b019a0c1c1818ab9114a281c50789d9116604b434c805900c20b343a78a050262010419982d302ea28cc078814d1411020600280a90cb6276445981c9039a026c052817703a61fcc3fa83ab03aa1ee41a48e1b03fa195c1f28a07141a1f6c50787f709de2d6c3be8917009a2ce45028131096a0204565890b019a033c1838ab9053208640ba421f9412248438d8c74843310a45b541fd9c8228343ed8a0f0fee094c1868ab9060e08ec215864d1a4e34ec6bc87f30fea0eac6db8b8908a218c4048800b173a1f946368753135e276473688b303fa1a1c50441fd95160184504871b156e282c63a8a231c0e248436b84470ec228c42b68d471aba1b2462e821906c20f147178a6903f9086601f827f0116315c0fecb9d16a6360437c8d2f17461c2c55b41d393b21ee44598653141105de00280a913b21ee44598a19141105262c9849b169102d65068253016904c650289d9116620141a3875714161c6c50441118bf225fa070cb690c8e18ea06ac993134e23f2056c3cb0aad00160028253141902ae2738a8c810f251c549407b847609fc5ae824c80bb0f341dd8938800b038450781d316fe))))) (q (q (q (ReplayFast.packedGroup 6 0x91a28bcd310c69075e103873d03ad14562128a2a887b202c3e2843c8a27274c4ac89b68a0f0ccc23b83ff862a0ffa1aec35d1a76350a281c0970635134622285750081132e14f853e898f27c413d4237853e08dc13d41d98e5e1c740ec43d1832a064c1e88a08894f08dc51a449b89b21d420eac1d50d8a308c1b8448b814a08240eb43f387e6281a12bcc5d04ae2822236cc230ef1095e5a582570c9631d460d445d84a6283222cc25314191146507823b084a2c6a223c9bd086e238a220c431086a27c21ffc03104f10fd64b7831a87cf2e744fe863287bb30cc4f1816287870c441918982876f306c4f1820282cb28b43908164872f227c2c2437b8122288a1abc3571096211c19a437796de02c44b1416382c61b14611877886eb087c0488753144616aa022c55500890d766af86c8863f357c36542f39abe1b4a170caf106f50b2e5788d48857f28c41bd426d9462352212dcc95088d095e64a8c1884470f74636400b87ba002a048c09118d9087e048800a842327cc37d420393e61c2a0f0c9f318d107562288644838f1144318416382c619120b9c6790445020622e808082af1b8c51e4147876e284a076ca6f01d9017e12a805e827711743ad411f8fc6110208bcabb098d04464d78a82820f1fb4553409784ae025a069c10701a503ee099813a81d72d0c50940df863e0e5a06cc89f03a900264ea8008817f1e7c37040bb82661df2046c1351049019608e80de8087284c2f083b6805f299c115402b849a00bc4ee802b005e1c3c37e87130e0e1c545038a0d140a03ec69380291426251c18a84ad04a60bfc50782fd05720ad415b8a29012e12541df806510ae010a032c61b142203743dc87c1141626ec236402b8056281a031c4d90b3d00ae0148a1300ca20840158b9d02c618c404880eb18ba31ac03187e480cb2774017406390ca319c230882d05e61e745354049913e299c4394043893a1f3c3e48734805f281c0248c0f147602440218a0503d200d42fe81170786026c0148a131042282c63980eb005e303c51d809102ae32140f189ad0a2a20b2017c4cb06ba09b46428b9d0a2a058c0174049808600a45088a130a3a1a245bd8a0f141a108a015c02b0efe22e415a88b6808703ec0148a070a3a349c02187a110fe284c38f889f0bca21cc50787eb0fde0eac38d8629141620845028049122d010e0148a1301f6281c28e8d2700c61c7c15c82b5056e0aac5148a0f142213b4445810d0b3e010c01a882103d20f2c5058679172e2e4c36a814680c7026c18a82ff141900be23082f3005d01263d18a108087222c50289f5093e126a017c63101221f9428b8a05188615dc4108211105900a6456802f1846281c07d8d27005201241ba85f900c60c54409809b0a0e17ac2ce879702c6010c2fd872f173a140c50785d1038d018e64f8c2307ba03ac1fa8c390aca3174635404998460f740248c9f00ca0124031406581d60fd461c856518ba31aa031c02f01f6349c18a88130a0e058c5ce85d119362832024c02f0136096c07d8d27005201244ec8947140e018c507806500c6283c04d825b140e0f9450883bb12f60d3c1a58a0d091617743524065927a1e845068a11080e2c5c297848b176216ea031ca0708ae2832024c9d90d0e251c503816300861c6c5ce8a0b040204442c088a7062a096c2f6893d0a5a0f944bd804904b617442c582bf017e047a024ca0f0f5e129a014cc2307ba321463685170092321446d802f06ee308c1ee8c8518da145c0318a050786283412a8a0707b63214502882112f6116401480d1188617743af406388c231744324049905a3174432402f98460f7450380fb1a4e00bc33f868718ea14dc64f83f51872163464287e50e52058c5ce808d024a042426886a318ba322c63582e0805f308c1ee8203190a145c017837713b207845038203140a115418a802f006a07a4084837713b21c7c06c8a111742207c5cc817301ba2c64507847b00ca08ec6058b6b085a13741dc82cb0176018c02441e1973a1c6c0b1858d1886118410f8446811b02341ee867f0b1a31d450581e118ba07a46358c0d190228ec64b8c2b01c230ca06cc71b141500be61183dd0406321463685170c1a080c5028a07021e0ddc28986090c16308c1ee8c8518da145c62e886518ce1184223802f140a07a450384550e3e27645088ba117322c64507847b047613bc1fb851b07ce0004407853c805f31d463e8c9316d22fc42778a0503d227645088b991632283c50281e908aa0c5401a8ba1103e00bc11d847b00ca302c18d8a0101b22dac1ff87e08c1b159423088db088d14f658d831a8a27080c61183dd190a145c5ce8163188614f42308459088d0dde61183dd190a31b428b8c9f07ea30e462e88648407308c1ee83770bf2327c10180fb1a4e0ddc2fc8c9f18460f7428983f5187218343948c2307ba317463588650bf6140c5078a070056023418a85d1038d18362b28c5d18d5080e5ce81630fca145c63683f51872317443241c78bf20dd44fd859d0406258415481c68bf7183c3068c0d186e28ec180437786ee03ec6938611062a17b42fd85ea8c230ddc30889d70bd61f940b18b9d011e2832308c0fb1a4e251c49a45fb913a1f922f5cc9f18460f7428b8c6d07ea30e462e886486ef03ec69389d912fe1d0c399851d128e0d6404388ad0ca2) (q (ReplayFast.packedGroup 6 0x99c50881c1084a316465287ab034e0332055c71f151a13b46bc8e1b015614fc5c48a1313fa39047378d3b141a308c26c849b0a2215342cd8c0f02c202042e188030b1a195c6cc83e50eea1db41d681bf1b5e19d407a8d811b2a36ac23784710d8d03265098a05093e0b5c50782ab04a6021c064417b8f0220aa064c3bd118e144201ec02306b22764506871f135e22b43378a0f0e861ccc550855f0afe15e426b85d115f22a0412682ff077a0c442fe85c10a22109c0b080c9064a12f42d88215066a05ec318878109aa21042d140238046284c174802300790ba63378a0e807b284c4ec830d141a17fc55687f7049a0bfa01dc03d0075039e186823b044e0b3401f80e714690b3e57b828e84b731d463e861104b5089e11d842500c1020e129841a80471cf40118a0f044e008c50782ab0105089e2f6824d0435020e103808314160134084865d1422008c50784250476064c12680df03c628340f282cf0796283c212823b0fda0ba42bc8571061a0b340308226859f2d64218843514fa0c741668b2b00c20b3a113c2d50665020e0118a0f0556284404188b3140a17e450689dd0e3e14ac0118a0f084a08ec103804d0abe0d1c38f8a110046020c29589dd140a17e42af8351141e109411d8a2900d60c342f68b49058a2b1c1dc822703590d1e171830d0bda2d240308b71158e09e41a3861685c70d4c1a8823780d6140a113c85d0a9d01ae507832100d60b12041ca110046283c21280830836094c50640838046283c1138023141e0aac04142278bda093410d40e190061632041ca110046283c2128a050ca2282c2fc89dd032604445308ad90fda06444c88997061a0b343a187330af22cc42b840419696038412b40238e7a010408480411422089c1a88023056e28a2011ca11044e0d143378e6f06a201040418c0d140a34ec506864d1846002c322855518560f7411187531a4e0dec36b876118ea282c32484ed1c0e19447208d8d0e3e008c29589dd0fae21ec0c9860d14522a7c19d857f0c1d008e6db870504a627f42af857f0af21a4c01185eb012a1fec61c8b8912be154c54f8b6103c20584586896d18fa1e0c3b3873f152a16c405785fb1295089e6118645181a1de45028d3b141a1934005855518560f7411187531a4e0dec36b876100821944720866f044e0adc15a8a28844f39bc322855506f631d45058a0d0c9a34ec32484ed1c0e28446938d8d111a29842128c5d1aee319c2b686130ece2d843bb8d991b5e117c1138db704a614742af86930bd610fa113c4ed0e3e14ac3eb887b0c1a089a0f9cd2f06b9010639e8707008102be70d8d771c0e28446c68b610eee36646d7859f117630bc52b8d43115634bc7178e3116960e8c47986588083308c00586450aaa30ac1ee82230ea6349c1bd86d718ea282c50881f30796253c32484ed1c0e19447208d8d040e1c7c02684c1181e1de46128c7d0cde283469d864d04321d8470d86531b6e1c1412980af141a094c02682071416086470d8c75129e1914611855518560f743bc8c2518fa002c11187531a4e0dec36b8e07142217841558455100e25ac6bb8b890e1a063417189fd0102096c125862b008102be26e85810abe18ec22c823705e20db411d879b015e35dc4f3870d09a1137673786491c0e28446938d8d111a29842128c5d09ba35dc60d80dd0ada096c3cd8767152a19ca329c52b0fae21ec3068579045a15c432988768d2b178417a896a8ce735dc70d8e07142236345b087771b3236bc2cf88bb185e295c6a188ab1a5e022c5f885748983282c0f98a11009a2834260870504a60934339896b0bc11a4e17d8bdb062a2a12307c8770b62252a0f9c70703e510fe506864d1b1a109462e8d7718ce1ddc63e8d990c1e30442cf41f3940a13042fc8651141a1c141268673057210fc0c487430e6615fc2bc825f0972170c41d8837032207cc50f443f8bf224d44a089450e861ccc2bf8579087d07ce45e81f28ce7094c1de8b7d0abe1982260c651009a27742608673116222bc34981890e7d1a4e295887b152d19ce3eb89dd0bf224e40c889450e861ccc2bc86e88cd30cf456244c187ca2b0c40684c1045a21da0cfc19f031617c2329c5b1090519460918a1100be28322c5cc250b15191e16a817e8bf71ffc330418d831a17ea322c581173918ee01a89228c73097c25f445997ea2eb21f9c5b10669051607783e107e502be50281c1079611643c380af028918d61328bb08c631f5449f895311ce0d52313c955048d0d76165835c85af222c16b407980f2389a30bc08908ed184e63a8c7d1416111412d80e10c23317460d460f84ae03845a5460d831a062c16b43d5806a2dc41ea45fd831a1d42206c35315f50cde0648337081917ee0c58552859b283c11d842505990b16507823b084a0b122f6c2531419038e0718a0e8bd7093464f42e9982a0ba459545dd877626041d4893282cb04b409981648b772e745c48a070b7627f44a783dd184a18cc61145bb971227f402245ab85560c343c7459f941e35dc3248d811939163632687768b1731f412b458584760a02163c2cd14720b1c1dc83230e3e152a2bbc609126514fe38f894c8a7b159462f886484db34bc13642d78e3e0b5a29bc42514c1017e1a5805e841f28445078425061a083a029c3b900a619cc26d4007800e17d228dcb7301c2) (ReplayFast.packedGroup 6 0xd660d89fd0c65008601a8321047600845388b94828b040463e412b830e061438b412993ba21da07fc6f101c716d43004077868a01da055ca13135e22d2017c51d005d01262f08b58805f283402484ed005e222c306800b0156282c33c8051090626ec44183350ede038c50985c7017e2844460812881c726643ed8818815728340558457009102ae0248a0d0cde284c05588210e3e01243378a13032600bc445860d0fd2198431c88170ac215642d88a11066a120c3c08831161a1f7c54f40ab809200bc445860d140a2154043802f140a27d4024866f1426222c2768b1d11d6217c3ef88f880a703742a34049941a0124342812b026a283c508817300a6282c532814480a704d4095868502e60aac38f824d09c20cec017822d09ae2c741de802309b6099c4b84051941626ec41f40498a3a014c508804901fe0654507868714260aac54f8b7f06a60d44017800b0e3e283405580e3141e06543438a1316fe28341a0805081ff014c341802f14220654507868716f62d6c50982ab153e2dfc1a983511166012438f8a0509a627d44a385f9122e1bb435486a30d4e067c4ea89cf141a05bc24f817b14ea0f0c4e48a8d12fa165c07f417b87062a342cb859501fd05be1ab8253070631ba0aec7d102dd04be0ae82d281c7283c1558c91061a0b3416288a5089e0ee40c68a8d0b9e0cd42ac817a80a3283c155823b07960c341298227058a086c23b80510c0a0a0202dce2f05e2022c1b1806080a70124507800b0e3e283428e805b14262764456828707561c5a024ca0f035a1a1c01786830ba619e4505819510fe14ac5088b5f16fe021c4598a05021201242958a13141e28444ee81090556109443f803d0672058401183cb00d209344108053019901264ee804d0b9a0f9449881870091014e3df8053025e038a0d6c02f10fe14ac00589dd05ae1e844618187009103360c98318805f0334507802f0cde284a017c02f019a097c507409f98ea162a017ca11005e033404f8a0d141e04a43c1851d141a094c276871f049a27bc5c08323062a15842a741898b8a1b7a094c51d075626ec33c800b0e3e09340c482b7056a0ae4094816116e219a4192412984b6056409482b9067212c424389df0a8a0704274412995460c94502820d0385027e28e809e820307844f18c24813f0334507866f1416064c5068d3b035a04a40d682b9056a0adc506802f06be2e240e3871f019a283c276818d065a363432682531a7619bc7378649141635dc6db8d271c362844703809f181a115c72081d50b0615ec2b184b90a9e20f43cc859b020104a66c682b5056e03345078d77005e002c7038a11173a155410f864d1cde19245058db71a4e386c38f824d1452017c720820d140a30340b1809106f61d4c36b87610ada1d9c54a825b05c6257c2cd8b8911560a3c094433784a60a941ff431d8d221782171c20103c6094c18a8ab3012e02dc0f387270f7209e459e89f0851f2e740b189fd070e042a12dc253081d08360e08448821715541bd825b129e281460681e10c2504062f58100813f0704085809e835b282c50680cd141e064c0178a11153e0622080c37b06ea30e4080418984a613b438f8b7d049a063417f853b17b60264452854f149615640b08b0d0f021e0c257833482e7284c4ec88fe828b016c50640cd8a3a002c38f80cd14261a1c4ec8717030e0512087c7090e1e24c2066c02f141a016e129824d043500be02d8a650016016c16b86791186061c1d58783005d016e0668a0b02e6284c0c4800b05ae03340b98a1300b61a14116405b830e28342fc8a05021e0c34129804d064a2bac2e18001076208f451a829f054a094c50582010326093406f82a1063225ac19981e500d2110402d4189941e13b40c3852b0e3e17e4502818910422f620c5c4ed07a906260c58336819b05cc0668a0b141a28440c4812b025a284c295871f13ba064c1068a0f16fe06b4509819304a605840c48339025604b4155830d16fe109411d802300f601a423b84b110ee0d0417182cd15d22d242e7885b0ab215c2106c9dd10ed0336505817314222834509852b00161c7c02689dd05ae230c3428b5704022bac2e183b1047a03345098aeb0b860ec411e8a670002064c1298121023a28a44e28487079a2d6454f889f009221dc10783fb0976114414785590419033602f8931019a03941f28aeb141a094c2e68877141e0aac186842516d601ea0b9c687155a002c02686870e3e14ac4ed871702e628340928a0b04020c720b9c7ed14b605ca18ec253142217e41d48a050cde197434a80e781ce283a18cc201049a078a174c8af16ad096e612825a85af1a0c30488c284470c645f3421598fa0102005c701001505be50787cd061a08ec582854a80b7282c18d810b01d2016c0b741a79422283c21283cb04760c34166822704a602c423b837700660a020a2c60911fd03d63e88a4a80ef0aac2128076819330bc18f400b8e0e002a055c0950959002e381800a807b21fc3d080488047284c2128ca080171474005803d1426283438f8423142218a42a08a0e80171c7c1268023007a284c5068d8d1846002c322855518560f741118753040e01342c08aa113fa157c39e8629141631d41bd80c9129e04243ce81450cba31745c485bb151a18cc12d83b909da11841f18a0f1af215b415580ab04d2))) (q (q (ReplayFast.packedGroup 6 0x17cc0c8848701e22a7c4ef89a51302251426584cd066615c40de8bd28177001401587d717f2277429a88150e6617e410080af0d1200242a1871d1182284454b815514c621d44c08941099613341118333027a15c41a080e50a02277c0d989ed13fe06f2010c0050056282c39e812a800b0014502802b015e208401040af94261a1c55640218056282c5068679038600145028a0f142200844ee80bb007900160158a1104c21a1c00288b315520d441a98237141900160578a0d04c200ac0918a0f1422094c4d785350d0e276c38e85f9115a2ab42a1800515021a2450589c10bc60ed44b483d7064e240a057c261135e1a1c01589db0fda22b44c880090bf205ec0c885f50686265c5088a0f010e08ec2a18a0b0a6a2ab43448a0d000a227c1298a81015e083c4b489c1149a0f141958b3102260914398423780e6283c159823684fb278c1804275941e0c84162403180620a9413a426782c6278c022415b909e056a130c02b0a6a283c50982ab14222774344806b141a01cc34d424382e638e412180a284331e3410c4239940a110c2da87e70471096e26688a8848718bc0b54241830a028a114c78d03a2089e1cd8e1a837f383c0df421f8ece23dc54a88bb0f122dd410cc1891c72028c3178184842336ac23341ff8f2638da0f0c56b1c51074652b878a837f295c71441b59b3636c20cccd990ee5065e10f8752831339b43c841859cda1d120b9ce6f0f2105ae737874482cf0ee421d415794fa281a01ec51f0079051e2e6816a827f003463b40ff86d2284a07cc227141d038607f8a08819b086450340af856e114204bc04308c90256021821080e7003404b406581c22832021c1d503c100ae0158a130d0e27642ff824d020e283201bc3cd006d00ae133802b10422812015ca0d00e60adc15a802b067a140a015ca111c0e096c0218e1b0e3a283422b8e4100ca349c19b831504a619341af8b9d0aaa01cc3ef82ab1aee099c18e8c0d02c6025415a82b7005617e46c6866f1cde19246db8d3b0ec215b43b38a9501f21e0c0ab8b2f015e026c4f740af98ea0dec0b38c7d015e17ac0c982010a0628a45a7872706a61f040668ab3167a079c48189f115ca0f4c13c863d028e04fa057cc39015d03e67038db71b1a096c3248073055635dc50680650c9a00ac69d87610ada1d9c54a8a110086386c38e84571c82349c19b831504a60d7c5ce85550fbe099c18e8c0d02c6025415a82b70bf219bc737873f16260ce424387b90ff62cf407c8b2f091a27b40b983cd121207440c285eb023a2d3c39381130f820f4c15180dd0c7a051c3114185973a15540b1837b18ea30e40578c7d184a11b20b9c5f90e3a068c06e811d0f81059e5ce8163184a1de461141579c0e3634324864d00561d842b68767152a03e20a3c3730cda0fe207ccd8d0c92381c2cd81bf1156295c45d8daf1b321ddc5b080f918ea0dec2228a2118f903e633c873d09fe26ec0ab818913bd025641e84f50972229404d82fc80e728341298b7c80cb099c4108065128e096c05f8a0d0bf21c74133825f00e60adc15a80f9067a121c04a80471452161a07cc947017e1c7412f8a110c720ce424b87b90ff60c6c07c80dd023a1f02039cb7d00cb094c506404384ce010c4108a048087096c3378267142228340a3831d01362844133825b0cde28340a382b5056e094c1f08345062a10dc3938b4f05fa064c59e816704b6099c508866f0086283421b8253062a0d7c0a38193114a1f7c077878504820a140398a17090e0804032862d0a0d059e1c88a110726044a0a3c253062a0d142528229032e289a021c26700862084502404384b619bc1338a11141a0f8421b8345008628441a2866f030a05cc5068457128e1c7412f80bf075610dc00487df056a0c7443e8443050e051c19c85310f4a123c3fd848109d6277c46488cf1275051e12f85c30be618e2021c4a514c2010c0cb8199121609f404a404384b619bc1338a11141a0f8421b8345094a298417f83bd032e0664185890b0c7e0cac0a3869104fa010a0a3c34513122234337818502e6283422b83e1128e1c7412f80bf0756002443e8443036a0d143378a610842107450683e10e3a097c05f83ab01de0e4c1ca836f03fe09840a38339008e18e42d982390302059a0dac5af0f0a090c0a383390b8618e44d285b30be620d42b981b501f2231446988010d621ecc49b428791aa235c2d4427d8486223c1b7839082e7251c38e89cf02e5044e0c9820114522652039c5f90e3a1cf427f85a5161a20ec41b89b90d9a044c24188e5034a17c44a08945117a1004039426784b6026c5058a0d0cf2282c4dd81c309fe1cf418a825305fe27bc17e87df0f062c4c47d4051941626ec028425b941a2c745074045808a30ca10dc2910fc108562b68770841b0f2c2c241d196261a3a0dac1a303a2215c19a406d88ee27c4036827c82d705ac25a80f1040e27920d6ca05093a187a0cfc40d142104ae12f89dd05ae21da05dc71f0176002c09540498092284a0c3c87b0851053621a814c830b284c155853682e722245574101838e30ac0b98633020208520b7c1b508ed056e4aa8b2f02dd04be28e815b025d057e1a98ac482ab17e44a289cf1269044e38e815502be1cb2040c113010105ee34382c882272cbc08941738f6a07520b7cb2902fd0146028857d06d5) (ReplayFast.packedGroup 6 0x2bac0d940af87a605f41ce403784a60c541a08a1108ee141c13c8037099501ae5148c4d1421014e50285b5126a18844e689d30cc604aa018c7d7113e13fc4dd8119083e08ac08f89bf00d614cc27b8a1102262d64367843108820e5c50e83d30b7d008e0038a0b000a00c42ed81e9021226ec27f806100a6227c3eb81191296008c4ce82071209014e5288c3e8063014c5028a0b137613fc0038031113e1f5c08c841f00c201ac4a5403180a628340038a0b137613fc039835f14a200c404d831504a62a6c19e81d705fe0bf44f785c5057222943c18519149d01ae4df8aeb089606ca030ca0b0b8a0dac0ca8a9a80a728340398007023a00c45028a0b137e04944dd84ff113e1f5c08c841f03062bac41d8837036613dc2e285b513ca1cdc3a488bd037a273409588e90cc6179a018c09b090e0c5417f4021800a008410081930d0204240028007004208040c98125006228144a387a1037a274c44f8121023a284404d84870d82077454f826115ae02343d087d7113e251c05f84bf0366125c2fb894a80630014090811d0042064c506809b090e0bfc05c86c0804300140108109141a014c00380bf000a00840f481090bb6282c4dd84ff113e1f5c01180310205014e0298691056a21ba029c0050042042448e4031840e2412010c0070042281450589bf05720ad415b8a29013628444dd84ff0062281450589bf05720ad427f8195077e0ce437984be80632a6c0ec80f107ee28144a380bf097e112c19c84970c36014c243402194222834010812300bd00865028a0b137e251c00380bf137613fc0188021113e1f5c20f87a10972112c49a809b036627344e984f7047201841b5402180422832030c19503b100c65028a0b137e251c00380bf137613fc002812500621f5c20f87a10ae212fc32181b30906026c0b0836b0bee06543604031941a008604d831505fd001e5088a0f0556001c4108005000e04240108c3e8047282c29c853315da172c4f24021800e283450589bb09fe283c1888005033a0424507809b11261a4443789c100421ee410d4021800a067450784250212026c449869110de27043dc823303721a8414980610f7e051a003ca0f141a001405782011422053c03983210476001c4c08031004205ec1594021941e284411d8321084a01ac07c8a390f720dda003ca0f142208ec1908005141a01cc21280af032627e41008a0501762c7444f817b0d02008c65282b3046e04943f689af00d603e451c800104a20d440c88939134603643d8824512b22c8c09a84350e6212ac2db8845000e00820a7ca0f000a02bc0c98201140a02ec5068b1d0f42251c0de868082331fac52d40d9941e08ec0398b1d023a2714159823704d22bac1a88286815f026c0028a0d00e6281450589bf141e2c74508842501b202bc34081d704120a3c3f687f100d60462057ca0f084a28340398b1d0246047405782b3046e0d4420840d9941e08ec50589bf137613fc58e8195033606741df836b0566133c000814f01b22baa0dec123024a24d205dc0bb1422026c5078425000a07a41728a0b137613fc08485db141a2c7444f83d90bb22bb40ca89e515fe172c14787f110d2299c4ce833911320f043c08233157e212451c40bb813602ea0a7ca0f0466133c13a80d9089502ee5068005141e2c744eb80bb0046284205dca0d00e628140de8a0f01760c845028a0b137e26ec5068b1d1576049408e82b3044208bc1288a15142203e41a8814f187609d2110c11d141a08dc50841bd8562284206cc1bd01b208841fe824484eb0944507822f00020c8427f82cd04ea0d441dc8245037a0a8c55f40bb940a28441588a11024a047452c8a0f056602ea147ca0b09fe227c14742b1941e109450589bf137613fc5068b1d15760c8411d82c300020ac41a88251059a2d14122819501b22afc1b5844b05450b0e5078425141613fc5068005163a227c1df82370d02075c1a98209168a0abc14742a38366173a147ca5b0a66040a05dca0f084a28144a38a0b137613fc5068005163a274c4e68321046e08ec166835104a209145a28abf032a0dac05d4287848a0362081ca0b1376040c4f24261940a251c11c89cd06b5088e100809b08ba13c40bd81210929008e0c98201141e1a040bd8121056601ac01141a5834a239430c41ef94f62bfa010c2d1004106f63f784f8836714cc392417b823a066c340416790f21cac557413d933222b4591820482572814266872309861882089c6e3180903de16c82c2804308ec21285cf05b2000c01040af8fda275c4e18a0d135e283c2128125023a0484159827500d60c8411d8237099e1ee40008245005602bc49240bb940a21342e788450bae07ba036ca0f04760c8403640af8f5226fc5518bfb14ce13f423e81668057251c4c080f680432b941bb40058042001422b8a0c8043001401580af0042097c4ee87d71042132443b40af800a00ac057825f0d06277443b40af800a00ac4608a0d14220c54502825313ba14d405786890e3a008412f87d7013601cc5fc80bb02261e9c3d48aeb067a16c4243830500ce2a7c3dc850313be08c430e89a5050a260413f4113913e14d44ee83648177001401587d7141a02bc46089dd140a2fe429a88150e6601cc38e85f900420804344800904a6284419b854304be02ec3d387a915d6170c19e85b10b66)) (q (ReplayFast.packedGroup 6 0x1fa438f888b09da043409783f30e7d04965ff869e820f07e46298a1c81ef229457c40d383f6034c565405981d20162077c60b0f4a24ca068c74d0829031e1cc81b4816717bc47780b281872e245ce8037076d02e656583ce816f1474390895e816731242f7401b83f60fd200cc019003605da04acc0d171227f404a8a05169615d464f82030db631d2056c2650add026e0848253008e02a44b5408f92be0cd2042c34b085501e62458b6505f100ce152803280e70c9c17e4031806217ba02ac0a50b5500ce019820c806f2e241f340299c220782006c5911519001605380a90d35000e0028003001a042458040039422000c04d8a0b142626c44568a0d0052041c0754029941a003400180f10d22026c5058acd141e284c0f48a03020e300430380d7010a02b2006c003142600dc4cc800d1166303451d8a05000a327c6c68acd01e226bc05586490fb6282c6db81950d1a1a2c14486150402026c50189f910a207744fd89d10d0207b4720811d024201cc6bb8a0d0052094c5064029969e00a45028947097e08e424b80b88053349c014864d062a1c9c0478b7d173a03440b18a2906f6015461c82bf0ada1d9c69d8b610eee23dc45d84710166386c508839f00f102ce1c5838c80e7026c6008a0c80d738bc0458361007d00de5068037141e00344598003142603c414487f701360c4417f4037941e00340018a13000a275c04d8311141a0bfc06882ad145200dc1e7859d024a241c48580b715a500de0018a0f000a284c4eb809b0a5e0c4417f89af001a22cc15680d114521e5c338842d02562814505806b0006284c4eb8a0f141628144a3803680d702ec12987270a0600dc2b780851302177c27f88a5140609fc22980b3105e03dc4f84037800a0c4404d82ff055a00340688a290a5e000c04782530a0615bc04288a501de1a02006ca110006284c456800c802736846d188f105aa21240bf806a801b003400180c2801b00dc00a8013001a001404d80730006284c4eb8a9d14162b345078c01141901e603c8218806f001404d8073006e000c509859d024a1e5c0558a0f01e228344858c01016e2b4a061ca13135e03ac3ed8a0f06221fdc078809b05fe2832036c5cf066a1e045aa40378006001404d807314261e5c0558a0f062235e40788a0b141a34ec17f852f0552181c216806d141e283469d8d79140a251c01b406d81761c9c1298503006e26042ab827f08a602c403e80c700d900de0018a13141603c4002809b0a5e181c703842d06220bfc15480731b6e36346068a3b193e00a405d8c9b08561c9c129864d0a062e7472082fd169e1d8401b8163114a15b404880ef0aca1a040ed8c3918ba01fc03e81ed03ce319c0b6837d073e1f1c061839500ca16b470d821e8257079c2174125831e2cea089caab0c4503be27f8a130cfe26cc57f8207015e07bc35986af034902ee11d8a1080e7284400180f10006284c4568003142601cc0148a0d0c9a34ec3b08253062a001404d8db701762b3450586490fb6363469381231c82048452c811d181a28ec64f80ab051206545018c01011e1c9c42882fd169e07b46bb8b9d114a0e7c2b681630ece0dec61c8b610eee23dc45d8471024a282c07783e1072a04ac1ca83e1071e10cc4f88a1d15ca044c14c412b896e06aa092ce1b0432381c5ba411382a60fe205dc0bb000603c650987ed13ae22b414440bb941a026c507811d02423002039c073024a048c0018a1313ae28144a387a1126902be4cd8a1280e701cc3cf800314261e9459180af13321f6c4d788fc815f09a404d8121023a1a945074073941a000c50980af0fb626645028947024a048c284809b0242296408e8c01053622b405f895912a602ac4e58b23032a01cc24b81dd0173286c353861a815f026c090811d141e11ec18882ff141901ce5028837107612cc11c406b8cb2313a033cb751c82090a030c33f09e61efc0984053939a059a01bca0b09fe26ec0304031913e1f5c3a540238e922284289402184fa0752003ce410c5d000e0028023032608043408109140a05ec003802104461f5c44f8a0d00e6026c18a8253090e214436081dd060a07b4195832700620364001800109760f3c28080670d2e28440598279088227c423b81bb035d000e0018a0d00420c541298005013601cc011820102f6121c18283270656064c3408109140a07744288125142216d401b8067145201ac3dc8231050a25a42724003941a001c0108023000a064c11182010d020424502825300e605ec243809b10a2077436081ed062a0c141958327006204943eb889f0006252c28084fb017204b44d289811422132c02980670d2e141c05984c5017609e2029c0050046064c1008681142226040108315141a094c04d807302f6121c1828a2900d608c45484003941a008418a8253000a026c0398023040205ec2438305064e0cac0c986c103da1a040848a0503ba2144092800704461f5c44f8571161a20ec41b878500d60cec0338053025a16cc01b894b0006068c4c08a1109960ccc0578a05034628444a289d713a62d642eb84410eca188a057c13d16b210c422080af1439014e00380050042008c111889f161a1e143eb8571141a094c04d8109140a04940c989f900e62bac0d9894b0682284419b80531302132c1998067189a28a206cca9f142102ee0dd816e8173) (ReplayFast.packedGroup 6 0x94c0958a0f005226fc0474029941626bc50787db133222b4506812b0e5213b426b8a1101a600a405582370c2a1a2c09681150f0619f42258519092205fc375897d110a02cc2f785b5044a188c4a0824904b504566bb8a0f0c92327c5c48c230042071c1ba837b187204ac2a48d27057e363452988ad005228345058a1101a630341b887db135e19346db85a90cbe027c0f98e0711ee2a5445d8223151236541f48d3b12ad023e08a89af0fb61ca4276815901fa023c4ef85210a3212643c1821d09b500a6507812b141a22b45058a071422034c6068c9f1712308c01081c706ea0dec61c85491a4e0afc4fe8c750fb626644d782530c9a19246db8d77032636340968a531a762d843bb88f7117611c403c8b9d0052281c5068253141e22b4505819300f22e746bb8649193e2e246118021038e0dd41bd8c390256152469382bf142236345298db70c9a34ec5b0877711ee22ec23880d3181a0dc44fe8c750cbe027c4ab83e91b2a2a241238c4b0e8211a47038006805304042d489570f0a0fa46ca8a891c0e001c23487411896091c4aa8b2f05b6252c14f85e8800f00a4114800681a7135c2a48a07040226bc12981091612038405581950a1a1b6409b852102da03a40168001046219f413a80d281c304240e0821f09e200b419185210002086a05cca0b0326080439484ed137a2a7c15c82b5056e25d405c852106a603a414e81e9090206c428080e117d104ae50786491b6e2e240e38c23004202440cb8a071aee327c5028c0f129e0dc40e98c3908c2283432681bf142604ac5ce817713fa01140f682e10eee08546c688f71a7622ec2388266837f281c5028a0d0c9a308c5c48c0f06e200840e38091129e074c0cb8c9f187211840848a0f0c9236dc6bb88ad037e2b3405582611416027c0ca850d02ee0b8459d81ed0a421ddc10a8a1103fe349c28b83e90e8e22ec2388d8d1b2a2a24703822283ff283c276888b0a1619020dfca0d140a281c0958d77141e19245038a05141a36346118b89181e0dc401081c70122253c0e98197193e30e423083e314a634ec4fe87db0c9a36dc2768b9d02ee01140f68ba70b1a0fa447b8d95117611c45448a111c0e06fc114800708d21d04625888b08c61f2426d872f05ca31740bd412b84a60424245819b025507be1e58a10800f07bc003820d1c6a089c0ff42879c0e088a0dbc1b715e50a164df887b0a4a05fc551427d8e82209c108823284eb0c8c0bf426587d20992133c233174e0fba117c1bf045205cc117844c84cb365454482339422381c1194261933222b43ed860714162d9c0ca80aa84b321ec18b8c9a8497092c62b84a713cd095e0ee8a9484a30fa46ca8a89044706fc11481890146088c0c242438c56090647b8789117606245ba823983f2090211bca13115a27444d5845a846706fc1148173014608be0b5822383f2001c1cd8e1b124d088610f82eb0db1087e1e581930eb204240e08141103a03b458a421d862e27ba047c0fd011d08164cc88ad09ae275c102868b10ed086e0bf832483d31ca44af418d831a163a0f3c0c90372031c45d8b7503f207846ca8a950f12079c05181e91c6a04c449340678c92179469381f31a7623dc4ab845f07d2019a0a2c17d0289086627f82531236293c1cb83cf00d20d04590412d941e20e409685a6811f1ca408a808e841b079c0f480a28417147c41387d3052a1d045888c4a82d32d843bb88f708be1e240b980a302d607e45ba88bb104e36dc6ca89dd07d2327c61440679b2a1e24413806681df03bc3d08577007904ee0518b7503f205aa00ac13b05de34c40b44011802200546264021838e008450340079c76001a0fcce39000d07be707879483db34c416541e99c8219520b9ce4102e50626720818883cf390431b419992da06620f0c2f3033107762b6819883b725b43b341d985e61dc2021c043171d074e6128b8e8393122418f41bb8912360a0dccc2f1b0506ce39d8a0c8063164c01841af86fe284a085c17d0215005e0088017039104be4dd812e82c70edc5034053928a014a013ca11004e0f2c0cf831a828714a41d0413f8fae2d8a095c027090e0be207ac88b01e9035606a8a12822b19fc371840881db096412e8a9c80e7094c184807281a705040a1854904ed02be5038163079d00b604d8a9c801f094c03f830d01da003c08a80a9005a04fc2b7828d041901fe053840680fb281c1f08a1103f60c34129823b079604ac04d80af15720bec18380a701a62b2c1a4807d00fe072c1c08a32815f284450987f7055a11ec0578349085a2bea0d2c5d51086289201acc751416279c01a8b72829f053c50341a38402094c186810901361ef4483814103bd063e3fb87ed08f1006e5038201003505fe248885282fb099c5034045940e308c022417b941631cc3258bc282ef2814503894f184627f45ce8c0f193e2e2462e82ee82df147c438416783f6058a030c36b1416226419a8aff00c1058e52f896f120d054e5c48b9d13fa080a061cc23140e27f4061414f9452082a09ec7a50a5904d62768bd88267010c63e410d940a251c24f821d12f20fac09985a081db07ec0764045808a309464f825710c630344a7810c82632a2458780d0825f19e437185c503a5049650784cd024904b616082bb0b510036273800c82570c3c0f583c8821b31742de40bf817e)))) (q (q (ReplayFast.packedGroup 6 0x19c1578a0b0552068c6118c9f1712071c4fe8b9d02fa0dec61c8d2718ea30340998387008209b41ba82bf1b1a19346db852115960cf469d89570192066405e83e9037235e4625862700e9025e59d81951a7602ac4ab8d790192025c1f480bd9712031c6ca88bb08ea0a1c54480bd026101d64d781e913be164427681e9090616e40524067993e00545c4830d141a326c4fe8b9d02fa071c1bd8c391b1a0dd469382bf1416281c0038a1100f20304606838718ea36dc3268aa5114a04cc020826d1846019c4fe8d8d142626bc6938b890c921f6c497897303b6091c28b81c9189623dc0dd88bb1b2a11d403a40679af2025c0f98d3b12ae0fa40638d95117611d41438067026100ee13c827f00760f1c0fb81f481832a9418682530476080408483cb146a1ef409c8b79051a12d203ccc9f1712071c60781d506f630e46938a0d1422094c00a830d141628141258c7518ba221c5a5826d06ea0afc6c680071936054c5b985170392078403c40bd989636846d188f102b6091a033c0bd1895001e00a82ab061a282c0c98db71a4e281c63a8c9f1712071c506864d154a094c02a82ff1b1a22945ce852113fa05f41bd837518720afc0338729142208ec2128077153e087c04e8e1b181a0e1c099804104da34ec4ab80c903c2381c54a8c23017a312c0dd81e7018e36547178e31117604c41d288f311ea001c2d685ef08d22d243a084991af20cd43ed892e817b2e2428d8c5d02c5019e00a8a0d04a601fc155830d0052282c0c98a0501be284411d87b10f72019a05cc253158d02d61a281cc816709a442e82ab15d1029639484d70a3228bc192409d9426064c155800505f5025e0ee8a5303e636846d188f10c8e027a01cc039142101e66c68db71a4e312c0dd80c71b2a22ec2388131050e284203aca89050d019e129807f061a28d400b844114de10e2014c25d15b90056014851f002900e6703822e802b00a45078a070072005443d84ed150a05fc07882090b3215742b38a11014a28341cb832d018201e40188341113e282c05c8075161a1e1405a40498a3e297201cc015141e00a443d851f02fe025c5078a0700520054276887b0a3e2a142cb859500721ca450880310fae136c5b8854900a6064c033804913a604944a989410b6a198c47483df06aa27ec17b82eb04f20a9c5064067941e00a400a84ed10f6147c54285970b2a00e40c981e90e521704508889f0fae08143248d8d1712071c61180210122065c64f85491a4e14142cd84db16e227f45ce8a071aee2a5c5068d3b04d206a432680b30ec213c456a8c0d14a6047402184871872316406c843712e6386c4318e0700cd025e5058079883e04645514031913e1f5c276887b0a3e2a140f48031017206da024c1930402088201cc053142622b44cc87e313ae045c585846b08b5005603c8a13140e28140148a0f09da005445888af0a4a28440248a0d017a025c104809d01c2064c0cd83bf099e08c401c80d281c3281450381090916025a069c7d702f208aa04bc0150052283c2768079115e22c42928a11009229942e189bb0fae19246c68a0d0c9a192c7038a1318462e2460783710042071c0488a07140a253c0e98197193e30e4230887b1aee2e744fe822b09fe21dc04b8d3b07c6232c46688bf123e294c70d8e3102d2349c0b784e309262e4c1d382e50aa2157c36840bd916213b419c80bd09f2170a024ca051426281c084887b1416064c59d82e5087207ac5648b71141a284c0c983cb0212029c05482f705d6034c0244015941e00a43eb8a07140a283404d825300f2284c01480e1141600540cd819d077e121c50887b9046209141154015940e00a403c8a0d140a03845058c9f18462e2460783710042071c048894f03a630e43258c73182e2d2c084848b02ee07b45ce864d141e35dc62e8d3b1c0e1ddc5c48c0f06e200840e38091140a253c0e9819718721184505864b18e6305c5a582e113fa00541f480e303661d340da845f1b1a192413e40e38c920762070c51f0136094c5098109141e21ec27683d116760b9421c80a705ea0bac0f58ac916e228441e58c5901a71f2c220828080f3281c5028a0f005221ec3f189870c9e047c5058201115a0f44084887b09da2cec251875915922dc43e481ef042500a609580d3137e00a45098a0d04a61ca450784ed142201e415c87d908fe1464248817f03d21bac18b87fd060622945c087810bde2264071407981a60fdc5c481c7184600840488197193e04ac50785491a4e141407e89fd0052284c506864d0c9236dc6bb8d8d02b234ec512876114a604546bb8a0f0c922e240e38c23004202440cb8c9f1a4e1414506864d0ec2294c09580d3137e192c0148a1304a636dc503819301c201e46068b9d012e218c021844503e6255c47b83e9117611c46ca8a890465045629e8c3916c21ddc47b88bb08e204b41b38114825b34ec693802914262834129864d141e19246db8c23140e35dc5c48079173a00dc022895707d236545448232822b255c13240d3941e19246bb8c9f1712308c01081c706ea0dec61c8a0718ea04ac50682530052284c505819300f22e744fe810105c2152469381f3042a19346db8d8d11ee22ec2388d3b12ae0fa46ca8a89046502ce50981930402094c084809b07961b6417284390092029c0f5814108821f2c13d4029941a) (q (ReplayFast.packedGroup 6 0x10c28c8017187234ec23083e3184600341578b1f01aa0af425c89d1139631740d2809505de019412b802a801b00040038a1309ae13fc4dd8015141a2be400f8a05154626fc28c8c23002e1ca47038d8d14222b345ce8db70c96327c55280310002001c50984d709fe26ec00a8a0d15f2007c5028aa3137e14646118a0713fa2e745c481c702fa02446068043032e327c61c846107c634ec00b833908961ca4703825300fe36343268a1104762b346bc830d1b6e192c0fd8a2918ba025403281dd152a00ac5b982ef040630d461b801d18e606041008167019a00340ef828d007500c670d803118ba0252018c9fd1712071c0be8091181a010c0cb8c3908c20f8c69d8a05089619346bc806503ba2a540158c5d05de0074014402b9a762e9c1f480c71b2a22ec1118a8901a219ac5f58c4a803f381c00084ff1376001c5098015141a2be46c6825314222b346bc84d71712071c5ce89fd02fa02440cb830d1b6e327c019807d1c36007c69d8a071846026c4a7803708f6074c022833d18720c9428c846105c2019400b81dd052a18ac015401f802a00040038a11141a01f470d830d04a600cc7038d8d159a35e45c481c7173a27f40be8091032e36dc64f82ff0a4234ec5038c23129e00dc0e9804518721184170806503ba2a540148e07000213fc4dd80071426283457c8d8d0c9a28445668d7909ae36dc0a8801700362a8c00f83e880572a541204029852a090a00fc177174d005e2c984b10b11001e00a830d00020aac0148a11047610945068253154a0bfc03f88a50f72001c155830d0052094c03f87b905fe148455288a5084a08ec27f89bb09ae2be401582ab061a00a4129807f0f720bfc2908aa5114a08ec2c984730b1212c45518a0501be0f2c0d3888b140e0424155830705fe2ae42128a35002e2de41468acb0a2a051c06b801f02e900ae01587b90796067c0d3831b0cce0042015ca050e5226fc551844b0922023c5a482cd00561644112806c800f001c04e800503360efc46f81cb039e0914149829101122e041f8806f00e203ca00fc1050709001e21282ab01fe0de41c7801080030004003887f002a007c2a48983077203c418682ab058a284200fc001000e174450580f1140e0054502800f8212064c27880051421001e00a830d000e326c5064007800e284c45680150002281c50584d700622844506825300fe003c0468b5b003e00d40fd8a29001900d60078007000200c470d8db71416281c7038a0d1b1a193464f8b89038e2e744fe817d06f630e463a8c23020234ec401837505c215246bc806503322a546068a1100360fa45d3851b18ba030a00fc4e70b22260c05287c50fe6290200dc0c71b2a22ec1118b7515121e344788189148608e2006c4d7011a2d6c4a38729115a08041f081fb003625bc1a489eb019a059c05786ff009a148406e813d001a07f40d6832509de19943b4400f9416281c0008007006200541868e07141a3634129864d1422327c5c481c7173a27f40be837506f630e463a8c2302020b842a48d791b6e08044a78033001e0a8462e83ad1c36294c69d8a9500ca23dc45d828716ea2a243c68d9503120fa40518ba7030a00d40fc801f011500c600a8a0d1b1a0c345088253140a00cc3268c9f1712071c5ce89fd02fa0dd41bd8c39181e0e1c503894f013e0b845058c5d000e36dc1008c75001e386c7038d3b1006308c0bb82a1174e0eb406481d911ee2a5445d828716ea2a243c68d95031206e405181b3030a2fc404581f8800f00540008a0b1422001c00a82ab1416064c508830d0052281c100810901be10e436c81c1014e0c6c07687b100220c0c2188435141a0c1c1498156800f28143948077084a08ec18682ab0052152416682c50772260c3dd87c50f86283412982ff00fe027429087b909ae03ec0a4800d021a112c19a85cf17c60282000cd3b000e03c400a8a0d00aa381c5058015000e03c40c9800114223634506864d193e2e240e38a070402017436c8c0d03aa0dec61c8d2716c20dd415f8b9d18ea27f41c3814500ce01044ab80c90332147c278811d024206bc09380b51c3608ec394830d04a601a403580131af204d40188b71019d004e1f480c71b2a117c3c48173014605ac0fc8b75104e1f4c3a08bfd18ba004a03ac30d017101765058015000e03c40c98001000a2842012c1130c3100060038067141a03c400a8a1113ae22b45058a07004a00540038205140e019c50680bb0fda227c26b8a11135e0004078402589e22c940c889d7061a03c4102811d02420acc16283b901f2109405d8a0b03260804129802513ae147c3f6830d040a135c0788425017622b439487a90f4e02cc42e8b2300ba2a142db89590b2e16544cb811a804b06f403d802b08ee10143dc80e5009e06aa000c9d7061a10944568a0b0326080415582530352029c05482cd01f22c2c3dc83e5005624d40de844b000212ec2dc881d0a020b5407480251569019e505800701e2064c5038201002a281436c8a11000a28145088007040a0f2c50680f11416281c10080150556094c15080e6800f01e400a8a0d1b1a094c3268a11000e284c456830d1b6e349c5058a0718ea327c5c481c7193601fc5ce89fd02fa0dec1ba8c39057e019c15481a3145230341c38133008209b46118097002a281c0038a131422283403c830d1936) (ReplayFast.packedGroup 6 0x12c0a683130cc2292c5ee82b7056a2dc45148ac503c603a40b683f101960f4c50e8431001e2842003c00704a62832003ca07184600dc5ce8b8913fa042c01081c706f602440cb8461000209340038d27057e283c505866f0c9235dc6db8a0d0c9a36345298d3b16c21ddc47b88bb08e2008c0008a0f0a3a19bc276824d0e3e0bec5ed809917ba166c5088e070036316200cca0b03260004507866f09da281c126871f04d200644898919004a007428e87df157a1f6409f8bdb114a136c3308a1102e22a7c5ac847f16ae10dc2d88a3f005e156c049882a803b00045068d8d0c9a34ec1348b89184600840e3837b1416283c33786491aee02440cb8a07049a36dc5ce803713fa001c0858d2708c20afc5b08a530eee23dc45d847100460072012ca0d07ca08041f6832d19360be414b82b7056a09cc5148059158900661348a0f003200943ef82f9141900960008a07003209a450784ed049a1474506825905f2198452582b7056a15742b48b7102e22b1456a833d14221cfc3dc8263097631c4088401984d2282c0c98001141e19bc276824d0012147412f80250fbe2af45ed8661149609ac2cb81710b8611fc2d885ef0f020062012ca0713fa2e745c48c23006e042c01081c706f602440cb846100020f8c50786491aee28346c68a530c9a34ec1348a0b0cde09346db80071a4e2d843bb88f7117611c400e80238c9a31d45058db7171228441198a891b2a0fa44ab801f140a3034040401f8136178200ec001141e147413481930cde13b4126871f05f62f6c04c8bdd0b3628447038b590037074421b81731c3604ea00cca1116b2111c47382dd17fe180a00bc2e9021d00561b983f88027111c62c40118a4e148c2e186bc801f13b438f8a4b09be2dc40af8416800f283c2768063017d00160e286768003001c0788015000201545064001800e005407882ab000e003c000800514ca04645518a0d0672112c07880151422109411d89bf15d626ec00886ed11662b640cd819d077e133c122886b0951004600280070002299408c8285154600540788a11001e273424887290046109411d89bb0a3e0c344358b49059a060c2ca8b30801f0004003800514ca0464551849108960a1400a8a11137e2bac39480f11376008c28f830d055624d416682c5128a25041dc854b12fa2cc442d8182800b000427f8007113e03c400a8a051422003c4eb8a0d000a281a007c0150002001c0788a051422283469d8c9f13fa2e745c481c702fa0244607804318720044503894f1846218c401819708c20f8c3268d8d1c0e147c186817704a631745d38033019206640098b110bca003c14a8d7902f623dc1f487410e9a082c22f80188027363400a8001000e03c45028a11141a193469d8c9f13fa2e745c481c702fa02446078043187208ec1e58011084a067c1558017140e253c61188631006065c23083e302ee2e9c0648199061a094c01981091c36381c1c38d27046a1ef45b88013021213fc0788a651376147c276887b0fae056443b8427159219ec2c982e500c1004e6bc81a706a2016c0168c73002500661088038802f10941a28b4707121062008c0f1113e26ec28f811f0ba21fb433f8965061a1e145038109141a0f2c212823b0556020c12980110816015c13f81d7060a0a2c10c40058212147c155886b013625943c28011077e001427881d7020500361678426800f0054003830d19362832003c015141a36341298a110002001c509867f115a2b344fe8b9d13760c346db8b89001a229444d88a3060615bc1578b1f0a42181c06a89cb1c0e005c5028c0d0e5217541c38a071846011400d801f1af22e240e3817d0122010c0cb8c9f187211841f18d3b00ca077454a82530c9a006462e829505de23dc5d3801c803f007c3c185b9004a245449488e30a1e03ec16f85ef03e21dec54684a1066210f2012c00d1136228c5068253002a22942b785210002001c1868303055e181c509867f01aa26ec4568b1f1396005c00d8db71c0e2b346bc8d8d13fa2e745c481c702fa02446068043032e327c61c846107c634ec50285d5070e011403281dd152a308c394864d142200ac62e82ee803f003444d88a3141a094c00a88a50ade14840008007061a0c0c1578607142619fc06a89bb115a2c7c4e58017003636dc7038acd1af236344fe8b9d1712071c0be8091181a010c0cb8c9f187211841f18d3b140a17541c3804500ca077454a8c230e52193450884d7089600ac62e82ee803b22ec128401b940a1ca42c984990bae154c35a8024802f00040038015141a094c1868e071a7636345088acd1af22e240e38b9d13fa05f404881971b6e327c019807d1c36281c611894f006e074c0228c3900ca11841f181dd152a00a46db8001000e284c45689bb002a2834129830d001a229418182af1c0e2b346bc8d8d0ade1484508807d184600dc5c48b9d13fa05f40e38091140e253c0e98197193e30e423083e31a76011403281dd152a386c1e580a900fe0aa418d833d0cfe2c7c4e580d50c0e228c44d864d0476135c0a8859300360fa45d3895702ee349c39480750bae251c5ad8a8d131e1ad43e2862501f6112a006c015141a36343268a110002001c5668d791426135c33f88ad1712071c5ce89fd02fa02440cb84ff137636dc3258c9f15f2381c00f8a05181a1ca44df8aa30896))) (q (q (ReplayFast.packedGroup 5 0x1c2958ba913ba283c3eb881b00a6005c4588191049d005e00080070022283a00ac001000e04a45074013966220ca008c22d0251003e0038001001e282c5088013140e2834129830d047603c4304860b170e277410083b3007a0042009ca0f10f627742958a97141e182430587a70e7d003e00380f100022774505852b032628441e580130d061a145758935141a094c00a823b084a0aac186800f00661fe43de801116e2036c0588187058e08fc3dc82c5018a013c50382010989005650580130002001c34186850252283a009c00701e2000438f81931752081c50682531422001c078800113ba14ac50382a10382007c04d8a9f002608ec212830d194a004400780ee802708b4295871f141e061c43d87d7103604a440b81a1080500461e5871f0022062c13b4011930a039a003c001000e284c33789d90d0e22b44d78a0f15020c3412685ed05f5003e38f80f502b9001e000824d000e0c3415582ff1419001e000824d0e3e283c27680070cf200440078a0d04a60cb412c82f916c6014415b82b50026149c0b28bdd140a120c24286ab085a08f40134013941e096400085c709da004c000871f0a3a2f72009ca0f04b213b424184850d5610b411e8027140a2a8c3c1876b13ee0cd2007c67909da093438f851d01fa04bc39e81c3001e11fc3ef8a0d0a760ef41978161149500460038a0f140e000412680130022311c01240118002283c0038013049a00443ef853b065a2832008c001141e001c00984ed140e2834129825905f20adc15a814f002e00045038a0f0b8e26ec276871f0b86284400f8a0515461e0c4fb80111376283c131826f0d56171405b8482802329043b588d90022171456f4013940e064c33784ed049a1c7c28e80fd025e003c3ef853b114a0ebc017843716b22842007c73d0a3a26ec0ac818d13bd001e000824d141e001c3ef853b141613b428e800f0fd2283403983bd05fe0cac525816506262dc450281930002093450382010212078c0f28253141e19bc1418a1118b210c42208157020e05d42638a37002a052a007c0010a3a00241268a0f000e1f7c3ee87d9157a282c0c9866f09da1c7c23f8b570b8616c40078953141a0ef4330826b0b2e17bc5ff87810c06284416e8c59153e10dc46e82170d71003e0008007141e11fc2d887dd0b86002412687df0032282c3378a79139e003c3d68bda801f147450784ed0cc209ac2cb85ef0f0217240098a10800f001c1298a0c800f001c5058a0f09da281c000800f141a096417c801782ca281400f8a10801f000400c824d140e282c003802500220ca41008193141e19bc276871f002e283464d825905f2) (ReplayFast.packedGroup 4 0x22b450381230856001c1ed8201069a0d3c32d8a0515960ce4023872900ea02b40c788a501d624ac496890d139627444ec89490c3617c41e785b3032a0c9433880d50f0603ec2dc86b5000a136c17685d6801728440008a0d010a281a004ca09140e00240008a0d07b609545078a130fb626644d78123159a23f43378a0b032a23b405480a7167e2842004c001140e048c506805f1421001e000809b0c6900065048001000e0024532800b0c12182c1d5878314ce227c4b2400b800e00044ee80090e3e2682004c00701e2000438f89dd141614ac0078a050bf2064c0438a11141a094c00486870d061a14575893502aa0f344a0801504761094155830d007e01d42098235030e003416380f915d2083c199885910b609c41a08a0712b200bc0a18b570f06164c4c585cf135220ca004ca0d04a6001c07880010e3e2774505852b001e28142fc8193010e28441268ba9002e08ec21282ab061a2a7c56c83050322229400585f3001214ac38f87d71036014c1274009858a0b341dc800910ce216c2ee8ae8801300042d887330012001c4ee852b0e3e0044440885d166229e44688832802301242a7855b0579002e00380010bf21c7c5d48a0700160b9c399822d00122844078801115d60c9453382cd02aa1e0c009401780021c7c0078a050bf2)) (q (ReplayFast.packedGroup 1 0x2824078807f09fe135c5088007167e281419c80a9154603dc0564005801628240788009141a28440058a131412000426b825500fe08ec1dd8a0b135e) (ReplayFast.packedGroup 0 0x28240008003140d00060008a0d140e0f6c091800504aa002c50989af0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080400000004000a000000004000000084020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080400000004000a000000004000000084020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080400000004000a000000004000000084020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 86, 91, 122, 157, 159, 174, 206, 215, 228, 231, 235] 0x8900080400000004000a000000004000000084020000810000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
