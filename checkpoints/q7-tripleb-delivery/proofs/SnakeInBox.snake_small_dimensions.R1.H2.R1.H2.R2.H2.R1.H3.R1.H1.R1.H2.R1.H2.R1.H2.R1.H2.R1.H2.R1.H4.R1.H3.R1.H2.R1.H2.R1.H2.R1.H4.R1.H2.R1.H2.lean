import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023846f8a1)) (.fork (leaf 0x104a07) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc037e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc9d8c240)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb9d6c236)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f460881)) (.fork (leaf 0x1422744c821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf0dda256)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e2744d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2d459833) (leaf 0x152874))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe95cb252)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd1d9c244)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc2d7e23c)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf8dea25a)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b724c)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722d452895) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x10fe18268)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043c871) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe6dc6250)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744a815) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcdd94242)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x101dfc260)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5702e)) (.fork (leaf 0x1c629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf4de2258)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdc5b124a)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c22844f89d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xed5d3254)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd55a3246)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x107607262)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc658523e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfbdf03de)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2844e895) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12781e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1358ba)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846c8a1)) (.fork (leaf 0x2022043f87d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c678cb)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1288a0)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16a2744c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbcd722e2)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12c828)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e2744d81b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12589a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d4598a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x133836)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xeb5cf252)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123816)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105e04262)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4581300)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfadee25c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744d895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe05b924c)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b268)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1e6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe7dc8250)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122814)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x15a29416825)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe3fa)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12d8aa)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b324a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615266)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x15a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb7d68236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x148860))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722844c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x124818)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb215c2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10960b264)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a625449883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc7d8830e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12f82e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13a2544681d) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2b9))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x11462126a)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba36c668cb)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2744a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcad8e240)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xff5f73ec)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744888d) (leaf 0x125643274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbbd702de)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf1ddc256)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239434865)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10ae0e264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd259d338)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e82c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdfdb824c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x110619430)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe75c7250)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xced96242)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1025fd3f8)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbfd782ee)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x6a054)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf5de4258)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdcdb224a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb6d66234)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xee5d5254)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd5da4346)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1328b4)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13625449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xc758723e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2844e88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2026a)) (leaf 0x1be36c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043e861) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2844f88f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe65c5250)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x121892)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x130830)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10c147) (leaf 0xbdd742e6)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x4f01e)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10c163) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdbdb024a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc598a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea39471865)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4d62234)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12a8a4)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd45a1246)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150870))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x106605262)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11f80e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x12222408809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfb5ef3dc)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c268)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x129822)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd0d9a244)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1035ff3fc)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11e80c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf7de825a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12681c)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2cc52895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x134838)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb8d6a236)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844e899) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12b8a6)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x109e0c264)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239c72869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x120810)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfe5f525e)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe35bf37c)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da394668c5)) (.fork (leaf 0x16e2cc53897) (leaf 0x2bd))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x114e2226a)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021f43a83d) (leaf 0x115623444))) (.fork (.fork (leaf 0x10213d) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe45c124e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xca58d240)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f725e)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da39452865)) (.fork (leaf 0x15a2744888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba56d236)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf15db256)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd95ab248)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc35863)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d639c71863)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe9dcc252)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c336)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x131832)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc357f23c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf95eb25a)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b736c)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1568fc))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x110619268)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe6dc638a)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2644b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xce595242)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd260)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x5a034)) (.fork (leaf 0x15629c51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf55e3258)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdc5b1360)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3a472865)) (.fork (leaf 0x15626c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb6565234)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xeddd4254)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd5da4246)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132834)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12e25449883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc6d8623e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfc5f13e0)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12789e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x11361f26a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d639c728e3)) (.fork (leaf 0x2022043e879) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe5dc4250)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121812)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x126645274))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbd5732e4)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x103163) (leaf 0x12c8a8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1762744d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdb5af24a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62d459893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10c611266)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb4561234)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x112a23)) (.fork (leaf 0x14227c4e899) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12a824)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x111197) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123896)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4568a9) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x105e04406)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc4d82302)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d452825) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef25c)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744d895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b9370)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc838e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe615429843) (leaf 0x122894)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff260)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11218f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf75e725a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdd5b3364)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10e615428)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239462865)) (.fork (leaf 0x19a2444688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb8569236)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f891) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12b826)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124898)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x10960b414)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc8589310)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe35bf24e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ee2e45b837) (leaf 0x2bb))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x114621440)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846c8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14585a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128820)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcb58f240)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf825e)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x125643484))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbc5712e0)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf25dd256)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142854))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12581a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb355f2bc)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x105603262)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc3d802fe)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12e8ac)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdfdb836e)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x110e1a268)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d6394718a3)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe75c738c)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xcf597242)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe260)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc05792f0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12d82a)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023c4768b1)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdcdb2362)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc59833) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14426)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11b806)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xee5d53a8)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd65a5348)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b448831) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x108e0a264)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16625449883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc758730c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2844e88d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x2b7))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x113e2043e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043e841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe65c5388)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcd593242)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x13b846))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11d80a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5602c)) (.fork (leaf 0x15629451883) (leaf 0x159eac556))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf45e1258)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762744d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdbdb035e)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762dc59893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb5563234)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f89d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xecdd2254)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd4da2246)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfbdf025c)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2744d88d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe0dba372)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c436)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c718c3)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1298a2)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd159b244)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x103e00260)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1d239c638a7)) (.fork (leaf 0x14224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11e88c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf85e925a)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdedb624c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d459895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1348b8)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x109145) (leaf 0xb956b236)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf05d9256)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd85a9248)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c416)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2644a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe3dc024e)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bf))) (.fork (.fork (leaf 0x102a03) (leaf 0x114e22442)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efe7a78b249f7b3d3c5914fbb9e9e2c827dccf7316313ede7ad8ac29f6b3d6c5604fb39eb62afa7d8cf5b15793ebe7b38aa09ec33d845484fad9ec22a3a7b1cf6315053d5e7b18a809edb29cc7b68f5714c93eae7b68a609f53252c22c4fa79292092a7d2c94504793e8e4a281249f4325240454f9f9292017a7cec945008d3e6e3df8a090f853e66480848f0bdd3e5e34b88669f2b25340438f93865a03da7c8c2a31e513e3e29c853b12c53e3633e887910993e2e79984870eae11f27c4c0fb12993e1e627869918a13e166188f3718653e0e306860f0c22184c79787430e8a258a7c0c19512a13dfe4a4857302653df64a680f71c4203f27bdcf330eaa1db44aa8f7980ee01ca7bbc82910563caa7bac8c710e13a2e14882e704860b827a9ca9915363d3624889529e9f2c7479a8b1e9ebb2cec2b98b3c9eb32cac4cc8b2c9eab2d5c5ac8f5182ce25427afcb491e7a2d2a7b8cb09160e264c56e4f6b95e203a45794f739ee62c0c5788af31eca3dcc7b48f5b16063dac5598ac315aa3dcc7ad8f6716063dac5828ae915d62b745688ac11ee22ac27b2cac7131e2b227b5caf315e22aa44c18aaa9ee73dcc7b58f5b158a3da455b8f65154e3d8454b8f5f1ea23d547ac8f5d1e9e3d346ff8dfd144d3d367a68a349e9f3d3c5214f5d9eba29327accf5914b53d567aa8a6a9ea33d4453d4f5f9ebe2a227b5cf5b1ed23d9c7b08f6315b22b6c5638ac915862acc55a8aa915562a8c5488a831ed63d5c7a98a6314ca297c5298e8b14a13dae5398a6d14de03ac7b54f739eb63da47b38aed15de2b747b78ad515862ad47b8caa1153225fc54d4f6f95ba2b1c4c58ac89edb3db45278f3114a13db67a98a529ed7144c4a64f5b95723cec55d4f699ece3d945524f679ece3da47ad8f571ea629d453b8a6f14c6299452f8a531d1229427b4cf6315093d9e7b08a929ecb3d947b18f5f150d3d967b08a949ec729f479c8a7e9ec32a2c7998a8c9ebf3d447ad8a789ea33d547a88a689eab3d647aa8a589eb33d747ac8a4a9ebb3d747af8dfd1bf628927afcf4d14653d767a78a409eb73d447ab8a669ea33d547a88a569eab3d647aa8a489eb33d647ad8dfb1bf2288a7adcf4d14613d667a78a3e9eaf3d447a98a549ea33d547a88a469eab3d547ab8df91bee28827abcf4d145d3d567a78a3c9ea73d445228f531eaa37d46f98a1c9eab3d345154f539e9e28e27a8cf511ea637dc6fa8a1e9ea73d345164f5194763d3e4a48a369e9b25145144f4b801227340054f498012272c0054f47801227240054f458012271c0054f43801226fc0054f41801226bc0054f3f800a25cc0034f3d800a25c40034f3b800a25bc0034f39800a25b40034f37800225ac0014f35800225a40014f338002259c0014f31800225940014f2f9296251c4af4f2d929225144ae4f2b928e252c4ad4f29928a25244ac4f278016250c0044f25801625040044f23927a002a790c93b00153c7e49b800a9e3b24cc0054f1b9262002a78cc92f00153c5e496800a9e2b236c0054f1391b2002a788c8d700153c3e46a800a9e1b234c0054f0b91a2002a784c80900153c1e403800a9e0b20140054f039006002a780c80100153bfe3ff800a9dfb1aac0034efb8d52001a77cc6a7000d3bde35280069deb1a8c0034ef38d42001a778c69f000d3bbe34e80069ddb1a6c0034eeb8cda000a774c66b00053b9e33480029dcb199c0014ee38cc6002a770c66100153b7e2c380069dbb16140034edb8b06001a76cc581000d3b5e2bf80069dab15f40034ed38af6001a768c579000d3b3e2bb80069d9b15d40034ecb8aaa000a764c55300053b1e2a880029d8b153c0014ec38a9a000a760c4bd000d3afe25d80069d7b12e40034ebb896e001a75cc4b5000d3ade25980069d6b12c40034eb3895e001a758c4ad000d3abe23d80029d5b11e40014eab88ee000a754c47500053a9e23980029d4b11bc0034ea388da001a750c46b000d3a7e23480069d3b119c0034e9b88ca001a74cc463000d3a5e23080069d2b117c0034e9388ba001a748c43300053a3e21880029d1b10bc0014e8b885a000a744c42b00053a1e003842900093a16003842700093a0e003842500093a060038423000939fe0038421000939f6003841f000939ee001841d000139e6001841b000139de0018419000139d60018417000139ce0018415000139c60018413000139be0048411001539b6004840f001539ae004840d001539a6004840b0015399e00484090015399620180089cc70eb40044e618756002272fc3370011397619a80089cb7094c0024e5984a2001272bc24f0009395611380009ca708940004e5184460002727c221000139360a480049c97051c0024e49828a0012723c143000939160a080049c8704fc0024e41827a001271fc119000138f604f80049c7702740024e398136001271bc099000938d604b80049c6702540024e3181260012717c091000938b603880009c5701bc0004e2980da0012713c06b0009389603480049c47019c0024e2180ca001270fc0630009387601580009c3700a40004e19804e000270bc025000138560028023000d384e0028021000d3846002801f000d383e002801d000d3836002801b000d382e00080150005382600080130005381e000801100053816000800f0005380e000800d0005) (ReplayFast.packedGroup 6 0x411e018894f006600d482388b1213540ae25390570faa25444a7903b2092403484f8573074640ac0e581e5213a3adc4589090a1631ac4822507f8faa41fc857ceb7098e13fa856c7d5129e40e432189529ccb41948358ff90d621c92848d06920d64244847907d1e5d426670c8e171c36389c7129077209e129c07990490ae6021c815d02b123a07942eb8600a09f25444a6820f01f5420e26986b10f8141fe7fc8f2f0d161ac439250778062253c4589076a0b341646eb50aba0b23752838d07112a941de83b90ab20fe254483b90ab0062253c7138e1b1c2e420c109905f209d41fe83f8956a10f21dc43a8962a107254483b87fd2156420c07a84a70062253c0198e27006a386c70b9087213e417c82790990d661bc47fc90652143082c85050a9898e13fa83ac9171222258a763c6bb0ddd3bae7758ec6a1473bdc77d86eca13b18ec26284fea15741dc3fa80330faa00c44a78035116242ac79c8e191c2e386c01a8e27006600c4017907721060b3c3ea909d214603d44a788b112a2129c35986f10e5242647978ecb0416084c84f90652141428e4ab894f11620b4c4a880f5094e3834701867d21463cbc84b904120ea0814105821320ca3e840468017040642a40f383d31cca080283ad07701ea129c7138e1b1c2e38647078e0d1c0a380c83a9048a1571aec37750a98392429c4a95097929e18ec84b50a38912254a850d0471dae40ba765d00d1196207445050998912254a84ecf39006600d470b89510faa386c018894f116241a433e9083213a3cbc83b80f5094e389c7078e0d1e62381470190992082082c109906520fa3b547d09057011e41ac00c81391efe066c1d1886d1d96428284ccf39006642644ab80351c2e38643ea8e1b0062253c45890690cfa420c84e8f2f20ee03d42538e271c1e38347988e051c06412480790a320e9429e307860aa14b1c2c38086f0a0eb413483a50a38ae641a44a7863b20fa3b542c590a110da1a44795848312a542867738f2b0906254a84ec48912a54266018894f116242644a880330faa420c83b80f5094e00d47068e030416084c7d09057011e41ac00c813912a200cc71380351c36385c7078f311c0a3dfc48e819b074642742b790471dbe21a284fc4eb09e2149284ecf39213a120c4a9509d923a41a47fd88711dee3cbc2448952a137422c7fc86b30de1426670b89511c4e00c470d802f1c3200d483b80f52106129c0198e0f1c1a38147019049201a0e8c84c87d5129e18ec26284ff1d6e22c44a7863b0ae61f5479c90692122425c797509983ca072c83ad0751f41425e2c88ed4a12b245c32d893e9dab253c2d28ed50b45424e35887c8a0fb41f44a750918d163bdc847c869143621b2846c94f0b1a15642d1508b9db63b5c2d050898b22227a843c4ed09e61492832d065129d4216260847ca10741dc018894f005e00d43ea9041207142061f183d0a0ff0fec831507d9dba3b642d0507b8aca3cba83cc7d5208240e283bc981129941d67bf808f075204e2839c4d30f8541c615f89b3058141be7978ff90d5e19c4379506d92a20e84806506b8df61c1c37850698dde280c37650678f36258a82ccdd11e8e374a78bc6b70ed219c4337505b929a40e4326864120be254445886b30426082c82d86ef0de21cac7798f1711421c0437f90569e2f3cc470188291eee41542608f170a0611f429588e320b140de01780350062253c3ea90372071415e82b894ca0cb3b3476785a0a0c71f5426387f520b941863ea9044a09f4034465904ea0bf0ff43ea86b12089413e45886b3209d417635d87c0a0971d9c825505b8e5a22dc37850598c0e3b4479750578a3e277c2904f17a08e180478b891912c541562ea85d31e55414e26684fca0a31acc4588f89201a232c3ea904f12ae0fec822504f903a2282826c1bf03c940ee3ea903b0c76407a825c7651e5541260cf8950a08f182c4fb8602a08b131c821c7f10f8141063218952a07f3af476b8f2ea07b1cac3968962a07707a47c4864f207313f44ef84faa06f190c4a950359d7e3cba763cec71e5540ce38e8a030e3540c631d901ea05f253c2d086f11db63fe27f8cff112a940b63b087eb0f8d40ae2e8891d0c0140a63b48f2aa04f1acc44d50259e8e0fba80ec94f0c76164480e502387a2255a810c6750ddd407e3ea84d309f940764a784491162168a80dc25b04aa3ca27f6c2651fd9406648088eca02f3cd42ae858d0aad405679a81c90ae2155a809c1ef135207a2808c2eb05ce3cb2807c8cf201b06644a8500b91f622f449c50099e96233448b893ea00f255c47c89111ff9401630e85b30cc9400e30d8ff8a00318f432289629fff1c7c50087229ffb23cc4ab4ffb904a209c7954ff98e5e1ca47974ff787f207140b681e49feb111c39786f29fdf1e447f74ff385520aac7944ff19dea1dec7f7c7931e5d3fb612f8f289fd704140838f2c9fd3243c48083d49fcf0fb41e64fe58cfe21e44254fe38e961d3c7954fe1854e0a947944ef592aa1ddc77a877a9fbf0f942f24fdd853a0a6c7944fdb9be238027c2cf8518793f667c28c3a9faf3e1461c4fd59f0a30da7e9cf8518693d7e7af8b549fa33d7c5a94fcf9ebe2d427e6cf5f169d3f2e7af8b4c9ebb3d745a34fc99eba2d127e3cf5d16853f167ae8b409f873d7459f4f4f9e9e2ca27e0cf4f164d)) (q (ReplayFast.packedGroup 6 0x1ef28a8d1511eb23d7c7ae8fc116723d3c7db8fb51ee63d9c7b48f5b16322c1c58d8ac71ede3dac5648b0909d22a6a7b5caa1156a3dac5648ac716122c1c5548aab01ce14244a64f6b95862ac45608ad715d23dac57f4fb59f6a2b447dc8f7115c93ede7dc8f711f6e2ba45808f7316353d667aa8b62a2a32ddc5ba915116ca3d645b351519f822cd47e48fd11ec73d545b04fc19f823d8c7b08b0122a23edc5754f63962e3d8457d8af115e62c545848995160d3d868a88ae715ca3dbc8a9cfb3159945467d98fb515a53ece7d9915122a63d847b1914f1ed9454e7a98a9ea2a344dc557514fa29e2534536845714dd453e53690e114dd45366118f411849452e62e8f3f18bd452663586cf18d9451e8a3894d1a5a0cc469551479a561ff469651459b3222cc6cd51439b8643ac6e04faf9bc23d246f151419bd23d2c6f54fb79f6a2b5c7db91371ed22aca7dacfb522823d4c7d75141a26e2ac289fd0291e561b043de513d92a623fc89dc5690bc944e64a881a500a2403289bcaa920762aaa89acb071612151c2a08f2ea2671c0c37e8870a26325541488231058544be35e87d5087e1bba721c951032a390c0cc512d8faa41a2895c7d508921adc377512992ae23fc2df88f2a24f091c1348228a24b19ec37b5123a1d6237c1eb51218c22183c7fc511f8e72258a88ec71b0e4a114c8898f2f0e6a258a889c7332225446e4a9856912a623fc32385eaa23312242f751178bd6254a88ac5690bd5444e39b8f2ea22322b444e510f898610f421a510d8eba121423e510b8982130c79551098d6622ac44e5107929a12642908ebd0c0d44164a989010bcd440e4a98ed11d9a179a880c84d13fe213a87fd0f90c3a40f287ec77512a943ee2f18952a1f3187c3118ff8a1ef01fc79650f592ae23ac50788f29f230a7c7c850f387a6255a72cc2d91cb20b7a878c94f02b60e340c050ef902a205c79550ed8b4a253a875c90d12a543a64a6852321aa439e2968f2ea1cb0dfc1c48960a1c71b0c3648f2aa1c301744a850df815a02c479450dd868e0d1479450db87020e2c4b050d98e821d1c79750d792aa1dec4ff877ca1ab25342918eb30a3d434e0f381f1135a18c2868c77712a9433e1f1833b07b143362a1854512c5432e43d887710ea21e4797853d0a7e258a864cd7910fa35ea863c7a50f563cba862c823112d430e10790c1829a404a840c293210142fe3f287ef12c542f63b584e50f7942ee2da85b112c540a63b59028a1731adc79550b78ed21adc3df50b5898e1f22859c4cd0ed61efa848c79d0f323cba807c951201e0e8c84dc99b033541fe43f888112c5411e410881f1e55423635c86eea1432e4c5d450758a5e14c483a50798fe21f2284fc4990c0d39964ea85289c2f03fc4a650779c3200bc018803320ee389401a8f391c2e3cc4732894f12a2427c83c894f11621f54834904120fa41948508953090642347954ecb8efe2552850c8c7209d39964a790410faa22c473284c709fe1aec29586f10dde27e47974e65a13e2542841c7d5210542be4358a0110dd422e845894ea13f25341078100a06f162c849c55f0aad3ac67588eb70a4942266d68f451b5d42c63ea90b09d57082c826505186760f5a84ec6b10f89429667882ed19e53e866bc8d7b110a221c79750ad85260f4a84bc4c7129940ee04484a71299389e6628cd8a05734e47a18d3aa15737348555077a0ee389470b8e1912a240ac4ab8e2707f6386c3ea86bb2089386e4a6820f01f5389e70c802f006641dc3ea8031129e22c44a88e251c4e00d470d8e171e723cc481d9097215a41047d0820f0426253425387f120ae429426384ff1d6e253c45890690d66427483e9065211a41443058eab209e3caa7d0cf391c3200bc01a8033006241dc70b8e1b1c4a25444a788b12076425c7d08f88a12f253c45887d50d661bc4394863b212e3cbc75b84d309fd42767fc86b10de13e8670c8e171c36389c856802f0062253c81589572082129c79c80351c4a00cc83b895120761f547078e0d1c0a380c82481e50ae607244a98f7f091204e400c808f098e1ac47d084ff20a21444305505b93760f5282fc33b079d41463788729207e40ba827c6911dce21b281dc94f20f240ec107894ca05740ac7988f391c32385c70d802f006a389c7128033006241dc4a8904f094e253c828902b1c4a386470b907720be413a828d05111621acc07982130faa1bc482d909d0dfe22847bb848312a54276359894f1162415c38088a11eee120c4a95099a0fa4194436502b9e623ce470c8e171c3600bc01a8e271c4a00c483b8951209e253c81582132076254410984a7129e403c84c909d21114266824900f0ae642b40f285d712a6247424184890c0a3fec307909910cd40ae70c8e171c4a41dc82787f120554226458881d211142663458f2ea13b2544109906d201e1f544a7863b213a3adc287850d20661a443458f2f21321f5484e850f098a162c7958ead212542664588ed4a05700c44a78033205622c40178e191c2e386c01a8e271c4a41dc4a8904f094e426482b87d50d661bc43828701206e427c8578e651ff2428476550ad92a2082c82481cb03c940ae0178f391c32385c70d80351c4e3894019803120ee254482784a721321f5481590ad04162542856d0ad213e42bc823857303360e841d1856f20fd) (ReplayFast.packedGroup 6 0x49967de8c889f0b30047c2526398063e12930cbdb17d9497e5ec8beca4bb2f6c5f7525b97622f128a8d151174149668a88b9e9f672bdc7e54fc19f823ecc5674fc195962b8a7edcddb1fb53efe6ec8fda9f93376c6ef4fd19bb2377a92bd25717113d8e92b8b86a2a3495c8a88b8a9f9b3f345b75257a4ae3d8c7e88fc91f7e3f0459b52579f9a2dca92acfcd16e13f6e6ee8fdaa0b3373c82c51439b7e450a929cdbd228546266dd9188a4a336e48c450899b2e4222927cd952111453e6c9914ea49b36448a74fab9b1e3eaa925cd8d1f55451e9248d4a9eaf34a47ab4fad9a4e3eb2815cd252056451c699502ba0563502924d2472492347c8a38d2ea49340ac69e52479a12491667a924399be4906665923f997648f66529171991e3e1e8a48c7a9f7b31347de4fc598963f127e3cc491f8d452e6228fcea2933f4c8a4914b18863e1c629514ba29631828a4d14918dd3e166098f849fb330447ec4fd7981e3f5a8a6cc0b1fa93f4e91d8fd3229a30248b88c18a29b4534613523b97e648e65f09237979648d65db9233974e48c65c88fbb96fa3f0e7aa8b689f972c3489b4f55a28a3d547e58fc3165e2c2c7dd4f559eaa2d6a8a2caf51f5f2b2c56f4fb194be3ec28a0ca5d1f613f6e7ed91411f5e379a8a0d1411bdd3f6e7ed91451f5e37928a2d1411bd942268448dab228a3682844d0891b69453e8a78da9228a367a8a7d0891b653eae7d58da7228a36727d5d0891b613d5e7ab91471a6d3d5e8158d449f5b3eb48a38d349f5b40ac6a14f539ea6451c6984f53a05634fa7decfbd1ea63e1c62d4f53a29631a27ded14918ed3f167e28fbd1f0e31627ded14b18cd3f168a48c749f8f3f1c7e28f8718ad3f168a58c649f8f45246394fcf9f9e3f1c7c38c549f8f452c6314fcfa29231c27c2cf851f9e45c46104fcfa29a30ba7eccfd91f9e45c460f4fcfa29a30b27ebcfd71f9e45c460e4fcfa29a30aa7eacfd51f9e45c460d4fcfa29a30a27e6cfcd1f9e3efc5998fc69f9b3d545af5137a26e3f347e28fbd166144de7aa8b5c9f633ec489b8f531f5a3d5c7d5914ea23f15ac4a951138ffa0cc44a6511d8c1a1844309860f223a1a2c79784530e3e444c88f522f9e6a0584098811aa45b3cdc36086910cdd48ae0ad9158a45317d42f88866a1973d2449c50279162409a893cf37224d443679984c1221941464ab83e320a142064ab829307c642044d483d6a21f3cc488750939e6a424a866c87510ee433486550a39e6601dc14a80729e2f3cdc78b50959e6642127a5cf4b21293dd61248f749ecb3bdc77d8f652145489e27285c51f154896171898105b9488e27f89d90a0948863df89e50f8d487e0f389a103d548764a985ed13b617aa90dc95707ae26a41e84eb19d62253290ccf3b0141485e1ea8956a42b0f344ab521387ae255a908c5e912a5483e2f38952a41b17b44a9520b9e821992904c2bb12a9481e79b866e9e8b3d1446e4f479e8e24d2902cf3f0d59480e7a48404a4033cec25f51ff8efa25528fec77912a940263f79008a3f73cdc11451f9a076252c25451f78ef625528facf3908e147ce79a811aa3e30ae44aa51ef857a25528f6c2bf12a947ae1618954a3d33d0c19c51e7858225528f2cf3d0b11478e7998072a3c33cc401651df833625428eecf45075d476e0cb8950a3b3061c4a751d78302253a8eac17d129d474e0c1894ea3a306144a751cf9e6a155a8e6cf41043d472e2d0894ea393169c4a751c78b46253a8e2cf491271470e4778956a38323cc4ab51bf9e9624fa8dec8eb12ad46ee2f28952a37323d44ab51b791e2255a8dac8ed12ad46ce07c894ca36303dc4a651af879e255a8d6c525129946ae799847ca35314a44a651a78a3e25328d2c5271299468e290894ca343148c4a6519f9e96101a7b2ca050de5454e45d90eb1091461e021844d129d3efe7df918716223dc45838b09162614cc4a68af315ee2b848a98ac701822b227b0cac709c62b228c3d1871ec22bcc5788f651ec22bc48c3919f22a62b8c5658fb1226e3d4c7d68f57229e3eac52e897714bd3d9656e8ae11eca454a8cfcac701562b22848ccf1212233ca8cec17f129d466e3e884d31f354666134826f1e51465e31b848f0a0146563de8a050f85464e4a8812f034241228c8c33f1e51463e07e894ca31b1e843d38962a317227c5038896a29f453c5384f619ec22bea8a1d1431b8d46268a18dc4a30f3d8457e4f539ea62a7289bd137155946164a9848d2307254c30885e8a303368c4648da4a2ff32841408ca2a2fb2f7430a8bdea2f7254c30785630bd945e64a9860f0bda3b34304517799e21e5467951758faa42dc3df86bd1e5545ce7be8f2ca2e3305c8ad8c14a2df2fa45ee89ab17bd45b66508731194545ae81d80850c0145a679b8291224d438687084571299459e4a9895711e217d42f451259ff244947975165817e0fec0f85163833a25428b0c8fb11f2258a8afc3a102a20dea8aec58d0b263caa8adc2170cbe25328acc1f703cd455e0fb81e722ab071c0e28f289edb129428f4fb99d363a8c3764f6b8b2a165c7954f6f9e6210d27adc6b311561bda7b4c9530bda27ac2f44f6792a623fc7b9c5610bc9395671f8e551e513ed62b7860f0c093ede3ab87531e553d3e4a68f89130204027aec2e905ca25827afcca10512328a7acc7c1141a))) (q (q (ReplayFast.packedGroup 6 0x46ec76b9210a7bb00ec8f053db9d463a7c27d53d98d223caa9bdc07b26f54f5e77888669f5f3ebc09d53d58a6e14d44b153d383ee056c0f453d188a625449e7c20f12994dbe7fc936f1e5d4f367fc8f2f0cfa1bda8e1c80d23854f2e48e9310a71b4e3437b53c985063cb29e3c37d12c14dde1059376a78b19cc90353c39ada35fa9e0cb8d036a2e3a9dfc9530c22123489b53bd87ce480a9ddccd12773339467d513792a6483c4f39210a13f3fe4890909e9ee3127c3004fc19f823dc489b53b780f24aaa9c4c1f72712254a9dacb8d0b5e2e3a9d9c94f029a4eb2838c95500f20bac83853b1971a06a45c753af99e20bcc67953ad929e3cb4955803d26154eae4a785630b5e47229d4cd5d1ad94e9e4a6808723614e965da8bbca747083c0f453a190524e7a863ccf1218e33ca75dcecb1d7643429cfc675240d4e7613682671e514e6e0dd81bd1e514e6610381e8a72f114c38f539583ee05340f45393987e1a0c620539183f607d44b0538fa2260c9c7ff845312994dfe306937ea71b274c37a538b8ace21ec42353118c1e4c427adc6811eb54e262b4894ea70f07dc4a781fd222a254a9c2d1fb22a93b6676c9116a7034e044a653839e6245529c0c20f23614dfe3098962a6fb33a467f537b80ea478a9bcc20f26ef05940f252b980b24ae29bace9b1d26468a9b9c20d20994dc67fc8f2f0d121c929b7c67d0de53a768e38e9d23914db66b88d82a6d71a5c4638724a6d3493c926905924a23f448558fbea6cf07dc86153658d1e19dc40a9206a6c7184479753618c2248029afc21112c14d76136826722a94d6e5de8bd0a6b316dc8e553578de227ec3795355890e46aa9a9c6110c0d4d467fc8f2f0cfa3d6a9a7c611093a181a9a6cf3722a94d2e22286f126463a8c4eb8502a693120c8d5534790923b64428534583ca267c0f550ed888e1bc475290eca68710ec7b753419dbe3b4c304533f91564cf6340933b8dde3a7c37b5339888a14b428153379156202c98f5335929a14ac24d91aca6670e1c8af533192aa1a0448590d0a65f112445d86eea65b12848d5532b87320dea994c7dd08924c9e247864309f94c960fa820520254c8e7518e9f09fd3ae68dd8eb9222d4c8629584890a014c7e96392e4a6074c0c16c531d815e02cc794531b8f9a1f648435319919e0e8438d5317918222944505315909e4b1c74d8ea123954c4e0e181c125394c462b78608a61f06fc965530da076020c8d352c387c64b0a985c94f23ae265c8ec530992aa08e417391eaa5333fe430c9298a60f10fc7b7530582ae3ca2981d03b010e469a980c32701520c0297fc58f0b163caa97ed1fb224e092438d52fb88823dba97cc14b23e54bde79e9010a5eb2554243890b20154bce26f86370a5612243ea8500a5e33ad475e91aca5df242c340884aa5db162c849500b92aa1a0480552eb891614ac28052e9919e0e8497350a78ade429a973cf2f1ff21a2c39252e590a2213c33e92e38ace3cba970c84f1dee212296fc7cb0fa6421a96ed1211ff24b6e2b3920ea5b3203c4088f2aa5af19dc90352d58b2218c2760c955091a484476091f6a5a7126430892d18c1627b430352cf8cea48b295fc80f257d4b3687583e3236d4b2e05a92a2a59306ac0d89010a58f21e4962c87b1e5d426e4a8909b20194b0e87591b4a583164445688a2a57f19e49165191867a464295ec955255e4aac03c9070a57708c48fd52b9806e02cc0a791e0a56f048c8e852b592ae0fb490a92b38386070479452b1846a47ea957c1a1034a4042956c13123e547568ea899d23394aae0d081a51e594aa605f832706014a9e1a192a587c60f62951c20b03ee05340f852a192ae23f440991b4a53f00e40b491e0a53b09c41398f28a537206440d8f2aa53340f430b8ff8a52f206494ac68f240d4a4e67f8d01214a33946638cd0a01725543e790d09e931f4c7a4864520153eae6be8faaa52335646b7528f9ab235aa7a9cd4d1a423d4a946ccf71a153de66668ce6a00b33346704fbb994e32f2919d149192148e663e8c90a29731f464b514da29a452a91dcbe317e93f565f18bfa9fa748c45e64fcf97722f3291bcbb917a53f0e7e18ba89eab3d545c2523f96d62e12924cf5516fd491e5b58b7ea28f451c92392491a9d451e8a38d5aa48f49147a992471a45491692192451a19490e920924319f1490691e924119c548f691e923f199d48f68b8923d197d45c67c3917119513e1e8a48f87192545268a492371f9e3f4c6235149a29231fa91bd2371faa48ec6065237a46e48e45fb5237a46a48dc5f25235a46248d45e75231a46248cc5dd52319f8648c45d54fc39f863eec5ca4f418c7a3d0480285b31ff2186c3324fc39eaa3f0c5c04fdd9e6638247ee8f789eab3f2c7aa8b6ca51738147018f3100ae406c01652898c7a3d0480250858ece120c79985cb0942421281bcf351036176481b5287925612aa942c21d02554a0e10e8060a2870ccc11f4faf866601228a2c401026d3ece1ff81269f833f047d951379f822bdc89b9145161d3f2e7e08fcb1f5e2be2844d0892285494e8449252a49f493c92952819aee362293fcd751b1149f66bb8d86a4f735d46c352799aaa359a93bcd551ac949d668b8f56a4e733b4682527199de340a937cced1a0549b66628cdaa4d732746595269993e32ca933cc9f1969) (ReplayFast.packedGroup 6 0x1b2c3de4f97918e3e5aa8dc4cd090616f4a8d552d8ad222b4424552b93e243eaa94cbc922fa2f445f35457929e1124a2b55278fe22532a5ec4d5297954963e389e10f794ffe48093feaa474ffc4aa552191fe2142a8fc9530c8645eaa8ec75f0ec63caaa8dc763094646aaa8cc16f1c06099401c950ca78f0e0c9e3516f97d645bc5e48bd0aa2f0a4c1f690ceaa2b07b44c481e4aa274b1c4375511848e0a44958550f81764782a27c755289d543679490df23c1542e3aa95098fa21efaa3acbdd28ea2f7aa83c94f03ee475a89fd13f0f7952ce7fd94b2aa0b020c8f15503814602947945501a90e3582a7fc08729c553f61d08f80a9f718e445c91c4a9f326c48f654f789163cba98dc6510cb24c6aa7ac4e709ca3caaa79c95504725382a78d1b1130e46caa77c7d70f9e47b2a76c635237553ae2e8891f11ed53a634c9224a9cf1b04903868f0d264892a72cf4d23dd538e16f89b505b953864aa91eb12fa47baa6fc2391e59537632b8600a9b71f5c3df54d9810e0b7aa6bc5631e5d535631b848f09f9532e4a7838d2995534e2e3890111ed534642589e910a1533e2e8891d11ed53363d592c71e720bc479654cb80824672a64cfeb1e9d531e34a9206a98b23fc47b513f8d8e44faa61c819297553064a891df12f2458aa5fc4d3297b1f543df54bb8d6e4b5aa5cc8b11145387e70f8f4ea83722ac972529b9e564a6ca0d54b78fae1f3c9045031889240c2a5ac80d2967246c47b4f178d0a3c5aa58d11f23a552be04391b29f133e2471891b0a94b52947be8e591e5952b68b68caaa9531bdc99d94a8a9571a0445586f7267e52a677c8f2ea65b136499654a7923a46f2a52c94d020a01f48c7532b86fa4caaa51c957037e3f9aa50c28f016a0c94a0e50e78a56439aa4fd19d1c92475aa4ec94d234227748d2549b8d6252663ea87c0a92f04240858960a92b253c2b488ad238d50fe362943ea9270214851505f92ae0f8c82f549189921402a47c03b02b24672a46c45525f5451e33b9152a3e325548f889b9241150fe3f884df0f794da63eb911305ea1f1a9fec95527fa47f27e6d14116f625444a78b6727623f345c18b96a30346049b4543da87a50fc8a08fb12726451c6b55275a87a49d27a9d43f287a3d4a7d5d1811f55492e8c0924aa05750f48155255a28249528a6d393229945268a093931f62452464b4fc7a7263f1a7e2d3931f8949969c992649ec745047b1548ba2823f327aacfb122823d5292bd14124ad48f67d89393228248f46704f87a2824e4c7d88f86a4673ec48a0939324653f4e8a08fb11fa548d68a08fb1246949067d89393228249028b8cfb122824e4c8b88cbca4933ec48a092489f8745047d88fc29f9745047d88fca9f8345047d88fc0a46345047d8923117a5496e92c925aa49f46049275089a3024222929d18124a5453e8c0914ea49b46049265279a87e49e293bd43f24ed3eb6a1e8fac9eaf50f468c8f56a91350fc6a85487a87e354aa42c7e12389520e26c876b0f7952060af81631e5151fe0f6899103dd51f64aa8f2b28d219d4868547b82da05bc7945479929e0e548ce8041008a40e2a3bc8a51152258aa3ac6250c423cbaa39c9530b7251c63088f68a8df3cbc963868b10d951b64a781f702b646729cfc691273d51ae8fe89fb23ed51a63ad875d1e55470e48e88fd2385519e8ed89a320914ffe3e893fea8cb09741318f28a8c7255c2e8891f237951865848533160d4eee4aa8cc9214a4eeaa2fd2c7101a42baa2ec16528b7082c0f65459929e10f4a2bc643238d51567d8914116f63f0aa29c7d109a21efaa28c7eb0f91513e3e787bea89b113c21c8f6ea897180c4f88600a893231c433869128913dc632b85cf1ee15126a248f6b112d512635786b51e55511e2e089529e2b184424c86049e1b3c3478a886ea88b1acc44e515187420e9c35d943b91562282a21c63512a549668a0925928862de4a20943b22a1510e7b19150a8834ec45b2543f9a8e208c6a451419656447c5964fb19f62112c8a0543d9a3a1f8c68d543b9f9a495aa1cc4d9093e46aaa1bc0a7041e4e52a0ac0a702b25052a1ac957123a20747fe543383fa4e248dd543191ce2394433542f82b25042a16c04f20ee4782a15c3130636258295bc1a1256d50a618e8300a84f1f5c1859220a6cf029c9b35309a0e24c247965425a076129416e5423923a207447b542185ce48929ebd3d710dd507e02a87f1129950761858300a83719dc4245419816e02d43df541789b2137479550179e56411c2b89016a82b015ca085413902623daa08c03723c1503e74b8ea1234550368d68e95234d4b9679792e50cfa3bec37b540b9e9a123c8f354098a5a111499c940793ae13fa9a9c49926a5501624f9348a80714bc2988962a8031cfc45386f6a7ff123c86853fd93b23b2a9fdc81d118e247434588711df61c929fcd3eb13ae4b6a874c94d1e5e114c87453f7929a14ac24c91aca7eb41dc02691e0a71f0c948898ff9271e4b9a9f9c9531cfe3a0c2b392e51dbe445a9f8c6f50dee112c459919ca7df127c84a53ed8c86112481c52db92a6183c96d53eb92a6183c2b39116a7d31a5c43953e7917e3c4c43853e58c7e192481e53e3929e1124458915d1da9432e45790ca9de71bc477986eea7c3112c22491e102b2253a9efc64b0c8607a40a6894e9daf)) (q (ReplayFast.packedGroup 6 0x3ec49218d109faf586c7eb4f53ac363d4a8a6d61b22993f66b0d8fd8a4c7586c9314f85ac363e127c3d61b1f0d48ceb0d9232a2e3586c8b8566da1c21c82a9ac4c72a6959ae26387d50f9159a62b390e6accf0a44b32c24323f5598e18c8954acc32074b2fc8c7114159768c8838506f5596e90891bb09f63a5481f565985be0b7488986990e49595e10581e4acab02f4b29c05523c14ede8f591ed046e4edab28c03d0372541ab13c7d52166589c3df564f87c2480ab1ec3f92c79593614b875912a9592e183828f06014f8602c93e0ac9340a479a95c2ac8f3ffc9e892e6ac8b1f7422484fca033255c3aa9018ac87255c3b091bca8db253c020946ca74b131431b8630a2df2fa48b7917d274959064a6805b1e9d58fe7fc9125088e4d5ab1ed45d13124ddab1dcb8d0b6e2e3ab1ccca10e76328a76ece9d1dba4722b1bc867142a21a2b1ac7cf0d621f1a9e4d0c91afd3d7e6508ca31ebe4f22b19c94d2b8e4972b18cf4d241d53dea7b89549fe3571c8ad81eca9ef53dc7f8562fab8e46eaaf1c9550f22578ab16d03b0c0958ae9bc894ca13b1fac84e56298b92172c79550d999424364651562789a23ddab12c6bb289d588e2df9422ac43255caf291bcac3f577c4e792eaa373255c40991b8ac3b255c90b895321d60f8ca91561b980e571c6025257a4ae2dec5c15619997232dc14b875912a9585e4a988ff23754c1e2679306ac2b254c2e38901091e447c31b91ba9f1713347c556138ad21a04b08c847142a2122a6dc30b29b5583e252940cac1b0c04187830512c1582e35e9342ac13212c4fe884eac0f25440a88f80ac0b135c26d8f2aac07069c0d18960ac0312148d555ff914227bc44b55fd87fa05940f84f7d929a0c9c7be55fba2aa4a9c8f955f996ce48fc4a78b9717324ec45bc9246aa133edca8455f78526550ca848954abeb248c8df55f3923a16fc47f9412abe34614af7ced71e5d57b64948866abd71844307938eabd3456c1058606a5ab195c26292d4abcf3dac32b84c50c6145de67d8cfd22ee337480250678f2e419aaf2c2970eaa2552af1c67f27f9443e73a910eabc319dc997557d9f8e55f2aefc48b0a56140aaeecd7f229d46e63aa91b8abb706b40d99010a21f4574887525d83ce26340f651b991fa46e2930d26124ba2f745ef8bd513562f22aecc3f921ba4852aebd2a707c6486aaead4bd03c9574e47f8848a32b0a5c1479194aba31f3c3aa87c8ab9f1b3444c527992a623fc75c4fc789fe3adc27e4f1990923c6442651b992ae46d44fb91b8a90f25345788f611f814bde7518e9923494a669698fff1ff24a642b7860910c621848194f8da63e4b1c87589eb121621347c686831e5e4bdc8f55173929a3e441938e5922e54c0e1f69302a5bb4b744a95275a4ea521a7abcf57290d49de7ab92769faf3f5c7e34f639ec62e6a92bd2571739521ea4392789f7b521c6b15245a05633dc6884f539ea64e4c7d8914124893f167e293931f7a322aae6cfc5190d52267e28c84a05740aca444fad9a2a3eb2abfc0c32afd572e06084c91299572606084e31299571e3258952ab8b0304270894caaf739fcabd55499cf25522ae1d1991e524644a8851c3868e470a760cec112a53b9e7738691209e27b443855c1864a444c19695ab129956fe3aa94d2ab271f74ac955bd818a52f295bd2b7129d4e7e357939ea71307dc0fe9389238d56ee8e18956a7f34fe44a953df8c6e4f7a9d0c6b927414d9635c9364ab731314329852f23414c3e1fd930ea52f1d9494b52cf8ea64b3aadbc5c712a54a7e132929e9fbb380c7ee50179cf6405aa08c05528214cb63b1932ca9871da4a6155b5867a0a4411a9126a8d751ac4aa5467a8ce2542a17c0b1285d56ce2de8481092a46aaad8c5c30aba162c8e752bf8ea64afaad7d4471ea218bc0f2523fa4aa48faad6d15b0cae404aad5c7d1098e1f0aad4c6790f01569e84390cd0c7e1402ad2c6cd0d963caaad1c91b2371385e4a68e17131a46caad0c8b11de5567e34088ab0ddd567648091b6ab37247c8db55998b8e46d2acbce9b1e5d56564ab90dd235d564e247958cab23111437a558fa1ba47eaac6c68112161e0289ec953091e190c89e558b9a263eb2ac4c823103a46baac3c1632b0b01648f055839d26140aac0c8b108921bbaabfc0c51e5155f67798f2eaaf74b1c2b3884aaaf3253c21e9494aaef15848e7557590f21a34435557392ae0fec8795095890a4252ab8c909238955be80b8f2aa54f0d041a18f28a54b4a9495383411e5154ae4a9952b237550ce4a986470ad254aca19556d886e3dbaab5c3290601405e73b8e730b76405aab4c0b901763ca2ab3c94d231e25e470b5565a4ea49daa08c0a5029e50427d2c6831f49558e40588c72581558667d955fa912343c815555d971a06dc5c7555b8a02273c28155598cae18c2aabd113231d3b7676e8f2eaaab2c24583811328c22532aa9c6831099554636287f10f7954f6aa18f9b0f9e54f2aa7c6c52a49553665087311945552e38b8c8caa9343bc33c9206aa8f32844db8ca2aa8b0a141438960a51b4a347a955438eb20a4c4aa554192c20e740d3900caa7f1b2c7b5553d8526255285cc6bd217154ee02d8950a42f255c8d789bd242d54e64a8816529f954de4a687f1234d54d63f895338fa21f22a98c6b311662282a97d51d1e56) (ReplayFast.packedGroup 6 0x1d4c3ab8f61017e253405a95cb087e115427e92fd2b8e55fc8a681ec9ec33cac8238f350ae23d8479457158d6659d2a1ed159268a079cae3952b12a2459e0f395c726f206344a693ed2072434e22594b0ad4f07cc10281ec9ec3219c78ec69923f54536090819123e5560e2de93eea12f507c02a90970f893c4e33c9522a0ff07cc10281e89e471d243f587c4a73307cc9cc5205a14a331a8b8c37306de47ec34c86c50fa2254c24788c722e21fbc3f292050c9218fc791937f0c22183c81f907f1e263cbc3908e952b0545c636287d10f8140fe34c886d13da3dd2902c9531ed246ec27e85010c1a184430789090ee21dbc74d8f2f1dc241fc9024ee18c22183c9bf87351e5d3c8e4a9848f1216483a815c5f90bee219ab5dc95706de0d9c1b98365138a0a948fd921b1252202c7ba50cb9fc2449a9e4cd691ada4f22928d251215556ae3a487ed2b555c06269970112a624043ee86372196589424785c706e60dc43aa86bb0f923da48dd91132d7640ac31881d503ee3c8c77096c3207e45c4780867b229a3c744b1964b28015aeeb8087550fba1aec3e4961512a618dc2e39625091e24041b3837306ea0dc4b5d8f612e0258544a989010b8e18dc24786bb2d761f741b38375118e5a9c458881d11453d867b0863122265c2c05a80e321a60c041e591669ec3467445884491de64d5c7b08506a303123c994970b233940ae3aa89011126533a7b0cea32d7d5aee3ee836706ea223c2c8919d2d4e112c77993570a0e1cbcb5f56a7a33a532cb535619ac325aec7b0902a9ea758647b096bb1ea55156b5d8f6128a95b1eb639180ac3758647b096bb2c3650f27ddd6191f754526b5d8f612c364522936d61924d9389eb0c8e269eab3d847aa523dac323d84b5d961b247948ce7b096bb24653f4e7b096bb1fa548d67b096bb24694906b0c96bb1ec2586c92052499ec249227e1cf612d763f0a7e0cf611f814286b5d90a0a4635aec7b09230a4b75aec92d5259ad7649645d88bc6a0b35b1c82c50abad8e42aab89d61919815c46b5d8baeae1f5aec5d6570dac32330ab77cf6b11455c06b8096eeae171f7422584fcacef1f74998570187362542b76c6c52dd95bbe2698953091e255cb7785b90c6e3da4b809676ae0b1a2cb8292e6ae13225431856778c22183c3ac836f06e216e4247863706e60dd446387d10eae1d4c3628f6b2dd6456c32b85f50be225344a891212dfe13f4283941103ee029c08681f11e9e4554870967723f55c1e74d84fcae0b275439057038a1a143c38d570186ce0dbc1b8837322be2542b7ed0470ae2219aa02c7f726ab115438d56efadde254c31b848f0b723da4269837106de255c8cd82a12df64d542dc8637280a195c7b58630a6ab466c4a683270d661854308860f0b72123c31b837306e2231c9aa87dd0d661f244a691210c261834308860f0b7218dc8cd88c71126223c7b5957112a2580485f903b0bee17e478680bf27ae219cab38f2f0e1e5bf29aac63122b617cc2fa85f12cea4aa44a89355073e5bfc80f960d03ee036c0d191ccadff111421f8f2f208e4f5ab7ec547088a47d2b7dc95707b60fa49095003924e202c34b8870a1ff43fc801903cadf3012c8f056f792ae484c4d391aeacb7596c39056f5898a439c28356f39dea5afa81fcef5207d4d8e3079362a51700ec94556f1824247cab77c81f273d5bb63e884d328a15bae2698630add3253426287f7266a43a28b8c6370fa2134c81f4f87ad7658647b08f871f76551c8b856e7a0222552b72c5612ba55b8e9649162adc31fc4b6fc6c50f814d0e2279342adbb3f3c7eacfd51fad58d63f89634adaf253c02096d6adb71fc43628f58adb322cc44c559992ae23fcacc56d7929e0484b6ac39523395b4e456889eada359343aa91e6ad9f22ac4098898acbb3fb4b2e56cd8656467ab65ce4123b15b264ab87552b39551eaa38c8cad8f37244948dcaad8b5afcb6155db92ae20748e052c9a592576c7ae56c38a0227442824ed99dbe3b627dccfb91d46281c37a503f8bc2465c27e8e9b207d5b060a98950ad7f46ec81f9210a55b048495656bd92aa19ecb4856bb9746511c5d256b992ae0f8c14c91aead6f255c15083ed2d0d5ad64ab83f70532417ab59d1a109ee3dbab43c9572d0e4852b58c11523655abea808d70ad5b1b043638f2aad573a1474092c6ad5321e4428530582ba4c128a6c7d10f0148ee91d914cad4f011427e528da00a4a32a68c87929a15a963458720ad470b844c282e2ad43083405f9344ad3f08340ad81f7014e0fe40f8569da556048c8e9569ba23e212ab4ccf2b2a3a481a7e5cfcb1ec32b1c5648f6101822532856c3ed21595a5e7db9220ad2b1fc43935693a9123262b48c9550fba123c87e568f87c60cec82f89a724255a3635c86bf1e555a2e794808505b15a264558850ad0f270487956858b8617147955683a1be48aa8fec95521fa28348fe4fcb9f963f04a308af2ad03255c1fc94472a86417c4aa89530b763edab3fc4a50f1d59f6ae3862724b959ee36986d509f9473e2ca91ceacf3140c280955b008a571c8ce56778d321c82b3ad5c90faa52f43e480bf2a4d59ce7eb8be717f159c6a0b9550acdf0b644dc82daa4874eecaaf4fb1a23e46729ffd3ff12a957be8c195eea727438402b8720a283482471b91eaa057586c81591412726)))) (q (q (q (ReplayFast.packedGroup 6 0x3d14ae3904127be430c0c6894d23a21fc488f8fe521d13d16463837106e60d9c1b7961d2672255c950913d06ea254c48591671016123c8dd9183223e15a4886946d2e425b0c8aa91fb207e4b1c74d91058fa213f2886c90b0fba1acc87ad33f266d5c8601d93dd031e474ab00c4a32c0144f69508953091e242c31b918310163da446387d10d8a4afc89e92e911561a0489084450df144f631b85f50bf218c47c58f6aa5434a844a852958cf24a52950c95312160d9c1ba8371288e4ce42dc916792a6123c8ac934503ce571ca9587dd22cd59de2479676ae47112cb8fc7dd0d021bba99cd3392e3e5c8caf282a125415c8eb8f82a112ad5c6e2b9911f23e55c7eb8f971b12a15c7e05f894cae374ce4b8d881312a6572c1b7836706e60dd41b888c7017e0314b8f97232b8e18fc324913d123a5c848aa90f4ae43254c247890b25b6204c48e8e1721ce3cdc8fd8699207e219cb90949d21d2440c28b910ca27b44f44a9890b091e51740f6915b031a247496d92d323a2385c974911f21ce43a4229910523525c847a25723816a58744a9890b091e572cb61852d0a564cdab8fc36706ea02d4b8d8953091e4ce4ae581d50c6e585c88f9180ae37255c99c89512e365c7ab90c7fb0fd2421ab8fc36706de0dd41b8880b12a6242c24795cb118e4854494914d1c2e02d405f894d21ce5b0cae386370c7e192432181ed22b6063487491d113aa1fec3f4911f2352421c9078f458bee21baaf5c8ab0d66228a8dfc7f9237d5bb63a496ec9ec31f747fc8f5a9c2f3a0474292e8a1d34fdc8745719a17e1f22b5dcf3b2555453673f8e8325d14fbe24293ee9c371a048685097ab8e07b2b54c67f2d514ce699c8755017e54d44a64ef19de25c5a99cd44706de0dc499c90eb242d4ce64a9848f0fa24ce2b2dce851d06439c8d489d527ed5a063488720aadb11447b5956d1e554ba69638871215e1a2c2b78f2ea673587405f894d016a572c40588ab0d024ce4424931f0bb64c82b7fc9271f2d44962b790aea6af4d5c2229124acdb3cec79755358d8a54d272fc6490c7e258aa1ed55b0a064cc6225919cac3b254cb0e89010eaa588a881c5712206442c79590e72df31154a4e5705ae0a3cbaa3ec5c90b9651f283bd0772df158764ab87dd2c3a1d644a9848f05264cc272ed2d31e5d5c069198fbaac3b25441b8836f2df658744ab97011cba254c2479447287a1aec3ee8375118e0e6c1cf83a120fe397c4a6820f21864d9c9ef81f91e3a3da44b086110c1e4484191966d099a411c96796ff0f664ba4b408ffeadff0dbc1b9837112ae254c4a6820f27be3c7446386bb07420c8cb3684cd1e5615c482391210c1e1844a2396ff12ae249c494912320a23bd4a3595ef05de1114a74965aadff5bf49eb96ff0d324d8c27d91fb0a8e455484b8e1aad03111474a84faacdb44844a684fd2d86111408b93631c361a2cb364e5f898e5b6ab0ec95112a6242ca1e86bb297a58741b9836f12ae39740e2943d1cbe5a044a6956923f61a641218f3712a6572c053932906e25bec0e8848f0fba0d9c1ba88c70eae5bf421f8503229a447c8e896bb07be0e7c0d1894d073625841918117031e5c6470b514d887e0dcc1b791fb0d32254c24794470d761f74463920f22e2448444687210df2114433d9362adfb5bf4795561da87a255c72e81c506e6397cb40894d2ad20dbc8fd869912a6572c053932903a2123ca2386bb0fba0d9c1ba8371118e24a448a91232c3a192431f914d0e421c9485f88a71ec257ac21f84511d1e1be4451867b10aa4d8c7a2920f0352447c8e855eb8eae3cdca2388c71e56411c4518ec522e13d8635d94bcac3b254c247952b223e4602b40d5cb2db5397e1b7836706e60dc48af89509cbb5c043ee836f06ce0dd41b891af21d6254c2478e5d06de0dc48d78953091e43ac90a905f2e0250f43ee8375118e572c4948e5f2b96123c3ee836f06ea0dc42dd85bd2d0210fcb6d961c9cbf5b6c4a6925d014e571c8c184fd1ed23b5c222843f26c63bd43ab8e5f1f6d39768ac934503ce571ca95916712a13c76268843f09f9397e2b896feae3301f495556479ff2591ab0ec94d014e59f427e5681ad023cac33a961ca87b255c150895106e20dbc1ba837306ce5c04a1e944712ae06fcb8d97192df61acc4a9848f118e0e6c1cf907f1cbe5bec35989571e3a5bec4ab89271252486c1ef8961063a50a472e82e30d323d8278ec7f112a6123c3ee84c71e3a254c17a95eb063a3da44b095c72e3d3c76b0694091e3a571cad692d326224b9a78ec95328123da4990860f25cd397e4a692a9064e083c86193df03f23da44b091211cbe386c87080550e423c748aa571f87be480ab8ec81f259d5c661b7836706e60dc48af8950ae37254c24781bf038a511c3ee836f06ce0dcc1ba88c72b96074405a80bf2afe4ca44a691fb224e1a644a886b304865c5c8908f69229a5c6c88f920f120a4f9432e9718ae375c5c8e8919d2556112c79d85031ff25c0c9885719a622427ab8bc72113aa1c927b0c6b312a6123c3f890330e4a11548908f691ec21d5c7db90470ae2219c8a6c923122a4f927b0c6b32a695c5648593f8a87b255c150836f06e21f74b80836706ea46bc8758953091e50f4b80836f06e248544a980bf129a1f74247895106e61accb8a8929018a030c1ba88c70fe2) (ReplayFast.packedGroup 6 0x5ec68e8897523a53f367e6970eabf357e4b875713995a5c4abd7d11f241d3b0695591d2adaf253c0fb81552dad3b5e8be8be6a8fb254c77a947d1dae3b02bd6c8af0c925212bd5d0e72216140aa43d4871f9650dc56e50ab9612045458351898d76204ca1d524ba112492c82c91891f9242ac7ed575b9cee5d6abd4c14d12a15dee8eb94b12ef54a2e05d928aa94b0b64a5286991e7a3fe439057a7841e07c2956c14b255943d648590f4af4b4d8c2fa85f127ad5e8e96993111e5d5e862b08852af3f27747da579d9e2a3cbabcdc929123a5a1abccc8c70d765d02b43c95705425a1abcbd4032d853e567ca894caf2b22acbc9c80b113d5e46485978fa616476488f8848af1b545480980b122a95e2e861925d038a55a2a78d4f112993bc63458ef110e15e262b9886ea9234d14ae39490af0f21e43458870a5c74b8c8805785843246c272ac95705425adc95a81c31ca95e0e4ab81bf07f65a1aa78c087043253c2a37ce871d023a14a3757819f7a35c27d4d0e11f515dfe8618950aefb4a9cb5c577bab8e54aa9e8d5c9099a13449e8573b8b765ceabbcc45329395dde4a985bd099a5dd6af78fe59fca13f2bb9c6992cdd5d86bb08f2cab2f13f4acb8500aee325445bd93b1246942865b3894f12a22dec9d890a0adab253c0fb96d4aedf437c8ac54ada95a5c4abb6c0b522b15dae64a975ea27b44f44a657698f9e1aec3df56d5929e0104b6a5767851e3d741714ef19df63bc2a0ac26d28295d9679e8f2caec72ff47ec4e65a1d2439c732568b972e5c3a7c8cf912d155d8603e82f305b55d662439758aebf32acb8955078082541a7cac2191f293e3e7c792c6a143491c850575da30e0104377575b899a5422bacc5bd28714d5e3ee9356aeaf3afc3c057558d6648128f2c56f10f6159c30791e4aea742845df4fa79cb20b6434c8fa6aea342847e750f7a02243dab2dc4992cb55d3e8c490aaae9b320c64a574b99565c4c6684e1b91fa386aa47d48f129d5d266b68cd11aba5d1e6729560a1ef0b8c16f824521ed3f5e5fc8fd6ae8b2b744a68af128c23f4aba1c24723f5460631b9180ae83202ca1d56c7901627b449188a928ee421c48a886ea6db49eca80936d2d8d44264059108a6af3fe49ab573f888a1bc2902c80b118e50ea960c813258145de6698ce522ee481467d573d89be1fc4b95573b8ae255dab9cc07d2acd4a7e02a80a5253d5cdeb028f2b08aa3dbab9ac81d0b2252e287fc55b0ada473a87cd0f921fd5cce4859336ae63158c90e50cba1963ca2b97c9012c455cb6150830d016a0c02b95c7cf0d761f22b94c909120a258a7ddc6811156242c4245233a4663e1c7dd917f18f1534e40e891b29a55c9e91c8fbaae4b19d4a635551816a029cae4955112994e16150830d255148a632291c4acf316ec2de8f2aabe319fc4295707a9e2253297ec6bb114550168719404ad1f255c14c968ea277254c485913a9d833b04797561bac3642ac7d59188adfb2474b7e5223888614b491153c58d0e4f12a5cc6b329714b562e892d4a08345348204ed5929e11244588ed4acfb02fc9bc4fe785423f9a8b8c68121f958062e79600a21b44344a791710c86254a8b8d10d129e254c2479720ac3b42fc3e256dba2b65452b90d72112a557de15095f6a0af202c960513da92e3d3ab90c90b22cf15a4a95510da21a23f43aa9167284544364ab910d2e421d5c3a9913d09a6131c268894d12a6123c48593d0a27b254489e910d12ae415c1b896db26f2430ca1b94472b8e587282bd7210ea61d5c82b5721a21a255c89e8953091e242c8cd9721098e1334268894d257e4f464a98f2b12a216ec2b0962f21855c8689e87d11f3559a6b34952aa6e7134c2639373129944364a8837106e60dbc89e910d12ae1d64ae587570ea65c844a9848f27a2415c05d880b014e1b14485836706ea231c8b8848f0fa2511c2dd967d1e3a3eda8b8d2db2c3a571c31f86490c8649748aa917123f6447c2b0903f048647447db887910ea21dc95590bf1e764bf42288f2eac3b5874405895312161f4446397072be2385e4f68e16a0af254c24787d12c3a3dac2dc86371ed218c42f89706a7a30dbc1b3837306e2457c4a85721a27a572cb6dd6db1299443689e87d12b963e6aaf8c953091e5b0c27e8e9b2be14ce63f887c4a27b44f43aa9338a083385c8745339a37225444a9848f2c3a4ce489e904106e20dd48b3910d11fa204c1b7836706e6231c9bc820f286e0f2c9ef891d0fa24614b9084fd25d23f9674d8500a21b23f440994cea08354d44a651678b7e254a89ec957054244f2950c48f1ee7242c7b9513d92a244f49508957267258741b7836706e60dd41b888c71016134c7558953091e242c9fc91672e42571c82093df2186456c0c68193129a47443f892d3223e44349078fe527ba3cbc8aa93d123f6415c34c902aae43231c4a9890b091e202c8c291bb221a447c2b485612e42455479b91fb221640fc4a6883925520c1c3dc9522a27b255c150913d12a15c1e405895312164fe4247836706ea231c8dd9183223e15a4886946f28da5c1cb3c4f45a2aa485289ed339227a58741b8895712a6242c24792a106de0d9c1b98375118e202c8b38f4522b64f7c8dd8f692306447c2b49229221a1a64b9093849e8b58741b3837506e2202c99c8957227a4a844a9890b27f2)) (q (ReplayFast.packedGroup 6 0x114c8d055918e5e5642babc48b2eae1402c4ece81088a5bd27ead2351fa95ce64a681052e715e164a680812f095ec6bd8894eb1373ca494e9654a1b331e486c5899892e46aa97ac9550eae4bd296bc69125ad625e4ab9029236961be4a984872e414f065c68b8f12a24f04c3754a792ae1744a5350b58faa1d8485a564392ae246cb215895a0225382c49d15d1145624616f91130e35623e0d2805321354ef61c993bcb11b1acc45983872cc161b68b0986cb117167c2ce86eeb1134dfc39f8f82b10f22ecc1a58858fba112427d5883890a59128fac5b723e95eee7f197baa7574eac8065239841e48e2c34d15b30d1620605291e0af9f195cbe7587fa1ce556a986d30d214560be14f982eb01b1d54c06587d9c4e49bac3dc4852ab53fce1868ff32ad5467e10d919eb0f304bc796521da76a58ec797535f840a4d7a76dc90b2c2547264a9856323923b6c90e55b18ae256c2c3bc48f227541ee963884f2d5241ea76ecedd109d61d64ab85c72031584e45d9612b09f255c2e38901309d61ce8d289e3234541a63ee844920d1566e4ab85d12b3561c60b283fd06f561be0d78f2cab3b255c2e3959cabf7047c09695fab0db3d1c4b1585782d2615ac35c27f0d621cc49c658698ae63e02c33c7170e226132c32c60313ea1812c31c56510f62132a26d44d1e5561863629562b0bf0fac4b04f8f90ea21dc7c756cd87d65b32c2ec90b300d616e15a82ad235d61661c6915e9edb195c7b6585782c23ca2c2ac3250601614e35996ef9156202cb7757fd97662ef4bfe8952b0a3137cb70584fa36e286c8da57ffaffe254ac26c87113da21b2bf5d4892fd5612eab68f2aaff739fc2b397fab093202c70b58478ea61d5c7b590c4b08b111429684feafeb133cbfa5843a80646b27edc7dd1fb5606e35885b93035610622284feabb7255c2e8891d2bb560fe707983ead23282cb48583f9c1a38449d6583d995e5c32ba2d745307748ec8be8952b0734434bcc4fd392a63f4c8be923aa72b02d49ca5507aa0e253ab17d30b296258bac1bc3f90eaa255ac1ac6810ddd60ce0ef80c52bb160c6ae381f7091e3c7275ac6011d6a1822c17c2672e854f4e05393d2b05b071c05c9344b05743ac9fc4fdb9e3a3eda86ccc8d22da5c9a75aceb527ad3b863998ee09ebf3d7c79d90d8a6831f7421f9068aa532ef4a9453578d664d5a9ebc86f27ae4d047975527814e549a82cd0591fb55bae31b96eaae57137cb955829a1c24c62c13d1552fdd57f613882ff22aa57f2c12c7d12671608ec0592c6b043572cae396c2a34f127c8d34fd5a2fa3f52c0fc6371ed13b2e34c878905c53aee75d94a91d95607634c82e0b0371fc432b92d3303141e626f9078b0333fe497384531ffd605e9bf91169f5b33ec7d657ef814e5fba755d57f1d55605687396c2b02722d443a8850a2ef45dc7d6556b815255aac08d5cd1931603e0ff964eaa0b0d1c86e8fe12a09432e86e90ca9e033c048d357df8fe657d2a75c8fd0d621a0494b94eb10365f7ac06c8fd2fc9602e24587930f01602649495ed0d32180481d82e0a9b30fb4a6c5527ab92549ac03cf2b25b260162b08848a673131c99c5803a1d623f490b5527aa4e1f12c00d15503ee07c2bffc48f0c6e54aabfed2371dad5fee2dc93630bdd51be47e94ce9f7f159c81a4fd19fa23efa70bce1728dd5fe69fc90e8af4f55a4bd357f7aa523f5abfac7dd087e5352bf9c2572ad54a864a985c30c6e4a82bf8c81525295fbe0fb814d2f4d5fb67e09246afd73264a3accaf2e21516e0a6945aa47345548b256398b724e92b89d75f2e2658e491c947524755fa663c926cafcf0a4c7ae82deafcb2034a6757e3924e1a5cb1b57e199d633fabefd4f52fb15f7649291bea4db452c8b6975ea9ef3a0c73e94f6ac03132cb004fc5923e504aab6c4cf1ce255b29dbc95506324edaafdce0b1c1257eab2dd65b12994b5631d92d4aeb739c4bad50ff9042170c87f55199c0e3814a8c5263a4c63f127c2cf851f89499693192649f933e149325059a0b23f227e8d0591fa15c36b86926cafb75c3466b5711ae1a33527b1cf632e21495e92b97109fb32ffc7ec570f97325c3a881d10312993996732894caefb5df44ab538587f64e12b3ac6b12ce95966a719658ab7b3cc481495bcabaf575c4ab55d9abb2255a70dce1b12a954d63aa9534ae6b231cb9a52958e964a529b9d5c926e55a7e0df969ea15b42b44ab5651aca2253a887ce71221d55ee741957aaa9339d4aa453bb90460d22ab8c6492ae15d663ab9758ae772044b9d55838906560ab3bd67712a93ee674d8fb8accf08b4b3353a18eb64e82adcd5b912994bb62e688110ae24bb27cfd0e11f3d3e8e88f8fa2a2ef45dc9dd528b82b24a2abddd0472f755f663e79450afaf3dacb46889aa9bb1294a6e50cda19a4b1c24596c2afab09048fd4f739ee6254abe9c5712dfd5ba64a686572dd155c63ef9570afa31b1444b57cf8b7218c2be6c7db28ed5f2e455868110915f2637a8a070dd95f1e2b885bb0c095f163f5936aa80b1a5ca0257c3899a134479557c19d1e3caabdfc3e3242d553e3f5954eae571fb4b9557bd89364802bddd68d2e4a3caabdcc7dd115e1924ab850b58d761fb485a56a187f65a82bdbc7ed282e1f0abdac10d1e9d492e926924aad4306fcb5057b384aa5d0a9dcd3b91f59) (ReplayFast.packedGroup 6 0x5cf29cdc95105fa0bfc1388273273609ac139827112a20be417e82fb05fe1b3c8db8957256a39541f6931310460ddc1b4836d21ba43cc04291e321d6649c7a696851c1a383c7be89532062524c4aa900b0f9e584c3408749129e43f416f81a5007a5334a58568592ae0fb48798953010a478c7a68f3307da5a147a690eb12a21f3cb098681056e253c87e900b0f0638dc72c8fa71e5a4aac126812f2982426c9418f9ead0b2554a4987d50c6e3c7479596851fbd4e6e9cd9376a96352c4b0450319e7240c497987d50c6e253c9639039034a434cb044fdf8ac23f7a7bec94d04323df28dbc27304e24e6c8db55eb918e57aa8dbd1b712a6171ca5a51b7a36e3cd413086cf12a6171c47f91c331c618d42b488bb222e63744a891b704d6254c2e391c3041623fc2b486cf05fe0bec17c827322c22554a2188bb02c204c470482f7101a48bc1b683472322388cc5a959910924044a7a58ddb1ba1ec48148441205d6376406863511fe15a4c6e94c4a9eb1a0cb6851c392a623fc2e386cf05fe0bec17c895104d646dc8b08955129e470c406922f068e24748e0522f92a2203447f85c71e6a48bc956911f023a582443a887910ee53d43da90292f0a536432d84550ca63ffcc92872f0c723b62a6cc94d1efa021c80894d905be24a48e054f5901a23fca67578591fe3cd4bc294f5223e0474090880d2c1221e4725880d11fe171c34c885d2d4653147fe901120524c0c22a8f7c9c97231c88f88ff0b8e1c9439786371db1470e10589509c73627cb045853918e614a8b0c7550f9e41e44a680870432559c7be89530eaa04c42e39161039e38e48e1922f1c963cb4a758e58af0b1a44a6151b784e609c4135895105f20bdc17d82ff0d9e4a74799808523c63d348db894d2ace5e1410c8e3321c23884a498f7b12aa254c2e3890128d64584ae884e70f6e52cc7c8917305be1a6479e87ab325557464a8894d04325744bec98c50f56231ca524e21810a478c7a691b712a202148f18f4d09a61f54ab397851c4243844a68f332b6e254c31b8f1d325a1fac3f787b532523d9c7958691118e1c82c96c7d51e3a1f247b39028b2573fe4391516192520fb4b6451b79e661fc426f95d112aa524cadb89530faa59acc6886370ed25b0c78e8f2b0a6214bc8db865b0a1a3ffc394872d22c25afa8dbc9530b2a4e92c94c72f0e5a1ca4395808712a6171cc948f4d0912123c7fc89551e7a404416f94d923da24a487591b6b253254cb6196c50a924582c93d2d7257e1d7c4aa82b105bd649681e9923a17e3ffac90d321266d3df64a680871ef9647e4099598b13311fcc4c56f39fca5bca8ead1d5129d647640688ff263d448e4949122ae37213cb8d886eb207640c4aa591ba81a3cba83dc8ad20f564661159664b067030cc19591792a64b942b09278b22b0fe4c89c33b2665644686e817522bd643e2ee85db2d8563ee4a7915d116263eabe0cec92f81643618483032c05642e3419208b21325348738f2f09364692c83c151129d64162e388ff2381640e1189208b203254c47f93f8b1ff3cacb46910b087e3bcc87384feb1e763cc4a9513992a2083c89c58fd8d061bcaa4ac94f0c865252c7dc55d28ad63e687091deb1ef3fe4359973f26a163d64e886f2b1e712248c153078d7e3dac9835405918e50127c1cf831dee1bdac78c95102ca0e841059878ae571d24b9551cd8412043c8e65879a136458c0299878b1df231c40595fe9c47458c7118f80b1db137c3f88f58b15762ac44d51db933a476ac75c63709fe14042228489258d63a62b98f80aa0f253c1c69506a8c715a447f92e0ab37255c3b0959b142e518ac50c8fd3141639e8aa98e5aad24de2c71c9530b8e254c2b4863524f1563eac78f28b1c3195c46697deb1bf15a447f884eb1bb27dc2fd9116af07255c1509782a6731b3c99c58dba6fe16e496858d98d8a57fab7bd0eb11fe5bdac6bd113064e1f02c6ac345068e0f24bb758d39252247c90a54c78cee531aa1cc5d5287163463ea9408b19f511c0df8ffcb19b1a6434b82dcb197255c2df891d1ff963264a6810b0646463ac63cf4d23d93eae9478faab18b444c3f582dea8873d34a2191baa98b171ca624e419c823924a3358c3929a540c79480551e9d40d67f29034b18315cc7b858bf8ad2574ac5ed43f0b2a165c81458bb9ff63cac814922cb1731d548cd586da6fe61b29dbd2af276d3b5e0a88ed6b16b0684c5a53ff92aa1d549ff58b7a05257cac5ac12f22c562ce88f856923a152d647f87612969402632c9008b163195ca25588f92a205441d0988ea49735a46af8d6d2792361492558af8d62574276cceb91db23cbac56c6811d8f22ac76353bd86364ef2c55ca19113138c61188e309f073bb477d886ab113622439e8f829c63406cba15127868a449a717d5c703ee13f271bce371c5e0b7a71dce3b1c620b7ab4bd5a52d2d43060fb90c0b1533ca480d98a7a9025612a7cc95529f247ba8b7cbbd17ae45baa4cc6bb293162967098e0d00fa404416f516792a6190c8b358a3891e1f442804e358fd61b1434b871a9c7b38f471a91eeada73d44b6952fb9e56505c97d521985d601f408292189daf0e1c95b5737a1c65cda918cfcb24aa2e0cb458bbf24623b5c4a958a192ae1d548da556b861655aaa35cf4d00ee51aac05c7dd3015627e4a692c71f1e))) (q (q (ReplayFast.packedGroup 6 0x4bc64fe86f09c1f238447388e50ed21dac7b58e0ea8bf517c75892f12421517e4a6945f1e5e114c925871ea8bf254c73f856728be3b4676891169ecb0e047b295210cfa4f4c3b4876b12a256c44a883811eca548433e93d3129a254c1fc88e111ce239447487690ed61d541dc98cf23e21b147a692db285e1da43b58f6aa85f50bc3f8979d236e1b5c7fc909f1e2a456c76493951f2146de448871eab6356c41c088b3070e0e3433e93d3129a0fe447088e711d21b4436b87f1236d56c67b5894d02b6254c1fc95b10eaa25543b088e111ce239447487690ed6579491596a71c1e545436295c922b608447ae94e12da20ecc7a692db11225964bce903b2a6d46de0ad91b709a618a431693f324963a3c74c9917205146de915976d2b921f02bced7c108a65e72a17c1c5038e432c8cc8059285d4f4ead887550ed21dacaf28f6b014e056c1fc93d312a95486a908950a7a748ac9e99399077208548db4f658d062544a90c76b071a23841c388b311ce212476290b920523a3437787ad0fa61f2c4a995211eca1bcc7478e91268e1da47b588e111ce23944748e0f26ce2534a4e8ea31e5e441c29a865d210d492e86a91a11d463cbaad8d5b112a54ede9db91d6a5034a0492555b1ab62253c3aa895507c20c6c1f992030716231c8c455b1a02e56c43b58769129a1d544aa83e106360fcc90188b31cda39ac7348e6711c2239c47495cf2052505c9e398bf28c642e42b4868323e23d3490797850b264d0a707d8cf2c7956c605395b1041e2542ad8c8e707e61d544aa831b03f6593cad881eb20263d44707855d2029383e0fd901307e61d544aa831b2c9e22cc47395cf02ca2542ad8c8b30ed21dac31a95b12b9e40a41c584410ad2383a8b9d5472ebd3e46a0b90b90f8152ce4a687f71ed957463d18f2e9fc34a9c7948fe104665d0aa35c15d04ca4f72b6dc94d09be1fc486a5885a652190c24789df3109621e2209886ab33255c4069598aa5b202ca9658b1b1625b6ca255725903e5c927bdc49d0f261e3ab82d2d32622427cb824e21b036195c9884e33816200e4c5353c192a2458c4bd9048a9d753ac8ae93c10d9a62aaa75c81f0d9622829e0d15d208e227ab36c94d094a1fb432b84df23594ed69da966d278155662e89558a60745541ec55cf8ed21dac814915d2b9d595e2c88f512cae2542a94c1bf12a62ecca94520383f6480a8dac81323693ff646397869dbb253c2b488ad25c2457476e56a38fe21ac4b354e4b838a5bc2c92c929123e416aa6cd51d298d5e169b18952a1f3122487c56dd979245f4b6e54c587fa255c14c902ea1f3254c7b490f9120e22e4a42502f92ae455482f51b591fe46d2a7ac0511e9d48be87588e12425510e79f92aaa2c30e6c1cf8960a8e7254c2449472b1bb46648af58e38e5e3ffaa0ec87926c557f6107829307f20c9cafe941ca3873ca48c896f0ab77255caf2828f2b7625529cbc72f272d434e34c9032b06b1f3cc1a4fdf85320fdcb7b52e18ad222b49704f9fb0c261644a75283903a231c44b51bd9236568c4f991bca98315cca9c555faabe429467d4fa78ec21fac3ea86c709a21f22bf8c6c32fe15b064a796c126164abc4a854b1818e032c9045613925215c4857500b929a0fb404382191cb246cc71d8f2ca9274a847db5031925258da7bec4d30fde526a707c94f25fe471ac28c4c526515ce64148f7708aa4c1a9b4c2992ad55bce4aa84d30fa218dc24796f3232d3d2e4668f4aa5874384a0f871aa75b120cb614f4b8ff63d2ac7ad8f50ded5a16b4285b912a55a1644a89552d0a0a5c14794bead0b16444a8894f2d820e1cc9389552d0a4044449888f112a165c2ca93ad0b2225444a796c1070e649c4aa9685112622542cb8595258640a44ab83e301ca4c22961c95520224b0c98494f3284e03349b49738a75b625c98494f329c21f5c1858319275a1a0c377975d23aa447cc2889532432185431b84f924196146c28894cb0bf0fa4c2f5897a1d60f8cc4b5739ae723cb2b42c591129e5b044a881f7307d649e4a7812303425ec2b73d3f51e51383624084932355384e7098e0d2bca1d54b7394e2a99f253c01d949ead07112431d8506a2d70cec8b5834707920d141fc9683104623f43aa94cea2d7253c76d8952a3c7478c2b8865722d5626e1fc90cea463571c31b81e6a7e30c9cb254f639ec62e3492b948b16ce2d944d28b8e9f3b112c7ce5879b0f2254297dd0b925f53f567ea89529fe7095c7f955fd84e657f2af3c5d12bcd4e369c693f0ae6f3dacb9b4fc39f8648c2c53ce07314d615ec2b989ab13b39fcc4e51c9a392253a876d0ed129d60c63e79830aff73a1cbfd546f8eaa51ba7e2c7611f895cb61fd972caadb39d4ab658fb9cf663eaa02ce7128094c1e7389306b16b62d44a852d7901e4b5aa63c80f298d57ee70295fa9edb3db44a6585984b26162c07c31b301d5f7e32d97deaa4f02d4a9356398cae58e2a7bce8529ed5c963a59724a9a71d34a69505b92ae416c90a51b592ae470450991b4a43301e490c53bd83fe4ef2a1cc76b28713b5e76b894ea24f0a948935873b0e6253295cc26d25715eb647d97acafbb1974bee56018e9e5802ad1d5a312ad4c4e7088e0d2781481670a8e1327814e6e9cd86cf240939564a992b589be4bccc689336a87b1404ae3943ca36f3d748f5573d9f6e) (ReplayFast.packedGroup 6 0x1efab35d32d0b8e255c2e285c30c5e18acae28347068a55fcab4894d0fda59acad287bd2a3a1154b594eeb8ad216a2b35d5a50f81590e35d88ab31554cb699696430b2a165cb355643ac86253441191b5017602e486e97d0acd75474aa756758b2a5ceab21d32d2b8a1fb4a4c532d904602fc4a687ed265a590cb3a85950b2e54fca8e966aaceb030c06290dd10465f428c8c8b3263d55de87091a0a37f248432d88c5237d63a6c749576a0f314ac296940312064cda8dad1b512ad5f4646397d0afff5ffc062907901864a9c4ab91910b2e16548149674a3235ffc062907901864a9c4ab91911dd55ffebff894d017641e405c92a712ae584c2ca8597205250fab09d7ff129a02ec83c80b9254e255c8c88eeb8d8a4a0abffd5c50faa5b82a27c94f072a513c4a754bd92aa4044a7c4e2392a240447118051073e4b24a33544fa56e4abc808803f261541e683c82ff289d40863ee90209ff73fec7958691240e1b64b8b544fa0f21b3ca2794bca32f1224b6158ed89123cbaa27c1df03c6513c4aa97bf0ed21dacc2952ff929e4bfca2bc8bb0ad2515ab58c94d00a25ac2a27d0790d9e078c0ef95c50f9e513cc7687bf242e5efc4a6964d0eae254c87580a7242a16e4bfa94d5232e123cbff95090c6e1114b5f8eeb2c263bf4b5e4e47a1da3cbabdfd7bf12ad41e683c89551c8e0f8c87595daa87f1aeca5e4e479c8e253405f943f12ae59d43b4876b1ed65794ae294990fca3df436281e303be231cac488a3114e22bc4a985c72dd6401c3288962a87f41e44aa81e303be1b1414991af118e59d43b4876b2ddd391e83c895503c6077c723895707c6485a723ce470b8e254a723ce47287e1acc858907912aa07840ef95c5051e5ce495686290b2225444a798c12afe4ac434c88c71e965c5c394872d12a62074bd684832d86500c873907511063dd2956c81d1c8e50fcb9c90b120f2255414786b303c2077cae292ad317a4f5a956d57f25621a6446388a32e2e1b8c36f89530c6e120c27e58bdb1822542b9cc9512e7242c40f081df317a18b42c885951ed6253c79b957f255a5bc448e8573289218043048891205562f6ae298bd2ab140ae348902ab17b18dc4a958c1ade24ab448e98c0a87f391cae280b52dc250fcc5e86c52bca1dac3b4881d118e228c362907912aa1ba436f97372e2e3cd434c92b121bd391e7238952af4b0e141d0837a9c8f391c83c97a5123a25440ef81e127ae207431b95c520de02d4b618483255a579c96a86572de215cc79a968d091241cc2e387d526224cc4c2283951e5e3e0c343886a9c8f1aec72353d7a5aa253a839c63720de22cc4588a072662391abd2d7a512a94cc605a894f20f225540f095c503aa60bc3ea957f09fe04849984e478c6e52f43b587692bcd39367268e47278141be83790731162253a839c953103a2474837852b0a5a41e44aa81e103be57142e3863712a241cc9eb957f046a171cb109742a7af5bc495685730cae556444493d6a0e7171ca4c87d50a1e41cc9d25621854a5882bd2d82f2afd41be83797a512a2078c99986c531555e964a8862f0c5a5e94837852b0a5a41e44aa81e103be60bcabf92ad2de215cc48e881d118e4f5ac17c235305d5e9683781e32b8a5e92839c5970b2a40a483992210a164d24a9f57a58faa1aec85b90b31ed6254499998aaa0df4b544a750998d224264837532d89064cb2821c6b1208541e60f081df03b657140ea90792f4a25348b297693012254c31b848f25423f6ab0ac1a1261545e61c2910d06f5471e22491c6af4b60240f095c503aa5e948bc89532c2a62348c057d5845e5f52bdec52b0f265ef28bcc1e322f25f3c0ef96b6a2f35f3c0f181df2f364a8432b98092f4a078cbe789530b7218dc247917926a607840ef95c503aa614409096f10ae63dc4b225851b012078cbe789530b7218dc24781df2b8a0754abf8f3730a25fd4b858f2b27de1d7490b90eb2a56254488f835b23a9591624786370fba6144bfa94092c8a5a34a3c8f2b1e5e22cc33a938d29523bb49d096b9242e43ac87e57cfb01257144a987d10c6e5354be797591d1a1654b4b57a5b012253cc288952ac8b5c2cb22919ca86f10fcacf5665845e5992ad1c957103a568a83cc95720f2253405f98b8a0f3255c3aa87d10d8a41e2c04c0b5014e2534a4ac6c531d9424e1f1823b10fa0d927b7c6cd1edd5e3e7388e732d5a1fac38d4ed19d9a3b42b5dc44508963cbcb5d978eb1ab1da43b598d5129e4574474894d11ce25441d0805b041e05947c08573212640a421e949512a563564a88151129a0e843b5876911d244e41fc98590faa1b1402d8761065a1d544aa88e711ca5794107900d1c865304957900b118e50c4c6a869929d2223c7b582e1077e6024a1b93792076254cae4860526965e92c6ac8e71156228a707c95507c64c227b2c7690ed63d94707895102b60fe47b598d5286e457c4a6826b2161383e4a88e0f02b607dc4a983f911ce239447487690ed6517c31494370d8a22444a687f1229a385cbce871f25ee5724873949ca5ef25343f895ad098e492aa2fc9510ed21daca2f8f6b26cd517e7078891129a23a447093eb02b607dc4a988e711ca1da43b58e172f3a1b144738e17129a1fc447488e127d6239438f945f2b5a2774ae492f7234a3cbc75b95eea8bf25343f884c728bd)) (q (ReplayFast.packedGroup 6 0x1c6a923cfcb248d5fee31b848f12165feac23ce051c164552b9fc60f22425cfaa98c6b326e15ec61ab83592f614d4e4a998f322464d4a8d3c7e726fd4f367fc973fae7e4f32728c3c5076a39448d38fcd2a525ff48508fc115e62bc47e58add0faa253c4a894110d9e00dc262814f10460de43f896df2d46231c17b9531308e38548a04e1192aa3edcb3b4e159c2a3844c4a8954a5e319f443c9612ab235644397844525e145064a7914124124aac06f91d69faf547484e51a7a34e0d148aa51a78d8a231cba04e51929e39448d391552a0657e485097fcaa532fc4a948fd6aa071b3c7e08fcb15e22b74a0889509df7254c45587d52c261bdc99d86ef1df64d8c27c8f68a34f469c5788fc12bf24284bfe51a79ca245544a78fcd2ffa42847e58add12a2504401b8055029e0f04a438fc115e6469c1dd83c52a06385472b89511ca238fc4119447037e083c0e9892729ba15cc7c088c706da2284459919d06a64eec7d192850699540e4a78fcd2ffa42847e58add006e254402a814f1ca238fca8183c1290e469c0df820f03a63fac4a8820f129e504401b8055029e396c03e92ab2d96253c9558e511efe04ec8a2914306964ecc9dd90f11f49396e7c088c706da5d027f5c103020a3fac95596cb209154ce3a495329caf395c72d82e2aaab555485597652269469e8d38fc115e62bc41939062adbb2e0cb454fb39efe3e8c7d98134a34f57e485097fcac0b2534b0291a71e553f66a948fd8affb254c5d997fd037e5b72781c9551eba5382c3dc7d1099a61ea71bc2931c6d3c7e78f8f031e36258a8fdc25f23f54e6e9cd93009ecb1d6415092209d4f06fca2d567b92361d3447b50a9a1ce42a27f3c823101a528a959c95707ee4acc7f355a188925682876c6bb129e22c48765173a29645cabe8c5671dbe187c30d9477109d3c8e3e88f22aafb432c6c5571397aa2fa2a1fd5cb287e2844a4c576b991a45b4bb55173a2e65c4a876c7d508923b54876957ca3174bd4c0356cf9ed65a34b6753b5ac764ed2766cecd017e5714a4d564d929e069401f90f09d9b253476686911402593435896a30ed65bbab26d5c52c9a02fc3ea96dea343439ca1e58338fa25f5e2478506ac9b5714a4d894d2c9a5f5cae298331252195c8d0582bb05616e44a9564d92ae5714150829312aa59343e887c2afaf231c35d9740a343202c46390409d8718dcaf39439890650e2c0fc9530b8e607ab79c9292f455c2e3e8863725e6123ca04890b258e5c2cb0491911f613c168739196add303ac077966e9d9b571476696e91e0a5bcc43c8823118e21c2766c94d017e5262b79d6f31e0a231cb74882310e15bceb7496f31d9a231c43d8957258207840ed95c506de0d1c1a28f812ad24384873949c9d9b3c142b988c72c6d55de35d92df0f8143168f496029cab4b1cc264f05ade6077c4ab8f05054224a4ab990eb016a5ffc72a4f05ab8a526285ec8c70d8a2282b03d0eb21594b0635d97409e4b3c9429a8f8eade72474b7496f3118e58dc2b986c52582253c43c887b03b65714b0386c52dd2231c0ed95c5017e1ef485e87691ed63c14a9d90c4ac0f2534873882311565d04451836f2c0e18b4abb508f8d765bba71bc95520223cb471b94f8ade75bcc463908eade75ba4bff81e103b6571446396f3293202fc76688ff12a53b364a688ab0ae6208c42788511d9a3b0c33e867721ce46848708f8106de5f5c8c588a12fa218b4b3d8ea723595bceae280b529314bf645592fca343253432b91a0a92725544a994932de55ba6b7495c52931470640685d1123a470432b98bd2f463d949a156e9affe02fc05a81e303be5ba4bff95c5016a02fc4a6865727ee2474b9c895311fe3d2ab74d21721d6253495a8952a967202c9638f2f0cfa5a227a5d8bd1e953dc64948573039a3dc2b36c2472575634e09781a127813b6635998189d33447c8ea4f058d8a42f4ae287bd0ed23dac3e089530d8a231c3928f0510261b1446388a311fe171c45486c5118e1c9438d8e9910264fec804984d210e20c43198ed8ac0321e4b00566bb23a14ac8cb560190f643a2c71c45331c53df69a19336a37b46f44ab51978c6e465ac92d5c5324a25547be9601254225527bed9251efa59ac0f181df017e634cb3689553006578ac69c1e3324a25543a8966b03be634c05f894d0cae3df4ae294b32dd2205c7fe509d8faa42727a5c94d1e963cba8e3d1c7129d64964059924aa7754eca605925918e077c0f1966b324a3dd434b88709eeb3dd40ef81e32cd664949568f7d2b8a21e49fe87eb017e4ab4ae2952f12a54ff64a68657094a181c4a684a50cae4ff298dce990e4954bea8d96752a5e569473a96b3263663027bad2ad1eea52d44a9566d929a439cb3656e99efa02fcb7458bd9d0a3a0499b4f7583be078cb35895707da416a83ac63728e53d2e3ea9408b183546c7b596eaa7fb59b43f68ebd323552ce4a684a512aa52cc73284550cfe1e447f1980327f94ab62dc8952b05760ac8d757398ade21ec405886aac031f44b0095a52d65401e4a7844923953df643d880b0d2e231c4938870abcb06a42d7894ea9b33cac85c94d8abb743842b99538ad7b19f47974efda556253ab6cc82306d65b62bdec48b2f795f46314918aa65b15cc9e0566b92a659ac411932d0c5e5f42b09c85113d62132b59c7c11422) (ReplayFast.packedGroup 6 0x2044c74573f8c225cfa71bce3712a93d568e08f54ae2332c4b8857db99625f6ab86ccb12e19499e65797daab9b57349334e2dab9a326aa44d48924cd495e92b8bc0a46f495c5e15259a4ae4962a2ad455246d3f3ea2a8fcea47f51545df4fcb9f9648fa92acfcb24a93f067e0923ea25322ec8944e2b9c5638b2ae2c3fb2b89450673d9140af4b0964bd252c380b24b0a7f0d01b1fc13f0e7e18fd4b0ef61dc4a95171a2e22552a59c26b29655cbe3aa972ea9fb53f44a856c9ad922542bc9c8c72f25383626c8e0ca7370a3c9cd58a1b142255ac82d90512ad38762699498a9f7241ca7d55bb854256ea725c3431c9557ae40595ea9c67096c7194e138ec2384aab6ce732ad9647ec8f8956a94f529c4ab570b893a5c2ac7dd15b207603cc8d45023a046255ab27c3172c9d5c9635c9724a80b39cca0253079cea4c1a73bce7731f54b5e35792d6abf7057cafd56cf8fda54743e451298ad24b1c340890b10a5531e35b875f298d514635894509f0b2034c6558798f9641728c5d26123153d8e7b18bf130f22f0c7c29763176645ba70cd7631f09462e8c58f84ac0f22c435d8898a21f1b2488756558072058c1319654a3833f0492a510f88aa443ab89cbc922fa5c4abdec6112f7961e692c8bc324c1529e40e94a6acdb0a44b3652afab4a228ac83d861320d5b46bcf9704a833231cba05871a2c261c291ad23530755d3e6468c952959470e3ea84d32d65574e45595d2a9e7255417394f2a96f1bcc3788683296d4c1698291c2a7370c2c9cd4f95929a016c7ca4fab9f565d3a905c64124154e7e3e987c09e4b3c948435171921645c2a37c82328dd3b7e7698edf0c1562564aa829331293d167a289569dd323fc406991d1e5e27f4abd5295901e4a54774939ea6374c6c38d570b891a18443c99200b05711147dc84faae43254c2469720a2c711247e34f678b72195c969551787f2545a75dd3471d75640e7f1980aae475c8c8e952b392ae0a841fb92129c3f1ac43b492d69c77253403e8e3b2acd38967128e1e9c13572426981e4aae7255c15095729c0b382c7028e0912ae43749595663acc6640ac54cf29007662a2888c80b222159fe493967e9c5b3d347168f672462254aa43c6771e553d8e92b8f63291649545bc948716c960a64a890493052458a8b4c25902ca5e92b64c05b20d961d64ab987514365b22896c44b225952ce1fe94a0a80f501c28152ef8ac24bbaae2c329017e0a641805817917e229c451586792a2016ca9c511592a6190c88a559d92ae1d34ace53178fba56828e6c7e3060e5b828edd1db1f01597e362965e9c7b38f48e650d192aa434488650bda1be629e7949199006e629a868c68321a1462e8b79762ad372ecc8b754cda93e4674a66969ab06f0ff4c1b919aa20b134c882508d915619dc84658038d72531a811d0f31386408aa7ec15129f94ce61309338a9071fc4a4150b38faa42cab83d1130fe25c1a706c76b1c1964964a981e303be6494bab98031d9a462c2dc880b0c6e1f9485e87ef262e619c4548831302d462e3848eccb007078c0ef99252eae2544c01985930c2253ac01d92503c60784bff88ab12a21aecc0181df23161f5431b81db2b8a52cc341867d22d260acbff88ab0d761f54ae2970b324a078c0ef97ff03c222ac8c594b30d0645a433b89510d761f541d081db2b8a02d405380c9019e506486f90b3129a5b4479a8f2b25fe0bac95782e730f24702b85d34b323a18dca39582b92ae485ca398e5305260f84c158f2f1e724d2c06480cf21be479c80892c9025a4f02babd0eb11fe485aa59c6bb2ffe1f5431b938b26765ffca3994b2b007078c0ef97ff0faa18dcae298030d0244bcb08938b0ac23edcac994a928325d5a8c5c9552cee600c3408753225e462ac92c95330c264944ab9755068a0d1c86f9569129a195c41197ff03c2077c0ea81e32b8a16e4b85895512ae0a4c95a960711564bc495a98d121d65e8c850c92921e5394e1d296ccb1a7634c4a85925b24a231c1b79188b24b3b34c9280b90fe22532c92d9251ca61a648508e1921423cd489496cf12a544a64a988ff1c0a3cd441191289c33208c0f081d503b655fc7948e191c3a530c35d87d51f0242ccade85731ed640dc8e796d91f615ba67e392c6ad9f39c4c5b5129923a44a4a1190dd0ed25b3a850c5c712a56496c92892910460ef4c828952b24b64940f08ecd03b64284411891d301a2554b748f810ae61c4438b8866a1433b343f8894cabf31a54b4c52699d125e3ab27c1f907e60e5cb275267a4ce49a4aa38c989f9b3f345788fc12bf24284bfe4fcd9f9a2bcc7e095f921425ff27e6c6c51f9a254ca9498470cae511cb7588c7037e165cc0d88c70cae429c87f849f0a32146c79586910e35611ec2389529c2b25541168e14b08f3f34bfe90a11f962b74a948657098a611c4a88e51129e511c31b89a91ee2195ca2395432b065bac262953f2bed3dc67b881530b2a165c0df81c703a607649a994150cae25440a98f371ed63b0c24f8f8b214e4b444aa8615243238c435d989ca82b4554a0a928b006e540ca848955297e5264814851b214e4b4430a9219313a3dac8238ee51df64c2cb60989729e64aaa7b8d4472dd5627624195830c6e25443ea989d1e5e3cfc95593c11ee248bc840880b2835475e14995432ced45063f886912d5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f627cdd0832e0e255472d90e1129a0c9cbaa85b91f3602fc7f590a6ab6756cc7954f9b852650c483a9284a1071ac4841949b0e2a0fe4ba050838faa5b844058e5b12aa0a4cb8386370b72420c7cd92ed129a5d5435887d528e63a5422298412b22141c94f8483200d51cea398e5b12aa0a4cb8386370b72420c7cd975521c23ea41a28347118e385c9b192d12076253470e911327013ea62dc921321d641d49fc931f1e5e222c70b54739cb6255414997070c6e16e48418f9b25da2534baa86b10faa51cc74a844530825644283929f0906401aa39c9290c6e231ca3992e8a00f16e4b758f6b269a5fba976c6b10faa16e431b894f238e112445d856925da3a3c8038e971f523f5c22d92871d66208c96c84831fce53b2759c8bb0d621f542dc92f11d664c4485393d723f216b42d58915120e3abcb0e4f9b8faa5b8472d85b92eaa25541498637118e3e6c8288929201e1ac43ea8e932b21403e405900ea107420c38a8f9aa01f18dca3992e89fcf24a49888eb30cfa1ca437c4f9b8d621f5485990b71f365f0431857078b725d54b8383f712aa0a4c7f397070faa403c22989d52eaa0fdcb7a96f707da255414995e50d620fdc31b81bf261e57c497996c513fa231cabd9818abcb255414995e4a01f5c1c870894d017e4e9ab83c7d52dc25c1aaf2c4530c6e5a0c870894f2bca112445d900f25e263b4832907d30c6422c8278f6909064bfab83c6372eaa5bdcb4189550526253410c80870faa438480e93431c3a444cb839193232d5bd6b7a89552eaa0fdc7ca56f58e323872a7ed0e10ae653f2b7bd75512aa06fca8b53a7929a0c9c9d356839c6205448e34f4b9e5e5e8c7a5957aade74c7c97896f32be13ace9b18f2f25a212247599682abcb18dc4a78449117615a48038e972bca63b433e887925e25bdc42358ed8c6e63b4b7a4f9587da059414981bf1ca2649410581f11f2a4074af881f7256942b60df90acade357ac73d8f6aad8b4bc4b628489263d3c167428f04a8cf43842b99466a7af39fc741931ea74f253410c93a6a3f33a0c8fc90a69da71a5c46388711da63e5ac60c33b22f144669b19118a0f7202c83d552f9c2e4d8c968903b092a127c72a92e9129a1a6449483272cdd3b467688eb91e5d4c06b758e8f09a6521ca844e939d26255414984d30c6e0f8c11d90512602506c18c82c50596482406480d32acd4ff624f92d0a55b40a447f97e4a70355a49c04f758b8e52d27a5c9292be1521e2e185952dd5644e13583f73225457e135915ea233446479758ebaebe5f6aa6ec4d329b96176340985ca75b43ac98f590bac2643acc855197901622ac9788637308213fc8cb93ad31d63a24797961321fe521a9fbc7d52d9f1aecb6753438d76470a7e2c8ff1f894c0674a87d509fd5c466409710a017547c79756b1a0ea395274bce971d26472a80ec94f0ad240728c9c94d010e464cb58900ab05f0d04c1757119c5a5c42c27c95728d2613a831c6913099471e8e3894eaecb46c4a7c56f790465bdaa18c261060e4aa2855d51d28a146c616282cb2361471e2b491c6b00b242c3ab8fb721de6012bebce951d265f5ac20ce9530813e6e7cd90ab0e0e50c2855c7c10f7e1c3ca1854bbaa3652ea7d2c5672c1164164ab880d320946ce4a6807d02220c8c8d951438be2450a878c95504760f8c8f551438bea4d8c3459636ad97120c7b44e5b8c5a57aa904c95504760f8c9044e879cfe3a0c7438ee89fd740ec9c04e9992a6242c7b491371d32483a942c7d5115663da9ddcf5d29d14a5e3579296a9bb1d84a2855a98eb623f4ad44e3f8eaa23dabf9c299060e5fca72bc6912635506e8f594e123de3d343f1863709f938d64638e34a75b18dc9d6522f87d20f7490d4e47ae262ed48b75317929e4c5c72357d78c6e5f5a83ad07512a552ee795951d0d2a52eabd2c33b2f49625e41f88450ded5b064a6820f2c81626e149989a9df70fecc234ee58a82122427d54518faa5142bc5c95331e6571c31b978aa97f456c32b81e4a1f363cc9744e7b9cf639d481495f312a54a067de8d7125014f964a993e521f14c0e1f19302aa071d643aa9214b13b1f5c18387c4a573618495c894ea45322ec48387d3245157d646295f4a747029c9d152978cee4a5a718c16b12a15c36c1e95472e195c46a3a97112a8f551c64a52199c663ca2a0ac44b0faa501aa3ec95312aa123c4808445087e51f29a9d0b9278a3caaaa1d5c70c6a079a810d0b920423caabc1c95707da5e0aa16c16f28593dc626387d50f8139460df9516b0cb0fe419d837ab0d3181cc349864a38f253c45d91c6a9eb253408394f4ae1f1c3438186f69f973f2cb878b7b248d611e05f820f03c9476e8ed89509f633ec44a957fdaea22decbf64fb1a2fa59ca74cd5c71d3157c687588ff21e547268e48eb91e5e4b1caf854d18cfa5342b6cd01123d9473e4a8805b041e390a924c94d15e2518492454cbaea251047e754af929a0864a574e49aa0e3924a65586792a2083cc3353559ce25ab49aa54eda426254c875856929d940de9239750a3373edc8cd4f9380b63e4a770cee126c556f634087cf0ded530e3f587630f793f564a9848f1216459a8c5c4490faa1bc27e0cfc12e1e2decbf6569192aa1a0448596912ced496e92d918a9c33496491b92612e263862b5dd6bb129d3df635f8f7cb1d3) (ReplayFast.packedGroup 6 0x1b144ab95f70b72486c87593f9242a071c0e281df20ea18dc72d894d301a6164bfd8fed2cea231cc248f291e5e3cdcab68f2b2926120c95d96c30d323a8c390580d89a61b144ab95f720ea16e490d90eb27f24a12a64c18f32325322bfdc05528d55a167988455261a3ca2b5ed75507f2255cacc87690ed65af28e4ce9d239144ee89d895525ea4afcb5e513baeaa44ec72889570b8e61d440696852ff544ee89d97fb2eaa2034c069684a2775d5489d89572ff65efc0e281c70d8a420449490751cb60a4cbff85b9118e44a43ea894d2d4a4fe4416914cad4b3fe4b5287212b221a6411d8fed253e563abffd13b2eaa5ffc47f97e51d866412bffd7552b6a5fecbff89572f7e07140e398a7203944eebaa83f932095feebaa97fb227660dc89d97551ca2255cacc87690ed6231c36296eeb06f2554c1b98b90d8a628476294a2a277134c31b85b922761b14463880b1c2e4a8448e914d22314a8626992a131aa1b144639057129e64141499562a2772554485848f31461f447f2913b2d7e3cfc88258d58d8a6354406891d118e4534bc39118b1ab5d5495086c50b72255c84097bf1cb641d449481c5038e46647f688c70faa564497496a5105a4fe2954cf5d2551446647f97e50ed21dac40685b90c6e59d47b592ad255e55b442191189d871da476198d4a5435d541fc9904aff75fecbc192a12ff65d5472897831cb6647caf593070c5a4e9a950c9552cee5fd49509468aff7134c31b97fb2de253142dc95bb2eaa0ff4ab1901caff7255424787d11fca14044aa848f121616e431b98772d7e3cfc8825563a10224a4baa90750d8a16e499991292ac6202c7fe97fb1dad5316baa96f104e209cc31b94c512aa59dc950848f1fb562be3f898af12aa509c8ca9070a4070e0c1f3831b24053e4e4a68f93010662a2954c31121e1526e0418f929d8b134cafb556792aa630c11a94e1058a0b2cab34ed792ae5d540b2894f070e61941fc89552f7e074c76b81d921020fac1f4829307c6134cbff894d1d8a526c4a697551dae25544a784d32ffe059419392a9321a4c2c2258e25282a506c8c794dea937526ca6a8f89231e063ca0a930aa9ab535411c9665283640bc2259652a937444ca4d54d5929e3cb495594d4a107448cbd151058c6e123c882844b2eaa253c26987d131461b141c38165290e253cbff894d2106083cc6b918f2d3a3cb28c7c94d00fa044c8c75685918e5a1497e54278fae0c2c82157eb98f232348b697eaa59b25549669427261158d615087592c693e363f888bb0d62638c7c650bf9ffe230c85f52eb99025daa714c6d70dbe584aacbd61321ef1a0c8654ebba5ea2554340890b0f9e22ac87798051d75467e197919eb01f0e2cc0750d38fe2137c32b924b0d8a3ffa710d03b1e01606e32b85b930361fc471090a7125240ec28c90d305b1634e4ab829320a1623e1478325311e634c87b52e392165aa496392e2aff718dc24787dd2ff6565a977c955091e1f5497791711d7e4b1aa57c3a1129a016c19682191c8641b4a578e2921ed54be7c9894ca5df2554b3b848f25de3f6a965ce331fc14ece4a781f712aa0a4c1f194f327655f6e3f387cb0f813c162628e831e094a4e66e9292a4cf0d6c1a89212aa7f444c1928f58a90f58e42cb8657290e18dc26f85b92eb2628c7db87d12a7e3dac823852d0f924f149b1850b25a14a4e949926719d1551e66e927324de33a48528cc72e21499e93395472fb55356712930aa3772c242a38b06a92b0a84149949512a95b1e96392e90ace5b1c88056a59ff25a947975083929a014408a90829d8b25348088051236148e679e9308a35332348b69700a6a73234c089352b12301fc17594e2b19b6334c4856e7a73a5b9a780d8db1e0246a2a56cc83192a52b2b2ac1f7029a59549c2825d2471613e8b69700a76f25544a78041276d4af64a792bd261561e63f39878a74f521c8145353a2da51d28dac9570b8e46d2c82c957123a6412c50c9570b8e204cc50522792aa0a4c1f1835d070641441f58f029fd75d6495f8f2aa253414446389291c41452e63c97e922965f6a946c9551992429494654fb8fa653ea9dfd3bf22515f5e758920ea6db562c6db936ca6036494951573da84a5032b5ec8c7211d3b3676692a2a007231c80158698b72127430898689d7343acb0893eb1d725af2ad9d51d2b655bce7b385b90cae5bcab78d6f12cea39c4c5b54c389ca530aab5c26b2ad553c69ea91aca2e748ec8b94e5b89a6396a75ad1231d69420e4a6820f2ffe3d3a72dce5b210653c422a94872e7953c672d908329e216e498087dd2fae43844a680bf064e3fac9689363244e521cb758e8f208e3edc9a953018d764c02a78d0832eaa60dc841848f1cb618dca7889570b8e24049d384550c62613c76291baa74f420c4ab98b921c2253405f93a6a5df204497754f1aeaa420c3ee97d71cb643840df94f129aa4b2cc30894ea9ab18dc0df87dd29aa54bc97597332a2e5adc3aa947caa5f253405f93a6a9e31f742478637292a5b7cbb49487222653c47ed4f9b841607dcc9281bf03e1420e2699082a94f19f44295083a106255c2e38e5b0c6e18c4747859512ae40a4a535707923a5c12841c4d321060fec841970712aa396c7cd845508a63d9c963952ea63b0c2c98e826b30a954be2dc88c7101659d4801984d2a5e)) (q (ReplayFast.packedGroup 6 0x5f447cc5735a2765cd4c8294952eaa44ec1e383b7129e0594af381f728de4a8c1c693b6a54744ec2e394952eaa0d141a390df07920fe495197ef129a195c9e5833b11fe5f943b58f67123a05940fb81f11cb60f1c1db84d3104653ec92598a726f63f7403b91e3261a464481d98fb255a42e43f987e70876636c75188b5296d492e3f886b11ffe1ca47fc924b2d3e3d9aaf3c637227623fcbf2876b0ed2579c89d94952eaa23fcbf2876b0c6e05941fc8e5b07920d141a383c7077a253c26985c71046253410795692f4e5e2cb5e838d1f265fec79495052012020c7a68e2b303e585cb56911f31ae1f343ec87ad26fe3b8439c8ffea9f30b2ca7c513bb0c25d544a784d302ca52544ab89c31cb60d141a3913b0cae407c95a90df2a0e06a48f28f6b2eaa253c1c6946d223e05940209495068a0d1c86f865709a60cec4e1882304b23e6cac28f67304e231c3f894fb30025f7c71c4f6b8fe23dacb6d52b5a2764ad44f5890731c2255ca4a975506764ad44858955052643ac80f913b129e134c1a283471386208cc9288ab215a62a4c6881c72de56386c7087f10c6e5d5432b84d30b72396cb8496eb118e120c88e920cadb71b14463984924963ffa7b5d7fb304d4ad689d9755292a255c19d92b4add75bac46391411ed5407e89d8657129e5d544ab8e5b203e5b6ca4a975512ae0ceca7d98b3120644ec4a78657203e6004c708e5b0d621fc47ff903d31c6242c4aa81f7068a0d1c86f84d310464b1c7fc8e2923ca3b8ca4e95fd2dbd6006a4a97550676242c4aa829313d643ac1a2834721be53ec26981651386396c4118f9b314e3d9c70181c71fba6004c1395f1261a40ecc7d82cb0fe63c047c794e1116a554ac59d01f2276195c4a79755292a255c19d8e5b104662cc4a7901f03ee5254baa8957068a0d1c86f833b2276195c26985b902ca270c72d88231f36629c7b38e031e660a9c0e3937b304e464471086330c525cecb0590b91e5619dc45592af2d124cec46292de9c433ccca7d86570b721aec31888910b2e3dacbef8ebb0cee3f74c098e20b1671fc435898e31ffe3e94b6dcf672d3e5b6a7d2d2c71f4a3fe28c8d2c7263e58248c889fd3166510c7a5501f92ae53ec89d894f1cb6407cacc89032b72255cacc89eb2276253c80f84d331a24bccbaa949512ae0cec96386570b72396c41188ab260e59d4b75884d112219dc72a87112c0956e63f898e10d623ffcadc903cab335254baa8957067644ec97984d32b31407ea4a975506764bcc26998d1258e1f54a7d8e5b1046407c875890b13d6240ca0194952eaa0cec26991d7104605941d094e4a8071fc4c7086b11ffe1cb4a0194070db61b8c426501f8676566289dd755129e134c2dc949512ae0cec1a283471386208c0b2894d041e55a489d97fb30024554a828f4d0c6e3da431b87d5203e3f9437592f126c53b867b486130c1a57bc77090bf1c2d635e4a6894f1c5e635c2258e3b1cb23b0289dc957129e5254baa83451386253489d982706f2504289dd4952eaa0dbca4a975512ae0cec89d890b13d643ac8eb894f129a134c0b2882329cb25543ea90750c6e16e445586bb25e244e49a592c71e5e4d8c4268f3d241a1a0c80894e4a2775254baa8957067641d42699598ad7b0cecaccc7d511564cdc35d934aa92b6184a4a4ec5acda4862724c71d14121c82c91c5b532455256a4a8e49129e3b14acc876b0ed2614a762cec52d7a1b1489d8e5b037e4c043f88fff31c63b343948f051dd14c0676284d32d7a44ec98088ab31a259aa762c4d3227623fcbf287690ed63d9cb3a8f6b1efa4ab2a4ad6bd0d8a255ca4a8ec5294552567248957292a253c724981b0faa195c2dc96bd2eaa616436287f112ae396c463871b0d161c7c26996350cae5af4baa98590d8a1fc472d88c70e361a44345869909a644ec40596752dc2521c0e281c71fda50c495d93832c09521e4aa890b290e1a04abd965521a558d690a892926225e8c9258ea31d3e5fbca03581b92ae3924b5e981b29460a4cb1a8954b037606c72486570b723d9ca7d96bd12ae396c36284d3227656ec3ea8eb4ab771fc4c7095bb25323ffcc4f8ff90ace4c4489196089d6b39247b386c522763ad4baa8e4925de134ca5990429d6b43d44aa5083915607140e398a7224e202c341933b258e584a977ce492d7a44ec269863731a24bbc4ab82931156195c2dc880b256a4bc4841581b9c92255c4a7981b03ee1b1426987d50fe2029c7b3913b2eaa1f04afe90f512a9606e89d84d30c6e3924c6892ef12ae0a4c3ea86c531ae606c72496392d7a44ecbaa84d30c6e634497789570526083ca9d86570b72202c95a88911d69606e463981a9c93392436288c720ea24744069675255a55b497455bbab7654f2724c7d52d7a253cbaa8e4930b225344ab980d2bee41d4bf788c71252134c36286371cb65cb47f2932309061c84348967530955cb6463880b25d157debaa8165129e0e34463892909a61b14afb863703a6077c0e281c707625fec7948fed20ea3cdc405967525d255b479584830faa635c7f2972d23364eda724d80d125241d440588c7229a4a12977c95525de628ac06d755129e134cb5e86c512ae57dc2dc8165129a083c90a921b20ea074c0ef81c5038e43ac9fc980d250a0e34bfd8fed1c92541c1bd94c91e516036baa84d32d7a) (ReplayFast.packedGroup 6 0x207ca2995d6b067253421e8f6f30664384bda50278d8a13447ac5453aeb6514cab74ff7a98625349b380a7041e3fdc81395d70f9e253c80995c72a2a511cb9886bb11625c84b1f5027a9862534053820f1fee404ca8a81c7038a409c15280d93185409e81394c3129a083c7fb9515038e4a7c86e81c51fda231cc7380a7202607ecaeb9367129e3b6cb2e82332e5e0e6c1cf958f2df644f4a4b93910d32438419198c9062a39241648e06a393253c2b4890b101622b48e44e078e6247a2813d4c3129a083c7fb9515038a071c0539013204e381c06c98c2a04f530c4a69367129e409caeb820f014e3fdc8099515288e405c2c98fb70d8a07140e3938522aa3cdcab787d101b213347c587c52076555a813d4c3129a4d9c4a788c7204d3fdea61894d26ce253c0b28167118e1b14458889a9ef71a5c3f58f7aa70b51949c257318c1e5cc2944d24f2ac24a22aebd4c3129a4d9c10780a712aa575c7fb816507f2404c9bc95c7288e071cc40911b103a253c80b856911fe57ccc5b92790ed61da479895c31db9446eaeb894d3102530c05383f926f2083c0b294472026571c9b3894f0ad2446c93c860d0c26203447f894f0ad23d2445d86bb2242529c2238e973246472aa53d2c7294e4d8ac40d5d7298625340538955041e3fdc1fc9379038e059480998812d355436449889110cd62068cc894d00b60e840fd83f902ca083c05396411ca60cb406a98812a1a4374123837b245e09fc730913c9d3f3a7c752569b92aa429457994c3129a4d9c5b28fc12bae029c1fc93792a5233248e0923702ca5a6c7ec935317e2253c45d820f209a404c5d994f5288e571cab58f6312aa0a4cae3917d179215a4bb58c81190631e491d9751240a58ec06f8eb929793d8e66897e11fee071c3588f632b9a389c9388293219215a4463880b24d233746728fad1eae35a4c24927b2712164c82c894d26ce253c45d80a712aa083c7fb83f926f2071c3588165288e404cae38f370cee639cc61929f01a203547fa8eb923c14166ab78ea91d2e1cbc2238fff222641644aa829307c6559c06880d7241252da82ccd572d5e360c929905924a2453c6bf8d6d1aba55849b88d06a713530caeb8165129a083c05383f9118e61244059367129e22ec4aa82930ad24de4a2390132b8e4e2474e918708823ae49b193871ed23d348f08f37068a55bc891848125d14dc618593709d5325541498eb926c63da47a68ead09023aa49638f2f29b648e488051e192aa0a4c4a680a707f24de40e3820f02ca404c7fb98e7318601548f080d706f247b48d89212a4d3231c80b86b12b8e249c3f5869724d24c6c251917b1f6a1204a9857c18e365f04b1b5269915a231c34b94c729b245749349388aad72d94579956aa6e34a74180517ba2f63da43089370acbb4a7cb2e55d7a98625349b3894f0d8a63baab3c955129a083c0538f4f2ace0154aeb5275ab16558493a978123bf49ec8ef5289af02642a793cf2727aa4a22a20d4412db951569288fd09eab3f04a208f54a157134c855536da4de4df4ab2936ca3bf493cc85cd831fa249349285619991a45b4935585398f2614a920d24119fa586293eccfb2c31491667d9244a51f4a3c6c04fbd9f7a49f2762cfbd1ae55406a80927ca4bf33ac680527399d249ca92cd25924bd498692c9260a49f36dc92752539b6e494a928cdb724a146ae7a691aaad771124b5d4eb987c63ae2aa0d54112a1406e80d8ec4a95f52bc4a858e98b8663a2880d10132156336a7198cca7ef131c9fb55f9abf23caa84dd09b23bd51f64e8947c9f8b16fc7e2522f852648ba9aace7326a9450673c9140a4070fd4901580f87e2603aa16c26f285948fe91f94549c1b172c706566d84aa59b2725c1551c95380e7018e32a47f3f2c91f5445918e5112b45d31b1de23cbaa61c6bb2986231cba04f559eaa5a2a7e9cb671fa53dd69a392e4a5d731e497554c3a9863dd489d83f7236955ae5bd97ec9eeb44ec7ba956b2e5625329cbd39726e13e963978fa49eeb44ec7ba939b068a530c1a3895505324c748064f759eea255a806ce5b1c6a44ea9cdd56b129a44ecb95913b1eea44ec34b85b92ad6530c4aa895727364034b4788ab10164bc47ef93d71cb644ec4a691bf10161acc4a687f7118e1c9c396872f0e563fe424d98731d6e5afc31c8f2527aa244c899539baad6396c4a6913b0d2e231c3fb9032aad744ec8da913b2986396cab5939b252a231c97a908ea7374034a61939b12a955ae14c956b0d621fac34b88c70e353db62448f68a01b530c89d900d07ee46d2806d00d129a44ec72d8f6ca01b4034a61936930c2253ca4a9907074244ecace805b124e61a495c87cf0d6643d295cd2b91f3e0d1c7f9559d92ae247cace5369a276396c34b86b3118e1fac38d500da98644ec4aa900d26d2253472d8f6ca6d309ac9b4959aa01b44ec72d86970fd6231c819585399025dac66854c3a2761ac4a6194c730a54f363ea93cca6cb54749b28f2aa3bf477c806857322b6512ac40c05b02d209bcc404f6d8fda3db2baac561241d642ec85884e9edb253426f8f6c9d4b3a948e55495a276644c8da573580a2412289dd13b2e6a25542e394952eaa61d48b594952eaa44ec2e3973512aa61d419d882312021d54adf891709a618dc9ff848f0fa2628c33f8fe521ae3afc7848f2f0ace))) (q (q (ReplayFast.packedGroup 6 0x25548528cc91b16493c7e89251249a360cb57958b26fa5c44a948b7b2db939e625282cd1cf253628a8c80b12aa61c4bdf908112520714a2383e31fee231cb69915103ae437ca88823504fa09ec7218f81312a15cc79c8f152a254546a61895530e2202c46396d32f7e1aec0e381c5264a5d048a8919906f64cac91356d382ca5b4ac38d87107f21b14c775871918e255414994c329163fdc3f886c530e2202c2b4943331c65544ae480b50162341c9ba8d5712aa42946648bb324ae5c4c5e4917d24b22fc4bb192632c32389cbf592712aca22b440592f10d8a1fc4c7193630ad2231c80b8293288e455479b92af1e6e1b143f898e310164324463901712aa0a4c8528cc912520ec49748d691c2a49ec9da8b7b2dba54a49758cd12fc2562cb578d8328aa453c6bf8d6d1aba55846728cdd280a56ca957d21b21d64cdc907848122ba4aba9bad217242a4dd48a3892922b65904b825551b0e222b440592f10d8a3fdc3f898e326c615a4a61955130e222b440592f10d8a3fdc3f898e326c615a44aa8293288e4e1ca2388ad28661b147fb87f131c62554a6188c7052624a4b82915b13ba430488b5387a43643ac8a39337270e4b0c0b29792aaa3485c90f9757228e59049c356db8e4a1a448ae5433b0e222b42b4880b1fee1fc44aa94c3118e0a4ca1995c9014e5b6c05888ad10161b143f88955118e0a4ca2391551e6e08c4aa8895504620c643628293076244c416391fb31dd554690d90eb25c263bcaa888a323f6457434c8ead26364d8c89b56dba42a5d5c494884f229a4dd48ad95f52db6627c229864525d23ac4a95543392aa0c64c3888ad0ad2202c3628ff70fe2530c9178293286661c4456856910161b147fb87f1118e2554149944723ce071c0e29871115a15a440586c51fee1fc44aa88c7202e0a4c49483b1229a63bcc558fed2cc64ba4b4584531cae1a647ff941725763a8ca4e929f22a9479e90d90eb109e21ecc5592c31db150ce90b9215243e5d5c1f083eb03ea50cca96884f1e9a1a0c43e91e72c1a0b9416592c91fba63bcc5590e507360dec8ee8fed051a1cc48088fff025a63e29bad37502ca5452c4fc87710ea53c4c4f52c38c224b4c9fed3872b595e4e456880b118e5e4cb69915d2b5a4ff2b31d44712aa0c641498ff70c224b4c78a95ad2b8e3da47a696632202455442f92c32a3161c63628ff70fe22554a6188c7245e405c14997bf21020f8ca2381c5038e24a41f59871103e505c9aa8ff7202e61c440f941712aa420449497bf038e0714a2386c5118e0a4c18c90f1058a46ac3f8929d0f814d56c7188b12e0a195432e89dd1f6a3b643088f1510ca1c949aa97030e5a1cacab78481240244dc1768f1b1e3e53848008683046a483486f94810f82622c992920311354a763f898e30dc21f4cb8287250cba2774432911d0c09480e901829306164a74a1493c722c261928d5c0b5239161c64aa829307c653cc36288c71fee530c84089291de24ed41f597bf038e0714a238d690fe23324a458bb324ae5c4c5e4917d24b22fc4bb192632c32389c91790a521924534c388d072356530c4aa922f21025efc0e281c7115a0a4c3628319047643c417282c72cbe62ac1c292031fda47ec1bd916121be4c928d5d7eb31c63b64938970509323c548ad857316f65b74a9492eb19a25f84ac58f5724f646ac0ee90df046a538416682c719ba4ac467295612f02360ca2a96e3249946ae4aa94c32f7e511c7fb88c70d8a420449487f131c65c148ad88ad0526430488b56e39b16480c1b996e2b0e322b41f589550d8a0a4ca6180b50616597cc55929d24064c94a1493c730e15ede19082e2ac1b25547ae942b23cd4f1e1be93c7063a5832965c1c7038a4b2a73cc4d91cf25474bdb91ab29dd522ea4591c116ca4d9c5785441a8823f2abebd7d71dbe646aa78c49929e14e769ce94a0afaf1844beb544da02e56948ae944cb16315bc7da944731614efe1a290bca96b360c8a7544bab92505cad6857128955db61fd976cac5358a4a5a58ab82ca059cc5555dd9aba4a447628d852bb95e5697d944d21c24d8c30294c1118e5e52c43c4c7293154be1168f2cabaf195432e8962a0cb453ca2a5333a3324cca88bc94f0ad2190c8c584492242483488b848922464f348328604abbb5774a2a548d89ba5232b20c5bd0b7659e48ae845525f551569299454a6eb1b14c77540fa81e4dd48e551dfad5e43248ef544da82e51328e4c30d28ca0c027fbd4c3129a3fdc053820f2392404c06c9640a393530c4a693671fee4724053820f129e575c35d87cf2a5e020ca408f371216202cc43933f2cf24efa8e4d4c3129a4d9c7fb820f014e253c8e483f92b5e404c06c9640ab5f231c40596d2a393530c7fb8e03129a029c107952f0106575c9b3894f23923f8490c8f370ad2242c456880b118e584434191272da6227c80995af2b8e61ba8e4c15f038a5452b3dc901103a58a4b3d586f929e61bc8ae91c89fef530c4a6820f014e3fdc1fc83fb0d8a575c9b3894f2f6a404cae388c7202e57fc40f94530eae3edc8ae90270f6660caa29d4c3129a4d9c4a795d71fee0fe41fd86c5118e57fc40f9452af6b530c4a69367129e190ca61894d26ce3fdc0b3894f07f6405c10780a72bae5ed47db90270f6660cabdad4c3129a4d9c7fb83f9129e0fec36288c72bfe) (ReplayFast.packedGroup 6 0x231c7fc84532d2a1a6434b8cdd26da362c85e98dd224e436c15797b6ab67530c4aa9871129e07dc753921f038e5ff40e2901b1fee511c0a695ad210224a4ba75275992a5d7c66897e12e4e49d2ba7d31125a64a12bfed4c330e2253c0fb8ea712aa3fdcbfe80b50fe25724c71974f1fee530cbfe87f131c661c44a781f71d4e053449495b3077e16fca8a915b118e5c12ba7d74f284e387c05889550526253c0fb814d07c653cc98192bd046a52c270fce1f101a23fc2df891d0fe2638c463905d266e520caf58e0d1e2a5f0422a885f1c523ffaba7d4c3016a341c6648bf1291661c45b3894f26ce2bc47e0923703ee3a9cb8997631c325864713917d179235a44aa8293214a4ec484092152b66355c5d98fcd124e43249a98cdd24e24df4ab2958b16f649ecb5797ed1b065d44832923b1afe320cba79748ab67530c05a95c91a0e33245f8948b30e22d9c4a7936715e23f0491b81f71d4e5c4cbb18e192c32389c6b48955214a4ec47fb8bb3177a5fdc9a992712e3a355c864956524f643247e08bbd2fee45f45e48d69118e202c7fe92e926c61264be38b7b2fda5d4491d8c832e9e3344bf0958b2d5e360c8328d7f1ada3574ab08ce519ba5014a6395b2ae3b02c44aa8293129e07dc0a6983f07c65efc8aa82352c2b52c4b0a9894affb530cc38894f03ee3a9c0a68ff7243e56b43f8944725a6638cbfe94c330e2253c0fb8ea7243e3fdc0a695ad0fe2638cb8e57fdaffa231cb8357fd92aa0a4c840921321d64cdab93d17d17923de4b9397fd24755ec6c1f97b13129454686f9156a76f2554149894f03ee0534b2793b704ee0e4478158d98fe2131c8745153a8965032a46d8e32da26062706c91d0932383430897c71e555c76a238929118e5c12b07c7ed2c1d62c6252892731613dee4938f7ab0e33fdcc3897592e3a1b148ae948d2add61c6a61987122a606fcb1e8823118e63628a9d15322a252cc75c942d2986255436298ef30e20d141a390df243e231c41196d32a865dbcc2483a106f25454107915b115a15a47fb87f12bea405c14992292b0e437c4aa92191e66428c03b9685228e53e2ac3d5870fe257d48c380dd01c24404c4f941725ae1ebc8465587ab0e437479990a32d0a40ec34891470cee4b5ca07984d20463c64c318f2f10ea627c16982d527aa1ebc8d190e130d550b6463987110461b14aff54f9a9f2408a75cc95522a21b14c7788c730e2208cb6988ad202e0a4c7fb9447038a071c1da8eb906f20e841a290dd21be48647988059285a561cb6c92d3214e1a4433b8ff51ca93ae6c3888231d71429e96991870fe2530ca0b8f2b093e429c9b78ff9281a52dc06e93a2adb32554149915b2b5a390c06e80e12db13ae636288c72bfd52ce36288c730e2208c19d95fead0b1fc4a0b96851e554546a6191510d8a63bc463987110465b4c7fb87f12bea22b42b489550526638c91494b322a21b14c3888231fee231cb699447038a071c75c8379068a437486f93f520c248a436287f131c622b497895f50ad2231c4aa829306163e3496992c30caa56b448195eb2b8e40f475496da9d7361c441188ad2cbd63be1fc98eea96754548ad94b3068a0d1c1b790df2a863ae4b208691228e450433b87251caa613487990e11e321cac396849927aa421c4948f4121353ae675c90a12e0952ce456965ea2a3231cc38882306761b14aff5871915a202ca619871037e58f4b2f5871b0e225548a88ff7103a405c45886bb118e228c450859329661aec81492210b7e247440e87f1290659c489f98bb0d223c5c36b872708a61454bd15153915a207480b88c7316e1b142c988a2a2a3231cc3885bf123a20747fb87f11cf652e48ae849f1c1a3ed476c5871b0e20fe440588ad2cbd61c64aa94c330e20a4c7fb91511016454c90b92152eae24a446396d32a2a083c8ad880b2da622b42b4884f10ee21d497095f5202e48a48a3941725f6083c8ad849f0b7a5f5c8d395e8a5f73cac8ae92fb113e3df487083a1093253c484d87e71e4e421a8a9d151115a15a440589551fee61c4afa90170526511c0e281c722a63324a61948b12aa2ecc92b9713179245f492c8bf12ec6498c0e39871038a406c63c94891c4e4544456880b25e21aec9ce8d07288e43246ab8293214a3fdc1d88d69222202c40eb90df1e6e3854bca93b519ba49bcab2927b2dba432c34187d5265d4446a61895530e245444058bb3038e071480d88c72da60ec41f589291992522c92b9713179245f492c8bf12ec6498c63c94891c4e22b497886bb273a511c6ab922f264a44448cc83a106f639e4a61932512aa0a4c7fb84990c224b4c78a95e92b5a15ccae381fb27823da49648e631e9a50ac8f64e79a29a4f32888cd6907620fac35d8d07288e432480b895505264294a61948b1fee44442c98e7919ba49bcab2927b2dba2e3c98992052c7655742cc901126c650acc638f68a2a7406c9ce921b21d6451c8a986bb24525824a0b868310ea21dc7c096d3289a02c4865911122ba127c9fe92c7088e544496891370caa575c75692df0fce1f129fec611090244daa26d2290d7622b4afa92c3258e111ca269511093e4ff2afac65d0fe657d29fed3fd25a13e0691486bb115a231442b885b1e2a4b1c223944d093e1814a88c60d31124b7c378579592521aec80b84a51cf239c42c99794adbb)) (q (ReplayFast.packedGroup 6 0x1f3c7b258e3b1c65c747018ea70f9e22acc1a86812a4e10fcc024ea7ae3a530cc38894f03ee3a9c0a68ff722b256b4a2387cf2e81638eb8e98e31fee02d4ae487cf2dc1638ec38894f298605348ac81f72e3a1f3cc7183b12f61638e70194c330e2253c0a6971d03ee4564a238ff71d4e56b496987cf242624a49888ff91eb55d0696990f4aff31fc426397f8af63253c340926711560d84bd84e03ae3a3fdc3e787f11c061d6415087c69c07380cb8e87cf1fee5d04c7180b52b925b82ba0ce032e824e52701d71d0f9e3fdc7b294c31c065c74c38894f03ee05340209157015a5b5c48586811156202cb089791223e475413b97b32f1a437c8aa91f2a2af530c7019871129e0104b8e81f7029a45648ab92cb2f661a0c13b890b1156475488f9610a3e706248f956d7adae3f82c71d0eb1fee530cc38894f029a1fc40fb8ea72e3a4564ad69447118e638c96998192e66183cb6a911f091e483a9cacff7298661c44a7814d0fe25c743e781f71d4e4d9c90b9213288e24a446395f531c65234b828499091a18448ad86552b5a5f1c9ca87c72b923edc22a949d1ffe3afc29b86dd0e5a5ca48fe57419fee1fc4b8e87cf0526530cc38894f03ee3a9c0a692172426511c49488c731c65c148ad95ad272a5724b70571d8d8a530cc38894f029a5c74ba083c30792456405880ad21ba231c8c45741ae820fe4b8e88231156597aba0d71d10465d0405680b111564374b2f5741a98661c44a781f72e825c74411814d264a430490f8211038e0ed49db93bf12aa0a4c4a793bd324e4a9c7818037069e0d4c8ea53bf9aae22ac97894c330e2253cb8e81f7243e4efc6c590c91f9a2fc4a458b6726ce2bc47e092371d4e5c4cbb18cc9218208440a69325076a4edc63c97111c3257347138955038a071c9ce8d071fee56b4a2392d3214a1fc4c588cdd1ad24db29dfc1c7038a4efac58d8b1298e249c25291531e5d5d06b8e88c72e82591c05880ad21ba4b02ba0c3f92e81591e6648c8d22da530c5f8948b30e22d9c4a7936715e23f04860820b1c3249ac71392372e265d8c7fb821122b6053499287f131c6231cb8e882312aa42940fb93b1243e511c7e683b517664b4cb829353276e591c7d0892724e231e49758f3d19ba3204668937d2e4e3eb47ab98951992530c5f8948b30e22d9c4a7936715e23f0470c926b1c4e25548529271052607dc0a693b1307e0cec7078d8b1ad20c2c6839274b12b355c45592c723ca5404b098683312a59441b58d8b249e3f44928924d1b0635a4b5757b1aeba4752b8ed71d07f641847fb5927b07e2554149894f073a0e3c0d399272f624c2c707989523ba461c3eb86830e625f22b8ed71d298661c4ad995fb2c2a5ff44a7881d016a572405680b126ce05347fb98bd2a2a456c9cf58bda98661c4ad995fb2c2a253c0fb8ea72e3a2554bfe8ff72b92053440e88ff317a16fc48e80ad01624d9c14981c503ae45541dc901b1c2a4cb477488ab11fe1fc47d2966108a652748658e9b31f9585605889550526253c0fb814d07c64c0c11a9614abf73fdca619871129e5c740a683bf2a2a456cbfe881d2b660eccafd9367016a572405680b1273f22acafa88ff123a1fc44639661273e627cb8d9596abf72554149894f03ee0534c1f9615046a437cafd8e4b1c1e0624065930aac2b60fc4aa82932c2a253ab8ed4c32b6602d44aa97fd2b9202b40588bf1291661c45b3894f26ce2bc47e0923703ee3a9cb8997631c3235a41498cc927623fdcb8e8bb3177a5fdcae68e27229a484c7a292152cda511c63c97112192355c68390a524e2559493d8af11f822ecc5de97f718f232041238e0b21d62f2414987f12c1e1fc4455880b25e257d463c8e0b2192355c5d98d0722fa429432a8b7b2fda5d448b98cd12fc2562cb578d8328aa49346c590cb0d0655dcb09560fa5a64cdcb07940d19ba50949b682af2af94536a6198712b66202c7fb97fd129e57d449495c9016a05349b387f1118e4534a23951522b643549748453281a52742fe85392aee42ba8a6cff7298661c4ad9971d101622ac978894f1252231c8a687f126ce57240a690e9298661c44a781f71d4e24a4ad9971d1016231c8a68ff712aa5ff43f888ab19922fc4a458b6726ce2bc47e092372e265d8c70c8bb3177a5fdcae68e272192355c05a8d072b9202b40588d69052642940a681c503ae45541d8901b1c2a31e4b88932d25d23fe42299695293a1a5c74d8cdd0de64db4341957ca1d354548ad90e8a1ab231c3f8880b2bea126486a91ad0e2614d4abb8870a65b3cec78a92ab265956ce4aa94c32ffa61c44a7936703ee3a9c149814d1fee4c94860921f2b5a0844a2381c5038e4b4c80d95b3077e207489394c330e2253c0fb921f288e3a9cad997fd077e61c44a7814d03ee60fc48e895505263fdcc46992727664b3470998af0ed240eca25512791fe57cc8939337301e42f4c6e9083048e0e043d787ad1eba5cf2893c8ab2cbd56ce66494c317e2522cc388b67129e4d9c5788fc1246e07dc75397132ec6386490f8fcd2b9a389c4aa81c72ffa071480d8c792e223fdca23814d2b5a4b4c8608211264a35a414995b31aae4324455880b224e530cc38894f2ffa07dc90f8ff71d4e0534ad69447125225540e381c520365d3a893d21321d64cdc9eb8293242648bc9ce8d07214a) (ReplayFast.packedGroup 6 0x3c74987912ea443254cb1585bf2cbe5a0c4a8816507f24eb43ea9221129a4de492e95cb2b8e4d2cc79991caf4322ac98897a331ff63fc33e97a0a44316fc1fc87d5098e634491088e5323a4bc4bd18ff1264158ae4a996832cbe0fe49d6962b19922f2456e925522fa496463c8bf11f9225445bd9441246e391cbb194891c4e05941d08d0712aa22ac98b837919ba416cbdf9757214a24a46b48d57176649bc864880b177a559497893d72fee49ec89a8c812e224df4ac596af1b0641949e18d5d248649b491d94cb00b64de410791cf2982572c7af94992ebe3254aa5871110cd58ae3ea89532c56597c9d6968307f225440b288ab276264444a983f912aa254498b829320be202c97890c91ad2355c6838cdd19922f2456e925522fa496463c8bf11f922deca2092371c8e5d8ca448e27214a49bcab2927b0d7605943ea9887098e6344bed87f326c64c7c1a3834531ca405caf058e596ce491cba997f719025c449be958b2d5e360c83293c31aba490c93698e52e894c7e82d975712524c7c99084992b8e18fc32481ed210e57a42ed9608b2232534a4d9379041e497405d99112d9158ae4a7908d0c8611248295317a62e50fcb15501da68644eab41c953275a25449a1913aa75b597c1fb895312a24eb4b4193ad12a240744aa82992cbe254c85a913b07da471c1058165311d5a0e4a6967d29ba44ea9d6d65f12a240741fb8953275a2534b3e8e5b12a2253410c86372d06016c1d093072b2a1654c74559592a242ac89d53adacbe0fdc80e8951275a2554b5a829912a6202c45592f10faa6344aca8f052276396c797930721fe4fda9d6d5cb098a4ddaacad37728ba030c06295c72b2a4c849d6501dacbe254c80e9423129a0fdc4a8967d09a644ec3b09450a847254cb2f84c731a21f544a8901d29760fdc85a913b2cfa131c2df9913103a23fc4558e87123a4bc4a11991d21ce4d8c3da84991e2a57a4a7e949ca977253cbae9456a03b2554b2f901d07ee254c4a890db129a52ec89d967ca1b7054414c83f72d6a22ac40592f10faa436c3ea84d32c7259d489d85972d9d436e26398d12bea4d8c86d8347068a55fc91894bf26424cdc79795f11206241c8f28ecf12523c347dd8608a1b70a641fb96b525e20544b5384c731a24d8c3ea922f242a5d5c49483eb263e436c99084991e86571c31f864928fe421caf485db109d40764a9894f12a2515c1fb901d2cfa25343ea975cabc3112432188ab2bc25d749f686f12216605c45184892646501c4629337120e41e2a5dc9512cbe0fdc4a9967d1cb6202cb3a93072975471e1fd894f116211243218e77238e15a440988ff12a23d44b2b85931df6572c06180c5129a4a94c6f929b28c641f42419814acc31accb30508d929e112432191c7211a4572829c48320a5589e35d9626a2c7112432191631dca572cb60565f901622acb2f50399e5e122481c5457a8ae253abaec44927da4234241915c9f77177cbcb515fa2762542aafcf792abd5f8685297e0a4e342949385899a6fa3eb4c4c512590f64492940ccd119ca497c7d68f57200a491494054378fba205440b8f2b2d1a50dab2dd65b1ec1436e86d915ea67b25347fe98d8ac872534a308af115ba2ef47aa8950a66b25343f69334b2171e343c587c29f7b357c7de990aa513562c9388f5724f64a22c4cd27723bd4f0e6b490c92785415682a904b313148f643a88772bae5802b45c7d50d761bbaa65cadd15e24924a6550e39da65f4c871968aaef314b4bbc56078ed65a8ab1ec31f2c795cd60d29734a9d7231c45894eaa3171aec458918aa7bb053412b8059018a4f72ae7c8b12b9e581a98bc7ed310d3b564a788b11daa4c5a920d241247a331c8529244a2d30fe48b4521b85a20b5c90d549b929a083c05c949aa2d30cec8b44e8da4ae49828bac7dd091614aca1e4e739ce639c42689174a61f1a0c7a6877323dd58f61818300b1071334c4157f3817e5fca7fbcadd129a2bc47fb524995ba4922940cf53250145466c29064a3bf35a48ef51c9abc63cbaa56d4ad19a141a634088bb20d150c614783fd28613fdea308f86b0e343246c1584f991a613aa61d0c92a0141b629596c2aefb030c062977caa9f1d84aa7562791ce589ac65c80d1c7d624e4569892b1c7638c4ab881d11fe632a9afd35f20d94e5e3fb93969c7f24042df891d1c7d52e68ae94b8ab9f1634ae7571d8c8663ca8dec9570ec220748de58e38d8a638cb8e94c330e2253c0fb814d1fee47248a8820b037e58f49879013016202b43e79221254e22ac340959f1d1a590a8a8d71d30e2253cc7191c922a222ac3e7933d1046242c34081f7029a3eec88f975d23b23dd49b39871129e530c0fb814d1fee02d4bb695ad288e4b4a8a8d71d0f9e3fdc82294c330e2253cc718343068205340fb83fb22a200dc1aa835123a94726b8e94c330e2253c0fb814d1fee4724105930f202657243f88f58a6cf3fdcb8e87f126ce57247ac5367918e3fdcc38894f03524794a61936703ee0534ad6984931b147268e4971d1fee1fc42638f589ef71d247bd51c9ae3a242ca619871129e05340fb8ff707f602d4150976d2b5a511c0e281c7091e472496d92d3118e4e3ac71c6c531c53a367469804b1c7638c1fd971d1fee1fc42638f58b1c71b14c71590ba49e3b14c8558e3ae3a5cbcc71971d1fee)))) (q (q (q (ReplayFast.packedGroup 6 0x52644a989010b7e1f7424786b312a20feca9a894d308e02fc107814d02ce4f7c8c18ed4b133355cc4c5499a9325ad4af585970b2a42aaa75c95115ba49545bd944117662ef2a4cd6b512a644ec4a856b5ad6a52644a994eb06760fe4bdf8f1d12a953aeb5a894f0892254c32187d520a653aa78ec94f0c8611243ea9053091e3c7481056b592a65264a0c815b06760fe41c386b32d6a41844a6925d2f7e3dcab5ac8ab06760fe435996b512aa59dc40588c7091e1f74485868120d2567c3ac933f2682112c8d7921506c224a4b9f919d25d2571c8c290fb2cf220f4831549992a61f54a4c938b07f25062a4cc94f0c861124829908c9ee7571c4aa9677091e60c43a98fb72cf23dca9c5c95327161ac43ea95911d760a4ca0c8951118e202c35887d5208a25340ad925d2b8e22ac1079379305a382405d94992bb243743f787e512525d5c97494850912460c78e95a72cf23b9cb445345aad2083c9a24ebb8faa255475d843f31594e2e1fd895327162544a2b8f51308e25344a987d529754ee666e90a527714e2e9c58955053250eca0c815b07f6528c70283451d562542a1dc8ab2ae61acc1fd895328765064801880b118e1a5c978887b10ee2544b3e894d094a5014bee971721ce4e5c890848927ca4804b3c8783300550663599418a87750ec0ad924907f64e2ca1d815b24b23bec4a85259aae657ac5f8895319ba4962924c94d1df6254292ccaf128c243246b48cc9191a45b463c8bc915ba49548be92591f9249ac7138955214a49bc6ab895116f64ec47aa9249246e391cba997632fee5fac975937d19a249dc672927b1f5a5abc6c190652786357492290050faa4364bae8fd2a8774e2c6649573191a45b45f88c7917922b7492a895322fa49647e4926b1c4e25548528cdd24de0fec6ab8d8b12a22dec9d8814d308e510492492371c8e5d4cbb197f72fd64bac9be8cd124ee33947d691deb2071a0448585610ace640c797538b8fba1accacf88ab0d02254c48583fb1016231caf5938b287638c496795c709de4974a3f915b2cb54b3e40587dd1eb61ca434088ab26821acc99f89531216123caf792cf2cf155ceab989533106597ca69913b12a1620e4a9957331065fd499483fb2d6d620e9a1913b12a15fd6b2f89532ae65fd431b98830d02242c3ee848f11565c94c15880b2c2661743a79822b10744ec4a85573acbe1f744a9848f2ae6253c32198831e3a4082ab9d65f12a655cc3aa8e1b2d4239ccb92967aad43386cab993292d4242d44a64e1baae6254cb2f93290eaa0fb43ee848f1c365704c4d9798ab831d54ae087dd091e386c149958d05da0fb4a71903b29fe25347658e87101a1a043ee848f11564e84ae996e525e2442cbd590e7087e643c84a985ca86f1f74485868111564cfca1b980b1ee94cde340890b0fba123c455880b2e4a4bc4b08938b0ac25eac222843f32064cdaab9d5732652597c4a9970f07f2056c9b9975aaae71aec99483ed2cbe1f744a9957307f65a84bc182a121d648544a68823098e6344340970f11565f2c7ba815b06d6447c8ba5329acbe4ca43aa89531202588a810c94f1cee11244589020a6535c3c1fc965f26521d24b878eff2cbe4ca43a4868112a6242cc05951b2d225c3cb5a8fb92d6a0a64135868112161f7426387bb129a571415988ab235e4cec4118f749dff56ac4a697692b96134c9bc8950a653597c4a993291dfe5d6e340890b0fba123c45586bb267e44bcbad9509286e15842dd8853283a483a994d70f2b96134c263894d07f24de44a84eff92a2597c34088ab225e1aec4a9970f1dfe4ca44a783f72276644cb3e8ebb21b6253277fc3f709a6131c4a6967d12a15c3eb2f87dd12a6123c35d933f2e1e3bfc3a495332b1a3fbc3c387852e713bfe4a9965f2e1e22ac35d95bd0d0244bcbdc890b091e3bfc4a9965f2e1e1aec8af953f0d021f74997894f115656f499f912f2f72242c24783fb12a2053477d96a7129a5d64a1b88a11e162314c448e112a925a1cbbe96b92f360fa41f59231243e0d441aa8501219a5e5c0fc97230a663d1c3d49545321a431277fcf592eb6542477f94370ac216ec4508f0b1e424dfc90755498d7622ac340980530ba584c42c95489c231a0448587dd091e384487e85611e0e569c429570f8d021f7435d88ab099a50dcb8788a09f731a0448587dd091e22ac7dc943710924d1c2b08fef2d1a1e04acf843f1fc5597eb2f90232c564eb44aa895307f2254485b95cb09a64dda85bc95111fe0fe43ea90b72a2e40744a85517a8ba0594ae395170ec239ccb1455178526545c1f694af31226344990880d1dd23cfca688efd31e1408eb1593ad2cbe254481186bb2385408e4a8962b0faa597c4aa895322760a4ca8b83ed20460fe40b290eb28ba4dcca5795c731a24c8499b51c38faa470cb5995cb07f24dda7dcc4451f72501a972c5bf0faa1f043df934b2226239447392e52cde1844b1650ed929e4574876562bac56254c47f85bf2cbe5a0c4a8816507420fe49d687d512aa204c45586bb216642341499221219e0f8cc8a892904de504ca4d85bf11fe504c3b486bb1156204c3ea84c731a261e4afa97a12f5a22ac2df95c713ae18fc0f695a722b64c4496997a30cfa5004a54986caf434c8496397a113ba3ed4c7f8f2ea9372534a4d91cf24ba44e4b2490112b8e) (ReplayFast.packedGroup 6 0x4d740a6848f0fba511c485868111564b6c76395bd10164f84c17834122e23dccbea8ef92d754f869ae81c52afe4f848aa543592a643dca4c89571202511ca1a51b997e231e456e925512a22deca20923724c23f2472397632912254c8be8bc92696362c9d890f7091e1f74a4c94471aae242c34091b92a5226a46408bb31faa4b6c716970d16ce491cba8923b2fd2632c68394371d8e1aecaa39293300a5594ac5959329564614277962523bd632ea4c895321ee4d2cc658c7912a22b7492a8b7b288246e4a948c8122fa2fc45d98bc927623f545b392472ea248ecbf492371c8e5d8c71692611f925224b8689a91aae362ca1b86bb19ba551c9498ebb24ee394c7fb917723bd4d2e4a883a1029a43dc4a994992696071c0e2919921ea5264a23895321ee4d2c247890b0d0222acab896110ac2604c8978fb70d021f7440586bb1d8e5da4b54933f09de57ba87ac38730c9604ec0990f7286e254ac09c95321ee0fe4a4c86811216202cc0988ab2d52123c3ee94470d763aec99f980521ea394caf79593129a18fcafa918ca86f1aeca8d9436a697255c40e8e3eb217202cc8582cd269647bc41e88372c61394e4a8814d041e394c196805b052607140e3935d017e5714b1e93990612550473783dd07d20ba4bb398a5048a091c95596e720923cb47268e45204943de87b94189de32554a9a8cc919a2337467290a5219235a4944571d9766254c8be9499288e31e47fb98f72e3a2d9ac7bc8ab31ed43de87b8ef1293240b40e3895328f643dc77889531cee253c321951b098e43b473a93f6a8f72534a8d91cf1e6e51eca4c81c7038a254c0df951b239e3cdc794919930cd473e4a98e77129e190cbe190ecb0cf254402c83a130ce473ca8780bb20ee3dfc7d78f9ca11b1f54a8d908ca1ef40b4a4c81c5038e26a487b833b2666254287bc955205a43dc77856cdab96134c86150f7a93207140e388ab12a6546c87b96cd10465f4ca6c56cda932071c0e289a92332056c4a883a1115643dcb6689532a3663747e290ef071648bc89c9499038e071487b8953037e546c26398d1094a249ca6c92f11fb144e64a691cf2272083c02d96c902f2580ca8791b3219654bc7944fd9a6c65f1a778d02d12aa3bc47ec894f293226a40e281c7233256d4a3d88b112a6190c224833b2656570c1f182930faa511c4a883a12d9a1b1402c968b30ca462cad0838325925604987916327b6402a778c7d512a63bc44a784490c86414c84652c992a20b9417492c926bd3f66a4c81c7038a26a419d933312a13bc64aa902d1de252643ea81c5038e22ac87b90c91fb240a45b34fd992aa254ca4c902d037e2b7492a8bb324ae5c4c4a88b7b28823f6463c8cc9227654a4b8895351aae429466e8e8d24ca5224713926f24ee35a493d8c8117e226a41d096cd2762056c149917d038a071c8cc8bc9248e5d4491d97e919a24ee467296af1b0641949e18d5d2486491468390051fee02fcae2820f00b658f486193992d920c24aa08173245e0d14c2b502992a61124321912b20a655ba778d499038e07144d4815b079222ac87b895311fe06fc77886c5077e0a4c4a883a122766374b66838b07022474af987690ed640a4c03973b0ae21a0ca8690cb0d321c449728325018a41fcbb352e5a5ca3dc4ae5894d20fe4eea87bcf3121ee44ba816cf8512a554d666e90a526f9535e56e894d15e251847e75037a76240da946ccdd25194d2e463984c9f8f14b4a4e5499a932254a895c8bb0cee44aa82ad0551e555dee225977aa93352647c25039898e63443ea86bb20714f3e26393cf1c113e164ab88ff1f095de6bbc894ca6c3122429593609de73bcc7e3934b1e5d3afe75f94d6a0db122483656cd84225b3281cc4490c86568481c580591561f54acf8681087e6012ac0d581261e4fb2a1bc749286d52664a994992a6a1f54358902d2baa44ec4a855d5a93254d4aea894f2c4e39ec1fc89530c861ac485990b1129a254410781651c1243b287cc80d11fe16fc48e90f8abab5264a9a90b1129a50640ad83f924ba571c3588951041e575447488e511c2239c35887d52b224494c7992e911164f32b13c6b12c4e462caff95cf0dfe5492a9ad4992a6a254c4a894dd227554d61fd949912a62544a9a9885283251749bb95c72b963a1c728947cb10b54d44a883fb2932254ca0c967d129a621472889532ae625441fd94192cfa2534a9a945d26ee572ca4c880d2d8551f64aa848f0fba1d54a3e84fcad87571c35988ab118e4bc487396c309121fc4c0c58858416255424787dd0eaa2404c428ef5129e439ca48945aaf3f16fc48e979f27953bc62df9900aa6b25441fd94992ae6254ca9a967d129a3bc473f86b30b7e247446396d09de354d4ab9895312a20fecb3e894d02ca1acca4c85bf103a24744638ef121ce4b4c3f89818a5a71224969915b297e60840f655358d6652644a883fb2a6a4a04ba2894d308e059c941528192a21acca4c83fb250254d4ab986b32932254c8428f772fa65984463904b1ff54a064a6984702ce4a0aba2d573280954d6a9a89552ae645b46468bf118f22b7492a895116f6510491b92611f9249ac4a997132ec65a4cc1e8cc92fd649c46c586b322fa2f24a4c8cdd214a35a4b3092831162059c4a78b671df653ac9d89745129a2bc4bfb90d928c24bac5d99280aa6b)) (q (ReplayFast.packedGroup 6 0x40145b397f721b13d56a048d8b1eaa3d82bfbd037247553aea4c9435037e2fc44a994eb2fed51164a8880b115650248dc9445293250d44d48f610faa1accac881bf12a65cfc5f88add24aa2ecc92b97132ec63324bf58d8b2d4645b46468c791d1a3f249359693307a511c107935119ba2554852926f199226a42cd8fcd25d633446729898a6a347949a88f5509122bcc7b493ed27be3f34acf4f55841e5264a1a89a90faa46e43599591037e22ac4a9973f17e22b7492a8bb324ae5c4cbb18cc92fd65a8c8b68c8d18f23a347e4926b2d2660f4a2393511d0a122489a8f691eaa4f7ca94959f817e4bac6838ef0a813254ca4c9409288e5ee6bdc848f0faa1acc48588ab2b3e3d6cb9f921125ba483c21f84ef0e5a18fc2b08fb72b261e9cb8c5409a8122bcc8dc88c712aa2fc44a99499286a06fc56e92551766495cb89976319925faca9a8cdd22da323463c8e8d1f9249acb49983d214a49bc7b087d50d665a8c8be8bc91352511c86488ab10165cfcac88d69309244545b38fcd25d6334467293b9265e3d5cc69927b12524494974913509123f3c7b4923b2b8e436480292452f02360c83293c31abe4a3468380bf2efd4cbe6b490c919ba46e48b68c8d17e231e456e9255293250d45d98e8d1f9249ac4a981bf24ae5c4cbb19693307a49bcb51917d179226a46ab927724f65abc6c1906527863574922900521b240dc91d5115a93222ac35989530faa5cfc40588c7288e112480b9115265e44ac81488352f86164cc26906b1edd50268dc88c712aa2fc44a99499286a06fc56e92551766495cb89976319925faca9a90a51ec21f5435996a31352131c3f894091252634c92097051f9a614c9dc570599ba46e4a4c9435037e49047e692eb19a233945b38d69219245b46468bf118f22b7492a8bb31d1a3f24935895324ae5c4cbb19693307a49bcb51917d179226a46ab927724f65abc6c1906527863574922900521b240dc91d540992a65024a1a8293293206fc4d491b9288e5234b82849926c24c848ad851d12a20bb49ef903301da03c4c0e503792a22dec81b52418faa443c8144f61a932254ca238f61248246e463c8c8d17e2254ca4c9435037e2b7492a8bb324ae5c4cbb196932c865fdc64092eb252645b47468fc924d660f4aa38af1129a33744aa8cc9214a334467293b912a23d5c9d887d51b1646e446394612d4633744a99499286a06fc8be8bc9176626a45f8916d191a31e456e90c922125d745b38b7b1ea649f47de524192a6526492094471ec14906405943512aa0a4c4a686b3293226a44a987d52482241c48192910676625c891872b0e5a4494aeb933ca52349048dc86b30faa564463c8c8d17e2254ca4c9435037e2b7492a8bb324ae5c4cbb196932c865fdc64092eb252645b47468fc924d660f4aa38955199233449dc8f57219235a493d8cdd19ca429414988c7129a5a8c0e389a9288e355cb578d8325224194b6893c32246357486e92451e6240148148f1ca483526445586b312a61f54b9f894d098e231cc2490c902b6511c9fc924121ce4a141c384892f5f5ebca1e524192aa31e48dc8c8d17e2254ca4c9435037e2b7492a8bb324ae5c4cbb196932c865fdc64092eb2526332466893b922da3a347e4926b307a551c7ab8d572a02337467290a5129a518457896a322fa2f244d4895120722dec9d88b671ea64904aee4f6192161f744a686b327f2567c7b08f5b1d0a461424c93610f421cb432484ef1cca1e9caeb529199ba46e44a99499286a06fc5f88bb32c865fdc9758cd119ca2534a308af12d4645f45e489a922da323463c8add20722d9c4a88b7b27623d4c93e8d5f25224a3c8a84e3fa1862542b51c9532d46207471f56a39cf6254cb51894f0892190c3ea9053239d5a8e4aa91b917e2254ca4c9435037e2b7492a8bb324ae5c4cbb18cc92fd654d466e916d191a31e47468fc924d65a4cc1e90a524de25445bd94412a524bac66893b91eae4ec4b5186b11cf645f45e489a9288e202c4638d692162254410780bf27be4062858cd07216242cc9218af329725e045b3927f248e5d4491d90d9251a357c6b693c91b0a453c8448fd11ad2254ca4c9435037e45f45e48bb317e246e48b68c8d288e31e456e90c91c2e640489a961a9f57355c8648faaa03323fc80c56a3a3721ac43ea94351cf652640df891d12a6511c4a6979f2d46131c3f8960711c2502446392e71d0a12248818f149e3b3c7486c54359f0a254a833c6550cba419a80cd90131e64a1278ec94f12a24ec45bd894d28c22bc45b38bf115ba2ecc91a50f789324d828dcd1b921ee3c744a951b9a1ee46e4b768953237244ec4a851b9a37252640df895721ee254ca23881d203146e68dc895321ee50d491b89512a3656aca1f894d218660c482397d32f7548dea1a91b90d76341c5f8895115ba49545bd9441246e391cbb194992a5231e46408e2d24c23f24a44970d038a26a45e4934b1b1605349d88d6921ee254cb978cdd176645f45f8848f0fba5264a238c7915ba4324485868111563f5496d8ec7267e59dc4058b67218e491cba8923b2fd2452c949928919ca334cb8e98f7041e0cb47429185226a571c9ef8f872d7655a457980ed1d1559de24787dd12161a04455967722e256f499f912f1f6e3be49b19754a37343dc4a99435237252644a882a10d76) (ReplayFast.packedGroup 6 0x4ce4b198fbea5c759e43638455293a1c7c298852b21ce4b8c97485671e1e248c48a8e5f21f55e264aa978906f548b6916848f0fa2190c81a90531dde3be422593932a1d48b6823922d264d539e3e8875329ce3eda857c81f264d448e9fc9123224940c6494895312aa123c3e88f13121640c4a95868b0ac25f0c7df90fd105e20e48575789aa064342887d10f2add4726463984ca2db3374852916ca11b2554485908d239147d60e380b903c93a7e4a78e9f1d2e110c8fa4e4ba9320e540908e4b21265e228aec569115a231c3219167109e122424192c722ba3a7c74b9680a3772c2458385412376231c40598491caa4ba4aaa869912525082b63c8c73092202c5848b07237644d42a4854b0a825b1a8b6d16d307963ae646974d31d55a66463984926c6202c3218e550d225196b65915c9df70a4c263949921ee4c8417687d721e14fc610783fb017e4fc477d982d038a5192b65c5bd2d953b4ea8d894d221e411ca8d90172b4a25343f691bd124e131ca4c88c70d2e443cbbc8ed3309a5a64a8e8ef7313a5ba4797536ba38a546cad29405929a1fb4a8d8927098e50149b590e30d2e411c9f3933520ce43da880c80b124e25344639779220242a497451019016249c4a688c70d2e5de480192e92cfe1e5c91e50a98f0643da740c7d5280d3d664a684c70d8a1fc47ac4e7f8ad2190c2638e7f1d02110c29690a90a0a1f343eb8f4d220221d443b90872bae4dfc85d920a9fd7253426387f12ef2231c1499499101661249b1912525d2439c87b8499293a0bb4be384551fd643c2b3cc48f257e242c7f596792ea9438e34b88c7280a249c82390e2add35264bde90f705da43c2b80cb7b2e015f16455880b0faa1aeca4c97c50dba1b9439796e92c25488e91197ccb1a31f54c689920a54f255c05d80b9254e485c8758ef52a563afc8fb587f898e61fabe6c90b20f55c563f889552e2a57d44858753098e1f4424797792f9a3da490796a90ac2439cbd58fb71d1252727b4c8b312aa5c54afa890b098e1f4424797cd1d323da4907844b0c7e2104aef957b28ed5f3630786130c1a1844be652c1918e4b02993d0170fa25f0c993956eb0f705c40bd925ca06b1f44266903530f55d1eba394ad991a52b2be6c955091e202c97197cd28ef2554485880b1e5e4b8c33f94770f3e43f2abdc95523fa55ecae852238c86488ac75d16d31d55d7e8b6975ea38b241c8e24fc39f8648d46419148a4a7360c92950899b064222716cc831c59389e7139272b07b60f4937575faebe334a919d233309d48f691e894caff35fe44a658d9b1b22532a38d47112a55c56b8a8952afe70fecbf95731ae62254a917d22f12ad48c69188fbeab5323fc40982930d8a123c3e8950b2b524f42bf8d7f112161b14791848f27a147163ec88a923895a8e26391cc9e27255448587531e2546e6704925d2b8e3efe3e88953091e54acc518fe51f7d5cd6b9a8950a3532ecc56e8bc922fa46a2a73d7c3264d55e64a786432af14c9e21e9326ab531d5433c95a905da539abfdc0bb2ff555e62c99578ae032f248be9700a9332544a4c89531cb646e4b518697118e1fac81956a3a932254c89d8950a9335264b51856f124e4fa2846c56f124e4fa643d88c710164fa2a4cd6a32932254ca2388ab211a3a3434093572682242c2478e7d1d0a1844c81920e9d1b5a8c74688ab0d663fe4a0c89532932511ca1a94712b8e5a8c3088e8d269e5a441f181c513524a1471f87d512a25b3486182932ad2414411a990a9ff33fe4c7a883b20054236b51908d12a538fe05f8e3ea69f06fca23934f2f524a5a9a7c8ab0d663fe4c7a883b20054a5e47f9297123e12243089471269e483cae3915b0ac2404cae590552df202fc3b0909cadf325343fb852b2df13a36b51949912a6511c35988ab1d1a242cb8f935731e613d4b854e8dad46254c746908ca8e31224a384e8da37245b46468bf118f22b7492a9499286a2ecc7468fc924d6254c0df92572e265d8cb49983d2d465a4466497eb24e2355c7b68fcd25d63344bf0927716ce3f14359917d179226a4a2387d52e7e56444a890372b8e424491d90d91ef23eb494290c3017e341caaf8d5d1d8a530cc3893c320c94a164a996a3250a3a1435987d52b22546c3f5894d098e642422a90ef2fa64d927b6d49912a6511c321973f91561acc3ea92852e7e3db27e2c9531f8a5a8ea4c8953288e5a8c4a786432316547c2418e831cfe253c22488b127c6231c40f9098a3175a8c4a788b10d66254c3218449293250d43ea9053231640e48e78ef31ff2253479b95cb1dca45544a88055041e3d3ab51d6a32932254ca2397b8ad4725448dc9499286a26a4b518bf112a606fc56e92551766495cb89976319925faca048d8b22da323463c8e8d1f9249acb49983d1de25114b51895512a646e4a4c9435135206fc9be8af31ec2083c05f93df20da39fc46386b3288e5b444949081029a0a4c455911527d647949338355108a06a489691d29de3341c77892eb2a522deca20506da372231c4a987f1098e41b476c537da86a46e4a4c89a92d4625546b48cdd17e2254c0df8add24aa2ecc92b97132ec63324bf590a526fa45b46468c791d1a3f249359693307a49bca048d8b22fa2f24a7592eb19a233949dc8f571eaa39fc7418fa124f6493c7e89251249a360cbc09245222a))) (q (q (ReplayFast.packedGroup 6 0x1c4caed95eca5c748cc1f68bc912524b04a4c894f12a2254c89d816507f233744aa848f12164b8c10797fb31ce60b44638e2704be3fb48aa925d2b8e54ac818911f0ae64be2713cbf115ba49545d9925716ce3f2c92d916f2ec6254c8be935b2ce6573466392c12932253c1fc98e730b24d4c7138165071a231c362820f12aa242c24787d11e2643246ab8d6910160dec7fe91252e5e4f44b63910d0d0647f48dc8fbf288e571c32493df017e341cab2927b24be4b04a4c838d12a61fc4afa90e7223a5eba92fcaf31f9e48eca568ce524be562cb5792531fa24944a5a8d7f2752558467893af04f25332971c95512a6254489d9233129e4b04a4c816507f24b8cc2c880b077659a2971c955129a131c4a9890b1016231c9715233a58252644a7838d12a205941fc923322d261641a283472f1206fc0e39155315201640eb81d1299e523c7d18129228a3dfca9c578992a24b044a9913b07f252649199169129e616441198e72f12253414981652be257d426388c72c026342c73d2c1068e0d141fc94992ff6639abc4d2c12932253c4a883f9246661641a3834522d20e841c681652f1206fc0e39155315201640eb81d12a72390c7d9948eaf13254c4a8913b129e526491992c107f205948b4895530b2208cb34c94d2bea131c4a9890b091e231cc2496012cd2628a919c95312a2253c9609499227605941fc923306765e24132825f22aa4f3cc4d89550fa2123ca818fe92672548c4a6925d0dce38babc4d2c112a625440b29499129e0e3491998652f1208ecc1c895312a24b04c4d81c5038e05941fc833b210239ec48e82931016526411d83e31ca20e3446386c52be61dacb51820f2ff64c0cac796670d3240fcb1b8833212615cc45181232e6a5f048898e36ad4752644a696a31fd55e269609499129e0e340b2986507f20cec36289550fa2123cb97910d04665e248aa97fb129a4344875921325661d64c1250d1929e526411991550076511c4aa92c106760e340b283f921a258bc3ac818f242651ac1af81d123a943de1499499129a131c3f891cd2ef243c479782ed21ed5e264aa8fe92f1148ce960923306f247dc960895312a244ec1fc94992466097c132915502ca253c46382930d9e416c99e8d69219209846838d5717e22b7492a8bb324ae2d9c7e5916f2ec6496cb0c85bf3202203470b913526f24974ae390f92ee62bcc91f93b11f623234c08916d2aca49ec9a28f35041e593c8528cdd06e656a4c5b8cc916f65dc42289353307654d4a56958b19ca5abcab093a91afe52d48448fd11f564a348d48087316a04c471198ccaee71fc407680f12ee64c6a99ed4992582254c4a8913b129a05941fc826504be45549e787f1101a247499e5233a3ee42948648d5712a6254489d8bf115ba49545d9925716ce3f2c8b7976324b65864646917d129e4ec4960949907f2337440588c71ad2385c9199447037e3f340e381c5179260448b691230792437479897fb129a2bc4a6b9461098e1fc491d977931d64d8ca9a967924ee332493d94ad19ca4ee4b5792531fa24944a5a8d7f275249148028b7b309d48ce960894f12a60fe48fb82932be253a41a283472582253c4a9895122760fe49a2894d1016059446393cf2bea5804c685123a932254c4a8913b17e22b7492a8bb324ae2d9c7e5916f2ec6496cb0c8c8d302245b45e492c1129e0e341fc880b02ca231c70b8d69214a0a4c8648d5722fa4ec466e86c506f6448c89a98d927e25fecc738d0704624aecab298390d3249ec66493532a6a562cb57923325821fc498c931b0a3a3972919caf31f9e48eca568ce52ac24ea46bf94b521123f447d591a5a51a2dec8d458d9a26a2b7492a8bb324ae3f2c8b7976324b65864646981122da2f2485290c912a645f466e894d15e2535cc6c84c70fe2439c91d89dd2ef24694c75974d16f64d8c22a9535246659e493b975f199249ec67293b9200a5abc92293a91afe52d48448fd124a22474be398b6ac0325343f88e1712a6571c32481ed22b65804c6c97f92082159c8f285ff122a213c7889842a5c7385c4a9894d0fe25de49b1848f25c553a64a8895322764b040b283f92d4e52641c688c71016593c14986c520b60dec1ec8e7b2be60e6c1cf83dd0ed625847ae831129d22474960895112a644ec0b283f9279e1fc499e9379064603b4bf354e9929a4de492e832329d2571cbf396fd21f2039c22891e90e761c8299ec9530b7e640499e977922b6425c87c51f792a6254489d92c102ca0fe4a4c895523ee099412f9155279e3bd41bc9502a3ef254c4aa890b091e4b04a4c894f071a254489d880b118e385c8fb9447038e071487e90dd2ff600ec4a697f91d32131c3f89779228543f6960895112a644ec0b29499129e0e341fc88c71016385c4aa890b091e1f44789837b30724344341875921fa48944a9895512161f44247868321fa4b044a8913b07f252644a7838d02ca0dec868875927f2231c4058e17098e5c548738fbf041e5fecc7394072b8e4f7cc8c8e4f08965934a4f80f12ec148964a6820f2ff6639c9e899191c9e3efc91295c727be0bccb2692ab1e5a474472080ef01d60b628fbd2c102ca52644a7838d07f2231c4058e1712a62554485848f0fa24f3cbc48345068e4d144a687f12ef24d8c9714ef592a62554485848f0fa24b04a4c8ef523ee) (ReplayFast.packedGroup 6 0x3cdc72b8f4d22aa507cbb2567d92a2254c89d977925820fe49a9833b118e1b14919967d26f24f3cbdf8e7b12a64b0419d97bf05260f8cac498b6a79f4b040b283f9279e1b144a9864312aa1f442478fe53146405ca8594e7254d47fe4a98e7b103a62dab98c953202e511c96083f906765264463864312aa1f4424791792e62539c341823323fe4554798922cb16f405cc5b8e7131255de6960895312a24d4c19d949922d2231c36292330c8625343f89779288e06fc77d8953202e190c3e8848f2e625d6499394e730fe42bc9e24efb92aa3beca468e7b2872443aa46d08112525232bbcd353118e48cc4a687f1098e4b0419d89530c860fe47ea89552f7e5de487c5353a582254c4a8913b07f248cc9a995f5293245fc87d94310c864c84a2381bf28e261dc6648bc915ba385c5b28fcb2a520a4c6ab8bf1176633748528add24aa495c5b28fcb24b645bcbb195cd30fa341cab290c91ad249ecabc9017316e45f436288c72376612490e8b7b248e5d4491d8e2d28ea54d4ac596af24a63f4492894b51afe4ea4ab08ce52e963f0c8308af2a6a743246ab923312a6190c990944730ee332466e90fb214a254489d8bf115ba49545d992571c2e2d947e5925b22de5d8ca9495cd30fa526496095f52862341cab293532a6a562ca8081bf28e245f45e483f9202e55e446398b71ad26124b57921d24a62dec7e8924724a25d44ba394b4abeb48cc4a986432642511c87d8e17115a2534a38829310164714afa8e7f2d32515a990ce172466254c2b486432582254489d816507f24c8410791f526f202ec86e975722ce12248ae88ad10164c528aec9532582254489d83f92642083c0b291f526f202ec86e97572466385c8ae5315a5c24c5474f96c8ae8f35fc91d9747275145764a985690c8622b440592e10d8a457474e532192a648cc456894d21f60a4c321880b238a57d473f9320a5c3202c4a9856922ce4b8442784892589385e87d829312a648cc32192c112a244ec1fc94991c2e083cbfd98e7305a1b14c2c88c72d4e511c0e291551fda3cdc95d9471115a202c8e28699207e395443b887508864c6c3f287ef21764dfca328eeaad4f254c4a8913b1c2e639c96083f92eae48cc87d9499071a593c107982d02ca5a9c8b384891e9a3f5492e817730f60a4c2b488ad101654b4427868310fa4b1c79c94e91fda0dcc97c812d297a40441ee940b04ea0c448ee985f233e2582a74c95312a244ec70b98e725820fe4bab923321f652641c6964f02ca5a9c8b3985905260deca74839b073e617c7ae83112815385e4a99233129a202c26386430fe2231c70b977926c65b2c91e532192a6190c4638e17247a4d8cb65523d929a131c3f897790c8647148878691309a395491e87cd264143ee91989530ad2190c960895102ca0fe44aa87d1091e61dc485944721f64f3caad8fe51d7a41ea919d2c112a2254c89d83f92932253c919892907d20fac4de97870676231c89291cd041e5fecc16964d04be3fb4817880d1c9559369609499129e5fecb27823b07c60cec1c6816507f261948bc92a903465a9c0f991552c9a4adcb338e3d1e594736a4c92c107f21b148b483ed129a4734130826504be455482287d12f3d4736a4c92c122d2253426389bd07da0cec11d83f902ca1b148bc979f239a43c4162944f0faa410c0e8964aa24b4b044a9895122760fe40b29499129e5e1c463923312aa449410797fb305a5cbc12f9155260a49742b995c720615cbe4a792c107f2083cc1694992ff6123c3e8833b071a0594c3291792e5e08cc8aa9305279e497490b818b1c5e43acbbd5125a9324b0489282611eb22552892c95312a248cca4c92c12f0e0fe40b2894f12520cec46389550fa2123c4a684c722f24b04a4c838d101661241b1912523414aa6960839b29324aa48b0579f929a1fc4960833b2f7e5e7c9fd90f6af0f5e1c960895112a644ec0b283f92932253cbfd91e904be455492e92e324665534107982d1fda35a48648d5727e2341c5f88add24aa2ecc92b8b671f96496c8b7976307da45f45e4935b2ce65734c739859191a60448b6956524f642944de8929276233748dd8fcf258252644a7895312a244ec1fc978731ce0594bfd91e904be455492e95c72eae4f3cc684fcf95e63f3c91d98eb2e9a54d4ac596af2112202c960894f07f23ff4ae389532eae3cd43e8848f257e5ddcc188f2aa1133324ba58ce52ac24ea46bf94b521123f447d59701251947a69198d692192355ca4c894f12a24b044a9913b02ca4b8cbc393f11a0e2fc456e92551766495c5b38fcb24b645bcbb183ed22fa2f249ad96732b9a0fe4c739859191a60448b6956524f60e3446386c52c9e42944de83eb07d24ec466e837b237647a49609499129e254c4a8913b07f25e1cc73985925c648cc1f6917d17e22ecc56e8b671f962f249ad9673288e071489151e9a3d22bcc7e7923b31d654d4ac596af30b63324a568ce52ac24ea46bf94b521123f448d28faab0b74b04b97985b221947a6960839b02ca5264b53937922c23d7407680f101d20c4417091e90d320a2cb8b5787a4665e1c4059040af0f4b8c4a9923307da45f44a8913b17e22f245b38bb315ba3f2c9ad96731aae35a4494894f27624b041fc880b118e4494bc398d8a0834b044a684c712521fc44638ffd224a4104873915b293a)) (q (ReplayFast.packedGroup 5 0x3a5c1a283472a364714ab497f3129e190c2b4895102ca0e84107805b115a54ecb6493591f0a249c41192c12aea254c4a786432af2544c80b8f2b20ea1a54a3857f3a5823a5c1a28347238a55a4a4c95a31d1e5fcc7c2928b22aa25449a19378a38b254c4a684c71f0a1fb48e2895322023e1274bd4991d1e3a5c7c289532a364b0412c880b12a205941d09859041e0decb64894f2af222cc3218569202e55bca8e93592b4a1a5490392e1106a472274bcf8512a6546ca4c92c11d1e09647ea95a3129a1fb4263895102ca0e84c2c837b1016253cabc88b30c8615a480b956f1d2e5474ad2869525c26274afc967f052643ac34182ed23d5544ea898f2f11224eaa9acc94f08864d62a38c9512582208c9bc944728e2231c72a4e8fa5823a3c0b289509d1f254c74786432582405c9b588ad1f0a1fac34b86c5118e4c6c97098611016546c80196ff1caa254441a857328e2083cafc9829288e07b40bb9578a6d73e149b589529d1f254c4a78e8f1f0a254471a86c5238a396cc7394049d1f3e143f592c1129e231c34b8e8f12a21b1438d90e1041e5f4c1b991db0ae65f8abe9c80b25823a3ca4c894f12a25fec107815b1f0a5f4cbe297c3269a3822be2cf8512a65f149609499129e3a3c4a8815b1f0a1fac34b88c70d8a4c6cad1880b2d62395479d820f0e365f8ca3392ab2ff6571c92e966722a93a3e4a98f850d8a50148e2c64923895e3e7c286972f1e3a3ca2c4e97929a3a5c7e34fd592a63e149608fd507f246f27eac9531faa46f47c24fd59faa253c7c293372b46254c96094992dda50c4bf853379f0a254c8de92c1266e05944a85337929a254c99b84c70fa2587c7c2874929324b0499c95a33182488a99bd5a31f0a1d24a4c92c10fa2253499c894f02b64cdcc60d2c1293208ecc6053379f0a253499b8952ab473e14ad191bd12a5568ead1895312aa123c7c292c129320fe44a8820f124e3dec3e8953b12163f544a798591016639caba863709a616e4bba4f7b92a625547c28f7b0fd61d2434b86c5118e4c6c84655a392a6568c7c289550e921f444a992c112a20594a4c83f92f7a5e9448594f72bc6123c86b894d098e56ac911894f30b24f741a2834722aa55fc91855a39f0a25544ab874d1202568abdecf8512aa1d247c2895512a625343fb97bd2b06438a7c2c9531f0a4b044a9895122760fe40b2923326a65de410791f52cfa4b0419d8165293245a41fc86c5038a3fb4b9888c7288e08ec8bc91ff210224a41f1829312a615a480b820f0c8651c4456880b25d2110c74092c129323fb47518ea11d2a1c848e586992ff6563a740ce81098e2784ae497c309f6) (ReplayFast.packedGroup 3 0x4a98f8531c625427c2cf852582254c74783f923793a3e7478953237a3e12747d2c11d1e5264ad1916912a1568e7c28e8f0d8a568c493931b29324b047478f852b46546c130826504be553c8aa97beaa373e147478951118e254ca8d95a31cf65efc0e381c530c94c6e4a992c1129e15a43218f850fd61a5c463931b2a3639ecbdf9447309a2234bc79046b09b3e1434b984d1f2e5aac41b8ed0b0cb4b04a4c838502ca61941cf95a32c9e0cec11d83e31faa254c7c28293245e486c954958f03e6068cbfd803b1da64c2abdfd2c106765efa73dcf850d2e39ec7d396fc9d1f254c7c292c11d1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a00800a000008040002000000000000040008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a00800a000008040002000000000000040008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a00800a000008040002000000000000040008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 102, 157, 174, 183, 205, 207, 219, 229, 231, 235, 250] 0x40008a00800a000008040002000000000000040008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
