import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239464869)) (.fork (leaf 0x1e61cc29833) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x151872))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d418)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf15db256)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13a844)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf37c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x114e22442)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x610a212422843084)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xff5f73ec)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc758723e)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x144681286))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x110619268)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc78881)) (.fork (leaf 0x1a22c448889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf95eb25a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbfd782ee)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13c8c8)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63cc6d8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11be3026e)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc33857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd9dac248)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbbd702de)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13b846)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5388)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x117e2826c)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1025fd3f8)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13666527e)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x146685508))) (.fork (.fork (leaf 0x10c145) (leaf 0xe05b924c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2b44682d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13583a)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x12f65727a)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1922a444809) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xeddd4254)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb2d5e2ba)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11fe38270)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x132834)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xd259d338)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13b66f280)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 94] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc39867) (leaf 0x142854))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd7da8248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10c611266)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10f18d) (leaf 0x149862))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12c8a8)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb8d6a236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x125643484)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x104a07) (leaf 0x14585a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x128820)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1de2bc558a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1368bc)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x130830)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x120810)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x145683504))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdedb624c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11161b268)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x5)) (.fork (leaf 0x13625c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfb5ef25c)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12d653278)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a824)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11de34270)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x106605262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd0d9a244)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13a66d280)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12964b276)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043f841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe7dc838e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1378be)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1035ff3fc)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x121892)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1376674cc)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63cc71873)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe25bd24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x6a054)) (.fork (leaf 0x10e195) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xfe5f525e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f80e)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x13165b27a)) (leaf 0x1da394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12b826)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb4d62234)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10960b414)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd45a1246)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x141852)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21d439855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x124818)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e41a)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19a2b44680d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xf25dd256)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb7d68236)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124e42274)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1f61ec3583b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe3dc037e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x115623444)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x640a813024043084)) (.fork (leaf 0x110197) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xffdf83ee)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc7d8830e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1021e43a859) (leaf 0x144e82502))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc5588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x110e1a268)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023e478881)) (.fork (leaf 0x12e25449883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12e8ac)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x12c651278)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeadce252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x138840)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105e04262)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122814)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1408d0)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x12589a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10ea1b)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12d82a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x128649276)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f879) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe75c738c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c678c7)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x118e2a26c)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x102dfe3fa)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x136e664ca)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe0dba24c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x5a034)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc4581300)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13065927a)) (leaf 0x1da3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13623445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xee5d53a8)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11a804)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1398c2)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x108e0a264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x123816)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13be70280)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xbe15c27847)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10ce12422)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19e2444788b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb9d6c236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x126645274)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe5dc4250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2bc5582f) (leaf 0x63e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11762726c)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x101dfc260)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x134e624c2)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63dc798e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x102145) (leaf 0xdf5b736c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2b45582d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x111e1c268)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7)) (.fork (leaf 0x16a2644a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13d84a)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x10114b) (leaf 0xecdd2254)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11ee36270)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f86e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x107607262)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13ae6e280)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c6786f)) (.fork (leaf 0xee19c2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1348b8)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a224446889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf85e925a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x11d88a)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12a64d276)) (leaf 0x2023846f8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11ae2e26e)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x103e003fe)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcdd94242)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e638c69873)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe2dbe37a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114621440)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfedf63ea)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc658523e)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2444688b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf05d9256)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x122e3e272)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x109e0c416)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd55a3246)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13d673282)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239454869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ae0e264)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44888d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf1ddc256)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11b806)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13a8c4)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1f61ec3585b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11562326a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2402803004003004)) (.fork (leaf 0x10d197) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xffdf825e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc758730c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023c4768e9)) (.fork (leaf 0x106a0b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdd5b324a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x110619430)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023f478881)) (.fork (leaf 0x340580a012223846010) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12e82c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x12be50278)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3945a875)) (.fork (leaf 0x18624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728e3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11c63126e)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105603262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x140850)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3945686d)) (.fork (leaf 0xee1cc33837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12581a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf5de4258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13b8c6)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043f87d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be35c678c7)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11862926c)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba15422815) (leaf 0x102dfe260)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x136e6627e)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144858))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe05b9370)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12fe5827a)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xee5d5254)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb355f2bc)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x139842)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1328b4)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xba15426845)) (.fork (leaf 0x1d22a452889) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ce12266)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb956b236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x125e44274)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2bf))) (.fork (.fork (leaf 0x10615d) (leaf 0x116e2626c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1308b0)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x120890)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x134e6227c)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdf5b724c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2b45588d) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11161b434)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x85)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12de54278)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11e635270)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x106e06262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd159b244)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a66d4d8)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45582b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf7de825a)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x11d80a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x129e4c276)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x129822)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11a62d26e)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x103e00260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcd593242)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x137e6827e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe2dbe24e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11462126a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x72064)) (.fork (leaf 0x16e2644b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfedf625e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11f88e)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13e84c)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12b8a6)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c264)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd4da2246)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1418d2)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1d439855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x133836)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12c828)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb8569236)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x102a03) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c124e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13683c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13225c4a889) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1005f93f0)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145683286))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x12689c)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x110e1a432)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c460881)) (.fork (leaf 0x13625449883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfadee25c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12ce52278)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeb5cf252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1388c0)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105e04406)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122894)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x139e6c280)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1dc33857) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x110a1f)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x128e4a276)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043f861) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe7dc8250)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668cb)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13783e)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1035ff260)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121812)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13766727e)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63cc718b3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12789e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5d03a)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12f82e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x130e5a27a)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xeedd63aa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb4561234)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12163b272)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123896)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13be704de)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd95ab248)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf4de2258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba56d236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x126e46274)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe65c5250)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da394668c5)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11762744c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1025fd260)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xca58d240)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13f84e)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f63dc79873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x146685286))) (.fork (.fork (leaf 0x105145) (leaf 0xdfdb824c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2c45682d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x111e1c436)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x87)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13d8ca)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x10314b) (leaf 0xed5d3254)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11f637270)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x15a29416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x10760740c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd1d9c336)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e4da)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xde1ac33863)) (.fork (leaf 0x1762b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x10fe18268)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16228448889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf8dea25a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbf57723a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13c848)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe95cb252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11b62f26e)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x131832)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xce595242)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13866927e)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e638c59873)) (.fork (leaf 0x1f61ec3983b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe35bf24e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x114e2226a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xff5f725e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2444688b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf0dda256)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb6565234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10a60d264)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13de74282)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x255c346452d9a360a3c68e452b8ce61bec317862c8a53166c2cc82508a3721c446445118b2e1654128450f8cde133a286c5cf1296171a285c559127a156a284c6b90d762322283c657117914164598535127a14ca281c86710de2322280c6ad12ae1aaa26dc64110aa1efa268c38b121e0e32267c6f30f2e1dfa266c5930c05132e2c988750b89132637d8250884f0a3c21344b580de12d445c449784ba125a035c06900d6216445c44c78502162c26f84d8898704a41c244b990b2210a25bc3050602095a254c88510a6205444d44a78012222c40c886d113d12962ef849c89471abc4aa86b2894321244b08844893f1ec43d98250893b1af435b82708937120c35e869289331cdc24c42bf8f121e0c46442bd857a0afc12744998e7609c224bc259049d01ae03585a488fb13e43d984d886f30da445e83791176218423e4495896a22c4066848781ea03dc12b447d8c7e1f9c3e0447985760ae4127424191721c44120871488ef22c41a08069018911d6458834100de0312156c2af055a093a1c3c6dd070d11ce69e8d4c85bb0b745bf447185ba2df2237c2dd16f511b616e8b7888d70b745bb40dd81ba2a4a234c0dd1521119e06e8a8e88cb0374546446381ba2a2a149c293150911861498a8288bf0a4c540445d852629fa22dc29314f90a5e14b8a6688b30a5c5324457852e298a22ac29714c1114e14b8a5e889f0d84507444d86c2283221fc361141510961b08a0888170bbc4f64321864227721fbc32113b50cd619a89ce86c70cd44e642c3937e0d8c16189b087d30d8c4d643e59156121a027c8ad009d0f363bb895b0ef50f261ac80e6876b1bcc1c3c7970ee90dee2b1892d0ac10d9615a824e867f1594272853a863b09fc25886e909550c665c8865717250b765b9800116e900e6073803901d90a7e13f86e70dfe22e414dc06900cd0a5e52d828114b90a4e53c84ff14f5075653488ef14d5037654382851511002e0058a37148d002e1b280dd06c228441af8a03067e27cc19089e303aa0a5c14d829f05ba0a4c0058d4b1a9225ca005c00b13010a4e149898e85bb0c644cc429f85ba269a14dc29f136d0a5e14b89c683ab0c744ea40dd86c20d7c1778321066a288c5128a13142a283c4ff8a0113ea27bc4ee89cf01ba0b0c14d89af136226ac4cf81d5133903764df80dd13710d965138a3486c70d8c4cd827513390d8e14d899e86c328141418a0686bf0bbc19f89f085df0d7c1b082ef05860a6c4e089c3137626bc4d889ab133e072c4ce4361866a27421afc32113bd0cfe19f8335063a274a19fc32113c10cd64e4800313950c864eb827f13b10c7614b82ef13890a5e14f829713690a7e16e829f13490b7618c82dd132d0c6618c831d1a92351c4b8431d801625fa18cc29313190bbe14b82c313650a5e14f829713450a7e16e829f13290b7616e82ef1a8e35144b742ef801625f216ec29313150b0e14b829b13410a5e14f829713250a7e14f82c31a8a350c4b642c3801625ea14fc29313110a6e14b899105360a7c6a08d3f12d10a7e005897685370a4c4c24297852e0a6c6a18d4112d50a6e0058978852f261c149c8ad1305002e454897480130024494800a85230024493800a851f0024492800a851b0024491800a8513002448e800a800f0024484800a800b001446c8006850b001446b80068507001446a800680070014469800680030004468800285030004467800284ff0004466800284eb0004465800284e322bc45588c484af22b445488c284a322ac45788c0849f22a445688be849b2204005424b9046002a124c79d0015091e3338006848b199400342438cc6001a120c661000d08e632f80068467197400342318cb2001a114c62b0005087e314800a843b1444003421b8a1e001a10bc50d000d085628580068427142400342118a0e001a107c505000d081e281800683ef134400341ed899e001a0f5c4cd000d0796264800683c7129c00141df893a001a0eec499000d076e24a800683b311e400141d788ee000a0eac4750005072e2398002838b001c23780048387001c2368004837b001c2348004836b001c23380048367000c23280008363000c23180008327000c2308000830f000c22f800082cb000c22e800082c7000c22d8000829f002422c800a827f002422b800a827b002422a800a82770024229800a8273113c0044137889a002209ac3e9001104ce1b1800882630934002412f84920012096c247000904ae12280048233090c002411784820012087c21f0001043610d80008217085c004410984260022082c13f000903ce09e800481cb04ec00240e382720012070c137000902fe09a8004817704cc00240a982620012048c12f0009023e0878000811b0434000408b82160002044c1090001021e0488004810b023c0024083811a0012039c08b000901c6044800480cb021c0024063810a0012030c0830009017e031800080b70184000405980be000202bc05b0009015602c800480a7015c002403980aa001201bc053000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x119c19a8a7108bd0fde0a98a9c87d30fa4232845d08aa29ba1f4c15315350d8e21287270e6a0fdc1b183e90ea513b627688b486df0dbc45e87ab11751fc667683dd19dd18b63d784e30b161362257c0010cee193c31644ab84fe12bc255477d917a10443be46e380021b8a03cc27f012a01e403347ef8166068c100844102ba07822fbc2810bed1fb613f807d00cd1f9613f8069054e019a295c0010a550cfe19f88b28fc3215c3d6884288fb0a0423e47df85ee243c17c408589a6161c18e406380c6021417a45ad85f6239417a45ab916a16b449785aa8b7f16fc07744c78f66131a049c28301250e161c288bc8b5316a445a45a78b4e22d229ec53d11650b7e16f88b88faf0004316428d851a209a3e0c7c111751f563eb88bc8f8f1f7c45e47178faa22f2225c2910895032606488b08e2b1c5c45c47138e2622e2253c79b094d088600082208983020445784c086cf1c5445c411185020442170c2e111710b8e17188b885cf0b9c45c428985120d9a172c2e51171144e14285128f8b09fc03340c3818622c2066c0cd1161031606288b0818f031c45840cb819622c2016c27500590e3e1c788bc871b0e3445e438b871622f21f5c28d07d505f60be88b282ef05dc459405d800601720b9c173116505e60bc88b282f705ec45944d98502136210cc00704311f0e3e188ba8f7b1f1445d45398a7222ca299c533116514ee29d88b28a6b14d445945a58f8e22ea242c2911135115e2d288b488a31ef445d439984fe12aa004c00908a10e4e1c98399118d10fe2e9850c807b00f424288b2866b115c19a8a531496292407e88b0866b10fc4588a2714560cd4509809d14291f7610081e08fb717f44a0860082eb05d445947d984be099412740b1816202b4127477b8eea25643bd47d38412011c073456d959215b456544db89b622ea3e5c009086e114223dc2750ce2124423d47bf9162026c07d80c68f770f0c48a83c08ea71d4c4de47398e7234423dcc7391a1d10fe21f8a408e6b1cd44f447278e4e27e2388c8b90c821e4438847b7916a12cc1f1c8b50baa16a21eac3e307aa231a38cc6410e310a565f1829517c91ed658d85d916391e8e619873d18691e8634b8695101e22cc01e88b08f3f15d40cf8271000a095a3cecb590c462d5a3cccb291636241c58e479397c61afc5f2478f9162031447480c28f13182c2fe43dd903a0f7445e477d847a0e3a3b8c12907191dbe1b6876d87b61b323b3c7950ee91d7619c834509920f3236cc49d0db209c23adc85310a223223acc51b1192214442346cd878624441dd45599162033446e80c8889b0f840a283c6881712043474389835e06b4127436189fa15621afc38911790bbe1f386cc852f09d423d4293916a16b449c85a883ab22d442b84e30b4903c637486e504a1037607588e501e1034618182ff118d02e63bc895d0ee9002e0ea875901ba0a4c1908a77052e1134205800b05de0d7c1b08a5714b2289c0688a131492279405c88b081a327b4500875b1426292406889f48eb7283c4fe8a0d144228c451b8a428817102c50e8a27145d1136513844d146229140058a588eb3054c55041d5956a2acc3ac8aa303aa2a923acc32114e61184234845982a62a7a190c4590eb210fc5228321089a28ca3acca55087e28dc51f443f8642289c517433585862862190c2c30816287a161c43f0eb21d6c19083350ea60b0a3adc73513d51d6639389fa8ea726e424989ba8ea32d940038b668e972e7c0028ba08e872eb433d8bae8e8331bc1ae8c6c8e7f22ec672881119c51ce645d8d0d0d8e342a39bcd2d052234ba227cd35001234da226c40b1442113c393835f13fd102e22687370e6a102a39bc72713f91cd64f288b513ce12d44584153952a054c54a8521152d054e4598153152d0c665c98319117a08fc5c847338992094433b87748e5722d442b872989d61692393c9f5010227da387cbdd17e22fcc5f18be517ae245c5e7470d89fa187426545119092212c37d85108dff215c2c088488dc708dc12f82208db722ec11c82310f791b6631d86968daf17542e9849c8dab16ac45a46d3916a21642d3439799860e5c66245e18bc6178428446d18e1e22e22d1c5a31169179e2ac82070ab9178e2f185e709390d9615883648d9f0bc408c82f68d9b08f41c246c9916605341e881768a6f14dc45946c790c622d2361c60b0c1e22c4459803b018d1b061e881490779028e04f80a3049d1ab61bb8375049d1a661e583cf118d1a3645c86410f0e1b9c42a868b8e2222e2335c7bf117519a666187eb1989199e3a4874f04e119963be89330efd198e1e18913077919861c788f10711197e3ca879b1191197611a830d05e5196e44786fd09a61dd2264c6fd099119663398250805f00bc45846578df619cc3bb4653917a0f641e04645959e2b9231fc5170c0918be1b483d9077518ae38c88b88c53195440d85008c4f0da4312c3db0775146e434851a8c371f644aa87dc8c2308e413845f789c213622f9ccf7051a33e22efcc33060e30d22e0c86910e214222dfc8e301d516ee6038c1a8b6f31ec1448c7c8b37345c2cd45b58c8222ea296c52d1a41166e2968d1e8b2f1f943f188c8898f145427c84c68af321b443288c88adf1f6c45e456b8c8a22ea2b3c58509b1158e35d85028a9320841dd45318d6a24b4359452f8d1e)) (q (ReplayFast.packedGroup 6 0x192435a4537926a14da4c0ccbb199925fe45788310a5a20ec22c859b08d125f62ea827092f72bec58749798d222534349497789661c6a4bac5d5097a172a4b9c66b042a169214bc47f052d25c627885d30b9925be10e82110b9925b632081df8d1e077c34b496b91721904430868a92d3055c1f083ba816702cc10080e692c322e425989008e23115c0f586d48d0722ec47588f88cff22e443087108c7f182c31f40a58d0619fc2d240a181420294127495b8c161474303495984a2248c14b4957835606a445f495589d2200c22849518822107c420493d870a0bc427f80810a191cbe11f872f05e124de30589298a2e181a493c1450c4924960ae815f06c9248e292852304a1247629383bc9223052412746338c66191c3eb490b86a2026c198461b8c3622f228ec51f0a3a0942484c481052d241645c84b110c224022fbc51d0bed240645c8641104923e645d85a50f7a18f4274827084871ef4121866a8b2f1e143c5859691eb1b5c24e88f389d2169a478c7a70f520942477c6370fad23b645c84b30b5207dc1b3452182ae0514459860b0a42181246cc635095d10863d388d8831f105421088408317062c0c784b691d71f9c3f4827091cb0dbc1b488bb11c7215c42148dd8c6e12ba037c06f1161236631c84ae91af0ef447c83c491ab21d445e422384460882469c031014a050c01648d18476088223bc60f1162028423b48cf835606a412748cd8302061425b48cb83ce07d4300437186e60dc4127417382e623d40ba48c58302061412b48c381660d4419841ff83fe079c0a081e08cc3198445e46c78d8e22ea460c03302b200b23c8c3450f2222e245fc26704d2093a45bc7ad0f5e094244bc7ad105b19343eb48279882310c2ef8c271812304a412c8b90f0e1a2a309c5170c16180a254c52509aa17ea148c78b0522184c25448239162033447080c6904322f420e81270709206603680c8902b327c65a446f991e318c237481398723132406c46b185120266078c22900f2fa45ff431986322f4a3fdcbbf17a51d465df8bd88e871d443a147f396422cda3d5cb2116791e7e22d8b0a8f3b2bdc585478995ee2c42224c44915c9054e0a98ac08e972aa4560474182a62aea39fcaa915751ce639c8cc7105a32ca39cc739105a32da39cc73f0e72209c648473f8e82328239cc73908de209463247398e6e208c62747378ace208461d456788d62064612446b88d62054608446b88be204c600445f884a1e745f5442586321d2c5ea43198632109422f846b17110c6618c8bc0884b1314212880d169d131626288091671131623188071645118e22d87fb1619116e22d87f315f1116e22487ab15cd1126156846315a10ab60a9845b15790a6e13f8013055a0a6a0a9c45302a62aaa04fc157028a056c3c488b280cf09fc04f8069034a019a223c571032e1e7a211c5230f520a0427c84e30acd0fa644b84c4845f108c117405188920142116c44704590b0e1618a3b07d21cfc52844538586114c39b8a3c8be717cc39c4837906e1ce2428c5f310a122be41b8850915b330466948ab997e334a453ccc119a1229665f8cd09147325c65648a1992e32aa44fcc590e4d22766188c46913730bc62348999862311244acc2f188922466038c1c911b2f7c5fa488b97c22fd2442cbdf17ed220e5f08bf6910311b45e542dd96860b7243fcb4505b921e658c8b2c90db2c5c596486b96322cba431caed1605217e5778b048017002c56e485b80162b6a161c85b0586286a42dca171459113e692844e88d3348c22744619a4a34a222ccd231a510c861908ac487ef0c84561400b8642002c563433587ee2ab2190c85b08b211a42308335064229d242dc3f71561214e1fb8aae889f349c227452d9a3214b239ccd090e71214668387388f7334143dc483b9a061ee22f9cce10be520de66f85f28ea733743a9483199b61d4a39accd90e6920be66b8734905b32743a0c82719191c9e635872688e331a423845b798ce16dc3a08c748b6f16dc6414827904a209c630874118e1209e2db8c7e904b312c411cc371043308440ccc0d102b2ff4409cbe70f3b2f443a5c319177911b65c7846c88cf2e342334465971611923a1cb8708bd0c6623587430e962e1418c8b948e971d2c5d147438e862ec216ecb5505b911765a9845c88ab2d4422a4751969a1092235c80d08d61d445a5879d16b51d463a88b68901b2cd4404cb1f100f2c243fdcaf50fe72b8c3d5cacd08c72ae422dc153154d114e52783e882a71cfc0a9846308b629b4526845282a7054c54c473f94721cde50b8a2886c726ac1b1447393520d8a227c473089e1cdc699444f889e34ea239c4730e7e1cdc698473f889e34e22f9c5f319ea1cfc67545f38be633fa3a9c75319e61cfc67447538be633f239ac73519e21cfc67347358be633ea393c7270e8231e2393c5b7190d11c6238874118ed11c62db8c8488df11bc3a08c7288df16dc640446d88da11bc18c8b9c88df1d2c5d5446d8e862ee2233c46708da0c645cd446d8e962ea2233c743176d1196232846706322e62233c74b174d11963a18bb488bf117c2328319172d11963a58ba488bf1d0c5d942dd85ba117c3ce8b6288bf1d445b8445d88e211743ce8b6088bb1d445b7445588de11543ce8b5e88ab1d445b6442588da10943ce8b5c884b1d445b543f787ee) (q (ReplayFast.packedGroup 6 0x27842cd87b9105e332466287ff0ff2232252dc0bb11691a0e21d8893147e22cc52188b481770a0452688570c1e04445288a531162213426484a9096e034431180bb015203e410c41e59176215c3d286830cd6079431b83990c3a248c2fd4a5989ae29245204a57879602240f8c0d1033207c40be803511610c5e45d83cb058e01bc14088b1116a28f442b87db145e135c26a84d3116e213452980351492031c0f780d0862b060c4628317062a1a62519ca331169291e28b853a94871874309405380de10ec44983f907fa28fc52b843b112610a4217805313d622cc0a488b5116200d451c8199033a0342029ca3f00de291c0a48a3d11761cac02987db09ae290a523ca3f148e22ca52bca59147e295c45a4a59916627ac39588ba94af05241408a4d1176215c5288a53109a132452ac61d0951294e25b8a3111a9294608887a5117a047c25b4a4f89520942526c113096d292e3d288731099014e02b805302f1292607b88b0948f22d430e86128a57191c2954a458c3a184a521c8b100de22cc01a882303de28f40bc819d01a128f645a811514792906458860b0c1e22cc01a80c6947f162445a4a3d88ae215c45d4a3b89da05e251cc60b0c1e05da51ac0890c3a184c0bc4a338b121caa518c11f02920442276c4ed117528be26a84c8945728ac01c86cf04ad28b63c98bec848b1a5c0ef824504e128ae07a807701d9067e15080a7069e27420cbcac91596065c0cf8256945301fc17840e182ea03840bb4a2581b2034c3ef4a2389fe13f41af4a2181f203ec4634223854608ec1114a1f8262095a50ec07d0fc9286e222843b10850d1619c83450cde1992229c0fd08a50c6e3c6835d06361dfa50cc28504e1277e30189330c091d0645b88ee889327944ef436393ca2adc4588363144e1d0432289db089125fe3f8897e906f1fc441b489f932e227a237c9e7132e11ba417c7f1105d16de4cb85b690a72794429474393321d0a232c99908c9119e4cc84669103266444043f793ca0fda19ac9e50669054e4f189e502a50c864f2832088d7278c4cc89e508d6308a212c9e51332278c212431993c627944cc83188f3f27944f1879e88c727944f184628acf278c4cc89e50acd117e4f189e51332117c5ff4a1793c627943a044c593ca278c2624a1193ca278c22442ad93ca278c156445393ca278c22942c393ca278c161445b93ca278c22d8b1090c7002c431485f8016217a406c9e51332278c40648af8fe222ba2f9c7f10be521463f888508ea71fc43a948318fe220c2451c9e7114522864f388a088e3265c2384727932e316c3934a0f93ce324a506c9e71929282e458809b0666032220cc41907ae0d5410584350011282645880f7006a0332503c1270221267e11d82f0929b05d402a817a8ddb22e412886ed0c6a1a2a47dc15d02be093a2f4c3c111f60f122f2c5e90bca09c2149c8b50af61754149481d9166079c0a681748a0f20741dd423f847e141a389c0cb11b60322377c64f133d0d9e389894d06cd1bb637686ef04a1211643a830f90aa2112184c309061e231a502c4b51169280e2c98877108125462c989508b9b21d427e85cc936b22e460585df1369216e45b885b04a128066668ccf0cd232c465c49ff93c62794156856d0c8927f61e8814d13f70ef448f83be93f31e5c3c049f78cea27d63c3877693e70f440a283c093e30a545eb8bbb178527be296883b0b3627824f6c5c7128617122c1c58311690e863f583a1117927ae30588b490b722ec42a86390cd5002e4f2885b13d62adc4f489df001527ae1fb800a93d3062455149e799120dbc64549e594d222ec2768a6a93c70d8c4584997932e22c24f0cd2b089d277e19a832093bb05341ec83c693b715b455249d9917a08f44ebc3d9070920d641e88350e2d0bbe17788bc9007200c400827093ab1ac42f3849c92ab255445d49d3846a0c042d640fd949603f452449d186720cc24e7c8bb09d2273631b866a9327264c45c40c1818202f416f49cb80922726018802c938f22ec13888f90c7a091c34b49c590ee107c17d48f3916a174c4794811916a174c27486d48b53204445d45059166203c27585048427115c10985a8841f083c2ad49c38bb224d22b2c56509e20dea4c8c49d1321270624e82710c7a1a5a4dfc08b02f921163d28844931f263c34b49bd87ba1aba272c41308050cfe459856509ca0cfc495853c937721642d449b98aca09c2318c6310fad176e58d85db163926de45a85d5096624d24dacc131367309c61e4935916a169c49a85a88587289c161447380da23121b1c473007a0d8a4d8cbc317ad26be6618803198926b60648053018906265648189159526ae61983131869190e6518cb8845722e432188a9045526a656485751595269e5798afa8ccf03bc36784868bbb2c6c2ee8b1c83ef30cc3338c3483d707dc0f58366934b13c42e782170ab5268e31581ed0d15268611d8384887f13c421f499f8c6a1f5a4cec1a3034a093a03ac0750125254e35789530d61266e5648571159526665c0856b1705265e62e879118bd265624380c6930f17444c349938c761a5c122862a932309c436c863b131f24ac34a498d89d21fa42284107896a0312080ca4b149204040838256931713641284989842a1b524c3c5d7119126166158c4093070f641e2404b8096234a324c49d04e2) (ReplayFast.packedGroup 6 0x146628c847a905302ac3f545e59636179458e44279166079c0bb419d8622109a0ccc199033a231a3f5c07b0f891d7604a8097049d1c366208ccd18aa32ec23884cd941a329a242c23d0b5905d603f81f0803710ec449801b0e1a0a040ba84c883fb1834405848480371d7421d88930e1a0a043f581fd08720fec1f983ed00361c3444984cc8fd7295412844cd8ef60d741e6879709ae0bdc08d84cc8ebb07f41fd83f307da10e4449801b11621bec32b878703ca15ac17087ad117507f6269828109aa09441fd83f307da006c0fe8a2f05c21eb445d470d8b1222d2328c8bd07b60e12308c11b1479183e45e83db07190e7e1cf87eb1179142e26a84d304a103a607388e901d1135e3c6878705c503ae26a80ea899b02041cc43f98b260eae43b884c863708fc2d642e18cee1f5c32686510b5907f626a828109a60944458856b0c6a07920f8c2f7121a0bd20f2c8b905ce238417040eb830e058c07541758c3a12a202ac07f05ed006e02a801b117210e4449878711721b9c1e6411b940a22c2044c8b307a2022208ac8030006095a075c60b0a3a17f2046c59310ea2132044c03b02e9015600d88b905021354269825100aa127c37388d880ab015421d84d50502134c128801b11721b9c44983f907e6022430e88b50b12216430988b307a222ec2d486730f0e18d44b088b7139e046a044c4d50502134c12888b9117622dc07588b50b12215431c88bd0dce0224046811f0c3a184c08a813104ae000c4a6860f0f6e20441e082710cf618ca08dc1df138d03ae45c86390dce03ac1c24115871e03ae11f80bb8cee1f5a037c1250709015621c843b1162006c4498429085e0fe41f983fd07f60ec41d18055140a1a3445d405589aa0a04269825111721b9c07588b90dce135414084d304a219cc3c386650c6a0f7445884d700aa22f41ed83d3099e04541ae823f0d4a191c178808100fe164c30e89a5023601bc45c808906be22ec09880370176095a08dc11109fe142c2ad850d0b8a22cc41488b5007607ac2238a34822b1f5c415883f0c560c441858a21118e15640f788b5148a22ca075c6730f0e18d43328055117a0f4c3cd8795022a0c44185874d118e001c45d87410d3603ac34b4115917218ac42c88b48217216422b4109810201fc38640eb9016201446440bb8e9e000c138406f917a047c08880e506bd0156373849f11b1014e040870c806f22e431c88550c55006e21d8893085210bc1fc83fd003601bc02983b103ca135414084d304a222c45178673006e022405d80eb00aa135c0858109063626b202ac8b50b1201540f78a4311650156524894d0236184c02a89cc81d722ec45b80d107a6237445e40bb817622d201bc11103e2135414084d304a219cc26b8a2f149200dc1408a2f09aa134c1288673000622c4075828104a222d408a81f50b1222ec45b86370e82215c38886d50f82087430840eb916622d42c4861d0c2500de08d8a09135a00dc459831b0a2e1d740758623099907c652688b3116a16240fe41e580a60ec4037843b112610a421783f907fa079445a8315116622c401a81f083cb217c45a87db062a183c45981e5075527363118218817702ec45d41099492135c0858109023600dc07548d590ae213242fc58911691cce1da87970cf21cca0f8c8b3058e22d42c48a390fb5014e037843b112610a421783f907e60ff40f883b900a622cc45a85890c3a184a3aec60b11691a0e3d6831683fb1874309405383e219ec14088b50b1207f416385890502014c45880350b1228d2029c11100a6045451784d509a622ec1288857116e213431b87410f8208fc3e7838483fb29340888a45117607f451780ba8893135c52487128757293408843178ce623ba18ac5890c161f6a163c199033a0342029c61d0c02014c51c41fd8b12079430787da83e30f040a488b30c3a07c42c488b483e3184c45a41e5811a02244a6817b015212da037c01b0876224c214842f07f20ff41d5806f1166079430e8613116907962c488b482db22ec12888b7139905ae3c6878705bd040633987d681771624044885714a2213425b811f11a901be14083cb117602ec1e58281116a05ac04480d100de135c08088b082d704440b5816d023622d42c488b101a2040c0f280c28177293452988b50b12215c05d8a51145e213205dc58901761f6a0f2c75d0c3a12a208dc4d714920332080c1ef141101be2c487db0c1607c2029c0351161006e21c843b112610a421783f907e60ff41fd805307560e8c66a8683079628fc18b89eb00360c5403788b50c1e22c401a817d0112034402081fd02fd01be5268111023612da00dca3f062e27ac45d83cb058e0b440378a5b154a0cd455b8abf07a216a445d8bbb05022b7c001801b003a065c5698ae914ae04440b58115168e22d457888570c12183457d85a71162289c0808a59142a114c39f864503ca1bcc3cb877a83cb1e2460f85df03ca132430e84a883cb2cc456f8449066a2adc55f8ad915d62b4c5748b0115f62c545958b3f08ba119c5e38a1510be21ac16e8881193222ec6058c491a262fe43bd81e519620e344ec8bcf0cde1e4c3b3879b111a2f6c51b85bb17e2118c44a8c05164e227c60b8b3b114230ac22a8c4108ca31545e1847117ae28345f68ca7180632ec4da88ad18a216dc5078ca31972333c41885f30a5a)))) (q (q (ReplayFast.packedGroup 6 0x1b9c526490d921a2f3a55acab5117a344c43e8d14956b344c20f8d14839b2c543cc418d8c460734300418b831606340684989843a2622559cadf0b062b82558c3d111ad2abe2668cba8cf319dc33c82509223054448847f38fe61d0a033c07d054e019a556c80910252aae40d864b0cf2124435848e785f2239c17d4aa9896e0a941744a15840205340f3809908760782509c587146e03f415646f18b520efa229c4530b0f284c04e8a148b0b16dc5ed41018de204021b8c5850b0e094214ec8b90f0e18aa144c3d1077d01be45e8371047a01ba07fc0ff053a0a22553c41d00fe0bcc11f8235047a121c55386b0952f01dc54b4a19861a1d2450c4aa7892603ba550c03d00761a5254fc8b101ee1baa514c41d14512a7618280770fbd2a6e2c487da8e1f01fc48c45e597e21c3c5f18be50d962f0c36285e5153311545928b3a952f0c4c3ef42a38546093a54ac2a514612466178891905e5156e10d855a8107020c12b4a31896e274c17b807704ad0f8e1f18a3085cf0b7c03982e688e3272c23889e51332278c39b8c5288ab272c22a474393961d0a22ec9cb08b921fe4e5887e85bb272c16e44259396109218cc9cb0631117e4e5845e952708f42984995916203844ca4a919172216434542e5864a0ca417842259172095c25b822505c9286650c8256951f046c1cc858d116926f61ec89bc8d6b0bdc17a835d047e1ad2239c2e705c608942394a8d917a08f43be80bf0709112e203844a8dd722c401a882289ef13dc31642a985521bac45c43ab8de60eaa038c2fb00e20bc2545c411083e212225cc6e709712a2644786f310812076459803b103927866098c2d113a227c45288af0a5a27842cd883b1062333465d84cd13ea31044138a878f46307a4d3cb290f321ed44d34a85916a1b5c2d54a83809a0372382c49d0db2120c4bc470383da1c1438182449503215c45a439f873e0e8412b455f891e157a53fc3d1029a0ef24b1c70712c624aa365cbe30d962f92539c51714e6247208ac3a102291c1e383870508a1260e33c84910d5524ae38387050cd51f5645e871712c61f5231fc7870cde1992317c57b0c3a2914499863e8a7b260c47b862e8a7714f4495853a94fb22d4258858d08ad29ee24785690ab91cce447816502c613543994115873e045253cc8bd13ae0f6453bc0bf071d29d644785291495275e4eb88bc8a2b05940c9851509c213dc52f4a7387a222ca538c88f011929be45e81290ca129b60fa860294d7182430c860294d322f41f384c294cf21e44204a6580fe0d4417849cb969207d45a3432193960c8447f8abe86430c8456b48ff95922b2c47f8ab694c72fec5fc82a90dd622e2530c8b510ae115a52fc8b71315297645d84eb0c82296e22889630cd50cce198833d0666231a08cc11702320b92261c8bd0826130a33ac675052d260e1b48982912f054444b4a5791620d0401d878e801b1d74006494f91761f044a787bc94a711040ab81e080730d4401c4a51954a1d2c4598ad315aa062455b873e9463084c1384a0f8c6a03c43eb4a0d813a13243ba4907987a30fc3d18c1f101121e615486e711711c06380866a83231b9c43c418d831a064425b487990aa212a435c87910d62c6c58e8b13120e2c1a4e6c8bb10ae19aa47ac7870dce1e02451c8b510ae1c42425c8431296212a450c8f511691c9e39388a288cb1c9c450445588aa11921fbc3f715ad272e1908ad89147283445148ed941a32a2236c4711872314a233c467133211b45e6461588ce2f222dbc467178d11c62db8a0e816f315c23840b5816a02da0fac61503ea22c230ac8b30c2a22d246ec1bd139901d601080748e8306c43a0485b90b622ea460c8ed1169037e2c487e081af044c518402581be009406b8822912f025c4e546ef8cda1bba397c41f0e5d1bde37b8896915321543d288428ee31e9c46e468384ba230214dc8bd08261dc2006c00d0535050e0238142844709641b582228aff1bec3414519890214621ceccc3198a0e5c1ce436786ce22e2256c57f095a12ec1cc46e5834a02d415a87ec88431b9421042278ad622a4113474b90a61d2a40cc81911610d4e2bf8352949b21644234a4390ee211a51fc36b06da093a51ec589108528d632088610e3528161b488bc94030534459430f8dc221cc18749f598aa11c24e6c9cd1175273e27b89b8816f02dc12749cd91d613a43e049b989c613622afc5690abd168e45a85a308ad0d4e25880a2815f0d4c19840ab815602bc127409d813a22c246fc0ed11be03ba44fc89f1141050e04b8143139126b61568a110c8a062455b49a5987a25365078c510b6d1fe63fc8cc4928715a44dc491787b622f22c8c5910b1e0942487c8bb1932328c65e88ad115e14b44f0859b10762804418490d97c6245c5f24813902611ba474c5170c3a180a32cc6750cb123862e5893b0b91052e10080ec828f051c0a5824e8e271c4c45845a39286168a46ccb070f6a2c3c592438b917a0f6c1c5890f0c1d114e4588a2708a501d6243807482570e14095838c89cf22ec273866a90bf1bc437a825081471bd425f83988067057c006825d0066028a41fc88f04a214a426985fa872703e407d8393090d1e665958799160e2c3a32bc7870dce27dc32b825090571b9c4fa45dd86d62342051c24f014600b22edc5db0bba09c21cec39d118d) (q (ReplayFast.packedGroup 6 0x20c42f98461089e11be56c882f1996326440a41f7901211bc0fb881295ab2eec4dd4a75854a034417b43b1884629d209bc8bb07f60fcc21d8593087210a41d883af026e224c4598855159e22f41e98a5511621e1c1e6809d09a622dc1d5884d0bba1904337863f15be22d4568858f05c208fc34d872f00e2006c5758aa1049e2724069867f03de034457b8abc8cff03340638823023619fa568c4d30a16248c27b4acf8f4a29c2563c7970c7d21f603d80ee892b038424a42db85ee0be443e823f0fa90b5e45882d705b61014510871294eb10842854a15985a3102507c50b091527fe11f866083372b240cd8aca93771d443c98ae4925f134c24547158f0e0a74497871492c72b9c564490f998604546624571959215c4565487f91da243a239c8b9068211ca037c013001e01ba006c013002a00322cac6730366283a28ac1b30b2a1452019c011001e00ca233c87f08cd0b7616e8466910321fc440489185ba2202230c52d08c1116629684588bc3178444849478bc2306246ec5e1182d0fde1fb8ad086430c84568445d968211723f2cad5159d107e20f887d117912d645a87c50fca12d44dd88b8828f02640a3482d8de629d22c5c9470b1507ae0f588b88d6b07c435a463b8c7622e23d4c9ff11711b7e36f882c8e83069c50a45f7958e22f22dac963117514be1e885a90b6a14ba0e1c1c311b9112622488b080eb007c03a458f830e1d02135c67b04d515f63d4857c831b02740c644d189a222f206bc36d01ad13ee2c787a909f617da4cbc997136927e601a80f7030a010402e467581ce02cc33a448b8f0e27e20a3c1e7028d0a5e2458296963b07d40f385fc920f227c6208906936721ec30e89b2963718742bd8606963318742bd85fa962f2c943d54a519442208a4c0c8a5130127b632287888b3713346518cbb1972333466488310b3526ce27e89ec935326cc05b48db953e12da0bcc17b11b605e2460ca51159d1b0e458803b0d86031c0f38602828f051c3ee42418f6a2c92109c8b50482162c10988c08f7302043ef41f7933626a40fb459b8be620bc29687b908c2166c227474986b22baa31dc63b0e920a72588c2a514ae0b442d647838f061e543bf4b0d8332095a515c07f126a124c1788a2b047e0a1424e86b09617080c0f044c180da095a1f4c3e909812c260be84ed0cd52c1604085ce93cb01fc10480e880b301640624183830627924f1c8ed197515f62be89e2960732ec05b84cc95af08fc48c4a2d945a2b5a57ccbd715c9144e1a8851295ef0c2c57ac311118d2bbe59f845c95db330c1cf8cc48e9f0c4c3a748d191a2093a4cfc411049e11e44cf4ad395a62b3a575c2bb0a252ba603b831305e52b9e2238aca95cb2fb456b44bb8076109a255c4bb09552b8e3c3850b07992b8639f864495bf0d7419286648fd300f401d868e8a2701ec17844f589ea1fa427485d30a2502c605887ea95bb191457e4adb8c8a1e724d5cc33186a26ac3a74ad98f72166a50ccbc517ad1d3e3a78a18959b1e743f94abb97da2b5c6094ab58af22132141cac91596065c14185709567309c4d2445596761152531c64515fa2c3a50fc2fb00e2287a483c9f5114a133465d8ccd106227ba3e9c07f0fa502d605a81e08e872a944598c3d120e26ac4be8807032e1fec262c4c50e8502b6056807b01cd26064c087388acb18742b249ff8c8221544d149e799862b3466242b9857217724cbcc15184e241c4cb8c3c93cb07bc0bb49e389f626e2341c07711bd178e02380970d0512962f184a492ff25fc12741398b7e04e4074493580fe03a233ac6230bf504e609c8a20884b122c33a4295863210944038295177508ce3fd8806846308cc118862a83d722d425981eb12691f1e39d8366857f0afc3e34729916a218439448e99636176458e48c1918209c2323c59311d111be2378567183e1e8c40946318c8e18c24f0c2b30676242a368c6410da1272e45a886109d6168a475cab7142e23aa416c639105925f6619830d186923ae32289db0b0d1f1e32f87808b1b047455d45718ae215d41384217917a23ac3e3861b0c9613d4138420f842e083a2c5c58b0b1a1bb2017c02f12f926b618c8806933330cc1858c34932f177c604497f88f21b8a41dc83b0b35013e249804e8e6f2ad44f045879566161c4d6447194c62acc2c3847088df298c2c38ab3139611bc4cc89e313ca1cdc626490f956a243a1b1c58715660d8a3f8cab30b0e27fa39ccab512fd1cd65318ab30b0e272c3f889e513ce265c4cc89e30e721cd2403ca63100d224653188908b77298c2dd41538b0e054a235ca630b0e2acc4e5846a8633161c55983188f3f161c559879e88c7161c55984628acf298c55985871396159a50bc587142d13162c38ab3098928462c38ab314210ab62c382ac8587161c16146459566191222dcab30b0e116a431cab310c5002e559800b15da2c12406ca631566161c4e5880c8a5b2ad4296459b956a166a56bca6318052b465598aea959f2acc57445e194c63012252c5e1094a14224bec03f0059117e2e9897c884b2acc5318587084a201c486845e93df2ad442889ee959b0e7c1418802958f10745374ac589c62732561c79d0f571eac22a4a3d90ae28f2533c84712ca299a1abc35700110e460488390958303cc072817c957b190414e411f823e2aee08981109573) (ReplayFast.packedGroup 6 0x1fc209865d050a121c07686230b7e124c10782e905760ef42d785a90ab50ba62c480550b5606743a7423187b219bc1ee849d05d208c20dfc479133e01e60d58078833b07d4504413987b2077c45888b3026e1e1c337863f116a25ac1ee83d307ae21840fb807f08260d7432087150cba258424e8aa105d20aec19e83a5092a07bc0f98af705e62a9c11f837d0d62124c09c81bf07de067219ec91f077a16bc39142e9893a0d743378055145218ec11f8271091e1ac20fbc3d907ba1e5c33786410f0e22d4430874303ee192216dc0c5007a14ba0fbc66f0c82223c37b892f1246283c2cc87af09de13620efc8b503ee0b6c1ee8641116a218430e857b07b20e0c20881f7056619bc1eb83d311621e1c09b88b301360d440ef833913a627441d983a50e3e0b5c384830706361f7c040833d116a15ec430864111661edc2ea874503ea183430485cb132a0ba43f4433d91422a8429887650ec6232c4ca41df83ee0f7432088b510c218742bd83d907060d4420882b30cde0f5c1e9891f116204dc459871512c2077c0a888f702920ecc48e82b91216093c19e807b0a260bdc11f831113aa2884249809483bf1e1c45a896b023621844b086410e2a07dc1ee861d0af60f641c183511162026c159866f123e04dc45981df0f0e22d44b5811b10c2190438a81f707ba18742bd83d907060d44458809b08220acc337891f026e22cc0f38a0916820f941338269063e0e243c781e11542035435e858e87cb1e1c4b5811b0136079c586886112c2241432087150cde18741de85a90a5e08542ad81cb116d077e0ef831f0e2603dc1f2870309390f9604d88b510c22a8408388f3046207d43b2870683bf21844b089050c821c543378787116627841de85a90a5e264c0ef87e9048a156c0e583e508be13c424483e90b9d0b6e1ee851b056619043c38861117a13f421183510ee20d8416d89048a3722f427e887b13661cc43ea42e9900a146a16bc8610c821c6c08d82d70e260ba41818a208e3f07cc225470389e21c0a383c7630c0108c61ec89bd0a62123c11882708e071af436b874f0f72173a2c7c74f05ed0e0e33787870f2e1fec1c0c4f10ba62c9a0fbc1f7117a2cf216dc4b1010a1c6c040830705b50c6633185a907a22634122427b86ee1ab423c87ea83ef22d41ee88b304f607dc1c183810ee2108c31f8ac706ba0d8448280850102246213dc66f02a205241d9863f158e0d7420882b9049e2bac11f858e83ef0f643378793179e0f5c1e9891f116a1ed45838aa5066a0c845788aff16262ca4005886d11622adc55f8137116618fc5638cd506ba28dc20882c30e7e1f9457d88d908ba119c44681f70c7e19bc3c386410b520f4434b869b0b1d07de1de81f7054a274c54e81970c8a1e743d5861517b62fc42f0827b03de07cc068831b0b1d09ee1ec8ac70bbe307c44a879317e22bc4552863f146e0b0c39f88b306ba0a9454e841113a6065c322879d0cde03f466a8cb1179e312445a87b504f62b1c15284110c7e0d7433788b50f0e19044598099153e28c42c780e10d362a8213dcb310fe62f145eb8ae5128e30ac62089f50e4e289c18c8807132e25344768cbb115a11bc2c78813047e11ac5888bba83ef1e4c3da8aa5066a0c8457f8b131652002c436845d08ce223431f80fd146e2b1c60f835d196219bc62488610f0e19044598c090e2a25ac4b085bb06c6046c38f879d0f5618545ed8bf111ba30ac44e81f7177609ec0f781f303ce2cc43f98bc517ae2b9441389f50e4e22943818c3313322bd2381cc0917ae2b946098c27144e21844b08cb118921ed455b8787187a25342c788ed046232ec2b8846f0632204c403880883ef289c43089610f0e25ac604863f01fa28dc5638c1f196219bc3c98c490f6a2adc32088b317862f5c5728c13104e309c4fa872703ee2cc404c888f0b1e08c434d8571154221f213dc27b04f21e3a2c7c88f0b1e2b44415455b8f0e190438a896b0e0613a4278855b0e0d1fee32487438e7625da324c49d12a619220fbcab7154a22cc2c387430f3a25343f988ed0ff632ec40388ad03ee11ba4a9c48f12a52d0e21182509317248c4c54b41819a1c4c01e831f0a5e0ef2498c9310b9d2cfe478831704a108562d483d10b4a19ac10a8244800f001c4644b3d90aa2b3a391c5a90d2d1c7e6618cc506fa2ba408a44f3917a126438f872309e5015620a80549677094447884e30cd52ce61c481e703c120b6399882c8c2315ec22f85aa8bbb19543cb84230bb9032e30880ca96671e2412048f3902223cc0fa811b0f1d25f6367899486c3248c1b0825090fb03f455288b3098a1d0c3fd894d100e23b44048cbb115a2b9c0fb8813166225f40f384948dbf07d40f38b3289e713cc3ea46c18f2e1ccc32d88b70dbe09422eec98304a10d86248861d06c1025604a887c8b5f0f4448f83bd0d82054423c85dd049d13762bd845f0b5d136626e84d885830b0416482f6966f2154538445988b211a259ac88f15a22c62599c57b0c3a1812597c0ab0fb92cb6447885507552cae0f78822964f173c49889709617236422a414183ce050458542d7880e0b5a591c2c30e7d2c865ed8b1f97e22372237cca51972333c41885f308b211bc2344b0d80760cec0624b038e7230f45818ccc959b22d457887b515990c2e189830b16192b9e6528cb9199e))) (q (ReplayFast.packedGroup 6 0x292a507c5a9078124ae30486170c011f0645887db124607d423d803d0f1d1a2e16288bb10ae04342b585890002135428589f3116e138c224839f0846278226bc5ad09ae143a125c68b0c561684495824b0f8127ce45d84d50a16134c45b84e30f8127be2c487db062a07d407049e186be13fc4c549dd8962195a4eac3db13e526f621c86e70002224c3c383cd116a2b4445d4989884622ea388c711131209c24d9c8b510c229f445b49a783ea182c52b88b2933f176403a47058cde1c124ccc43b14fd0186039806105ed264e57d8b15134d25de00f801900ee12dc17b496f860a01dc07a809292bb107417e445b943e1982120c45310a62afc5698afd08b6090445a4183830622ca4a9c8bd04760dac2fb4949847628a249acccd102f20c440b4931911e1b9c421492f9166145c19f4913867202ba1b3c11b00d20d9a482c8b3030a00d4584474787b60da43dd40078e8e2bdc3a6800691b3249c45e42c188c60b02341c0f50d0505e60bc88b2910f28dc07e8a16910b223c571487d977608ca40bc85113de20ec4498458900f22e437489048ff7193c477465186d219420cbc1970ada22ca3fcc59310811fb64398a888fc721e418081e48f8f0bdc1ae86aa8b4f22d442b85a68d971aec40b86b08d3f0f444ee428b8516098412a867b0dce1a7c3654769882208f43a487d88d3f1e1c45d86410d3e263a398c8550e611d8e294818e8e8b19bc2454731916e210a380c6dd158d00b604b802c8517223c45d88b50c1613ac430828b146629f439887ad0a3a22ec40788bb116a0a2c2c4860b146621842758a7d111e1c0445b861d09aa181a398c58911762184275880f0e031c04421428b8a2e22ec45a88610e620da414588bc8e6322d42bd88b50c16223c398861d0c051cc621d89688e5314a442147098dce2cf2383c5bb11290af619d82bd015d1c0e10680088ddf0514462817e8dc7225c127421d843a24c44b746df89621ca226ec4b309b91b2e33d87870cc91b162b4853889cf190442a8413048a120445b84e68a4308fc1c742998b12223c25c428b9176203c52e4045808a0a6414544e19176203c27087af09b50f962c98a42845f22f4094860e84571624526413385aa04cc117822a870f055c1f2852086a7134c1a941598cf20e1a0aac15902a91a3e31189de8ce327a4569463b917a104454645c9809a08242da45c799aa20c21a5c5c7129217221a4c7f9198508be1a4822f0695102e407840a8bfb22f420889d88817257437480f10cb2102a1abc40f06ad0a260a2828886e3182c1b885fc889b0f4422646298e9615b456945e78f0e196456f406f917a104403745dd8afe142a2edc593116e2cb22dac3591269166e60f8997104e253405b859a82ab0554127434f869e0cc22d7caf115f62ccc45a458f8f621bba2adc84712ce210a297cbcf111a22145f18be50d962f6c36285b70bb6146e592845c8a27248c58c44f38b6e2c82056c203015913be4478ab889cb22c45138a1289b332ec4568ae689772fc42f044958fe61ed445a4489916a1e7c3da87f288c312ec45944258b520f44209c6410d1d0fbe3b587690bf508ce5e7879304650fa6458861d03ea1b7c1f2c9330c050ece12d89e0875b2bec46c4383960e2b321c0c8870c1a180a1bec461089d0dd61c48140867b127c538433384ce0cb41c48a528633013c45d430d805200ac2df430b88ca309c4528b0285d318742bd838085af19b43388b3a8433218410c42c18f6a1eaa15dc45d08cd09ee48883bc84f308fc32a8a6484df08fc39082fa843312cc3e3420f9346091431540b184ce02c445f41f7861a0c2a0efc5091541013e02783db117a2cf20cecc3d016d050604c8140829320143f185a48143096c558404f87ba04dc45881df009e22f445a88610432083c09b88b10432244c0508339055602ba050c913116a013c45e88b3026e22c40ef821910c21e1c3208715120a25ac4b0811b03ee0acc08d819d0dc605440a480a1049e06ac3f6420f8762083c13788bd0ee221843c386410bba1e5c25880850c521c6c24784f2841f1dc43378423120a258449182510bba1094248820f082a0acc2f3862301360d44515426f85560ce448583ad082a0aac19c8351121601544ab8231859e100a057c09b015d086645a804f117a1dc4211888f15c5083e24e8aab04e106e60dc821883ef225c0fb81ab0d5907de1bb8375112e1d7413d419d90c21e1c3208319033a138c32c419d8cc616a42da41398c2a2f6a028cc3f016d013e0ef88b1026e22cc48f88b503ee013c028833905660d44485805512ae0b3c27240518f0e0acc430841307ae0f4c320871512d6258408d8231037a0a14159809b06a201fc02a86cf06221d3c2438a090e2607bc18f8332809f22cc09b87871162077c0fb88b508260f5c1e9891f0c7e0d7403f804f054a0b0448c805504760b3c183840303521d7416b81f3079e112a027c1df03ee22cc3c388b10c7e01fc1ae88b512d6046c0278151029206fa027c787009e027444783cc809f0f640ef88b111661e1c31f88b512d60f7443081f7023601fc209835d0c821c5432e890502720a1424385bf0e2603b424986230bce248c000820f005209e4135826f00a2013c2bd819d1021083e0fb88b3026e077c48f88b50f0e22c4337863f06ba190438a896b02360f7409c81bd09d2) (q (ReplayFast.packedGroup 6 0x21343d987b10a1604bc042872d0ef504be2c486f310b221cc42687b10f66142c32b4095804e248445e83d90efa04bc31d823d10b2039437988b10ad60fec1f98429085e0d641c9809500ee0bf439e8305053902561ac810d0036095c060804301290396458810d07f60fcc1ac80e5087210ec09b86e710b2224c013856b030a075426a84d30679039645e823d0e9201c407241d590b21b9c58c852313ba20920ddc31103ed061609b802707f60fcc1668185026e0fec1f98027059a04240f84185890a22f209bc8b1021a0fec1f983fd11720d64006897701cb006c06040c3919a11ca060c7d90dc501ce4b68270806f215c45b884c805301dc03d81ba804f04341fd83f307fa10e4214842f1242224c09b867b075e009c45c86e710b21e0c0148893087204dc33d843b004e22e44588589021a0fec1f983fd00760304140801b117600dc3c6861d00e500de21c88b90dce224c1e68037076222f2060c8b1092e1d7445c88590dce1fac08d8901117500a63c38ac70c7e20ac56f879b013a0304269809d09aa22e442c86e70cf622c42c4802911762af41d888b7117a213406184d309aa22dc45c86410f0e2164373808100fe1874568843f0b2a083c11f88051016261c49e40c385ee03bc333872f062228842ca8395030a1342060c39905cd01ce36088b101ea12a403980b911960d7403080c280e722c407a86e7013a134c2858713116e18e403982e080571624305872a804f04dc1dc83af075219ec21c843b116204341fd83ed07e610a421789211126088413a8027005600a40608137005200ac01383b9087622c42c483fb07da10a421788930dce1bec37e87e303ca248c18182b911b6121c0fa868f01b90306060878710562b7c07288bb0c6a163c26988b711de0b8411f82d105920e141c78449017e2aa2072cac709a622c40ea80f711760ec452188bd09fe274c518838d07360b4a060c8b103ca09d42c4830106060bfc28682d3036606c407280c1090e22ec070819510ae135c407816c81cb0374311861305be06c445d8195116e1dc44778179117a08fc072839085bf12dc163805d026a22ec45b87710a4223ba110c3fb07da0884373854103c90b4e45881d5090e0ae426989ee83ab162441180dd03ea188c0ea422187f60fb41f983fd0442150400681e5049e1e1c00d8adf12ed04de16f88bb026e10e444988b90dce1e1c1e6809d021a0fec1fe83b1117a00dc12782d3023625aa01bc439112622e437383cd09a60fec140801b0cf2142c2678adf152e00da169c07b0f8904de45c86e70876054416983d112420f04317813685a710e408683fb07fa2484449866f05a60b7c45c88590f0e18fc41584d5013a134c1cc891108b618d431589a3117622dc47782150d360f044c7813688b719bc45c882b15a222ea173c8b90872224c173824f05022b8a1ccc7eb023625ac45d42e7887219bc44988b91056134c04e84d5158e2b7c1fd83fd0366163c31a86ed117a18ac08d8a970fd606ea16fc2d3116204341fd83ed07e60ff4214842f12420b7c0d981b105ce061c0d881b30cde22c40a8809713920e6431a85e7117622dc47782e108b60b4416480d30e250e660a888b103ca22ec3b888bd06060bfc28683cb07a60f02173c221001a150412781e50036179c4bb42df912610e4337843b05a622c42c4810d07f60fb41f983fd001a24441cc81e50f0e2b1c4158ae315be0274140852305ee093c01889c907d2034c411422187f60fb421c87010f2e0d1416f82e7044115061fe800d060a06ea286c8b1012e00c44638a211655116e11f864d12310e6608683fd087622c400689110b1210a42178893060a0c0c00d875d049e00c401784b70572134c3ed89ef03ea0f2c52842b99162162449182b885a710ec4588589021a0fec1f683fd085210bc44986e70df61bf445c81e512460c14181801b001a1d74488824f006200bc25b82b98c3a184c30181f5104603841e58a20830b13fc52188ba830322f40c08185118a08d422d400d80f60032110c0690377006c127410d821a06ec45e82b90376224c490843b085e10a41f983ed07f626f445a810d1172043c1d483af077208841c284ff071e02fc00084b7058e22c401a8a39153613542698a43117508860f288b083ab2a6c30184d3124506ee449892108720fcc1fd88b5021a07540dd867b021e13f4084822106ba1e5c17842219036000432d892307320b4a0ddc893124210e421d83fb116a04340ea85890002088411f823b03761bf440d883509f2187452744d789da13ac0bd439989aa11ec0e587790d0a1aba169c001148622ea0ddc221047608fc2c4866f03760f343bd87670f161e6c45d88570f4a213443287db103618242cb85790a1215bc36588050a820a320eac017002200544bf41c190ae28aa0ddc0011312142a086c43b116a26f445c83fb07da0fcc21c8921112606ec45a89bd117222ec42b810d0ad6162400083fb07e610e4490889302360b2c169866f116201b42d6882d0f2e1ccc1da865b04a227cc45b84e303aa278452c839e837719bc45d8857021a162426b82c5060a06ec37e84d30cb60ed41ae88b105e2020403f83990fb618740fa85a10b3a1e3c28685cb006a288c419839f129d06ee2c480010d16248c30e85fa80eb01d40dd81c1118d290e2c48251116e138c4c54a2b8de6) (ReplayFast.packedGroup 6 0x248c12885fb09f2186403f830d116a140436588e50c1a1e542bc8716843f0c4c193888f09aa1dac269849f06ce19ec10f88ef1175087e196832300fe1d94130831310360c9c44784d50ed6134c24f83670a02124c07382090c4619ec29886bb0d72248c285852909f2180c2b0821f116a0c441c0857886cf193c3b1827886270c4c26984d5116e22ea189c8bd00fe22c43b2876b0ebe134c26a888f04c20c8c18f83270cf60c4c45e841d064e0d9c11f864d14c90d9e3b5867b11de22ea189c50b0a520a0445f88b506221cbc29886bd062609f451e88ba8627223c26a84d3116a0c4403f88b1117212e442c807906ce046c39282130fbe29643a74311806e22ea186c493092214a433a403980fe00e2180c3bb11ee0f120b9c17311650bd62ad8843117a0dbc312415582aa189a0eac8eb03a90b9e0a288b285c7162442b884885bf03d440c413182623264619890685b317fc4a285fa83e3203c459891103e10b56034882885a722cc1e88460859b223c37983e512ca280a164c76f06d6093a15cc85512610a7645a8589116a13ac30588a284fb01a403c4221823628ca0fbc5df1881005e36f88b48023005c0088479082a0bc20f8c5a9077907b61ae83510ef10796569856d1181075655b88b3154615b457041bb94ee0e120cac3d307ae28820c2c20d01a105f645c850b0c7221541ed8369028a003c26a84c909a622dc3398901053a1e1c0f68215078505e626a84c90a1605e40be857f047e2b3c328417d90ae22d20bcc4d50992134c45b893312a1052626984d5116e24cc4a841199162032408c84868267160c0d384a0821b08fc32a82f48217160443a84a0817703ec1a680ec817308f453c40a98b3211f2007c8b50876003c31788b2812b22e43c388bb10aa203c55e87a909cd02461ae879705ed00a63058028805f046c22b402d8236270c45a402b8b122352014c10b1169009e01588b480371d74127804701b9003e45a8893087210ec013856b001e16a433788b111760ea447b83cb012a162408683f3085210bc00d80290f5a1ebc571850b11721dec3ed80b906ba07d40188097005a208c07c80d314e900a608680270ad6025400785a907a219bc458801b1176215c4e684e90122003c45d8857021a009c2b580950b5210e43378893087622c400d8589109a07542d287d1139a13ac27184ed07460ea447b83fb07e6248401482750062025c01780a90afe0b8411f8305073e0e3a054c2510a16196c3ed835d03ea28c4560817d01520e32048c8b90f0e083a014c3fb07e602e42a082e10a15006e45d86e7107a22e44e684e3099228bc13a80b8801f079404e80270ad60fec1f9800f0f1a1d5c00d88b9005204341fe843b03ca22c404a801b1172003448881d507f60fcc4e9800f0eae009c2b58589085210bc490889301f2121c0c280d10c3a0f4c0ca83950c2605e40488149071900a638982cb0309006e3c3800f83ca134c04e81d5012a009c2b5810d07f60ff400786e710b200a4548862b02361fac00d810d07f610e40f2809d07fa003c37380270ad600a4548811b0fd6244442c862b1162134c26a81d507e610a42178921006207c418881bb11760ec445b813314420f4c1ca838d071e13fc11f80bb148504ce09688b1019a1c4c0f78af707a606541ca83eb04fa04ca0ddc313025a22c401884870376095c389802f007e0974099805c83e307941fd800f0dce009c2b583f30309006e1278281003619e456f8a96830b134c26a88bb116e0b8456840298dce10ec0f288b109a6027426a80270ad6162408683fb07e60ff4449800d05b20b54166871301ea006c45d824f116e00c430e82e1018a248c536400f83ca22c426981d5012a04341fd83fd11720034014810d07fa10ec21c81e51162025445c800d122207541fd83f313a6177c6058a2708a6214c190800b01fa28dc269809d09aa307c0078bcf004e15ac2c48b31189210a42178921112600c430e8613154a23042c38b0115fa21ac58a8799026e2bbc0fa81ef08ce277c57885af0a46248c3c4845519aa061451786790c2a32c456f8bdb110616ec44a81f7117622dc17087d701a208fc0f841f7979e2f6c4e985df183e121c518802f04ba0c345dd83831786179411989bb11ba265c4048c2b129a204c62089f50e4e23b426c40298052093c2a082810fbe28bc33c8ade83e30f4c1ca838e826f22c4070813683cb10ec2c484391126079421d858911261f6c0fa88b1062a075404a810d07f60fcc1fe878d0f0e22e400689d3122219bc05c8031012e26520f2c3cd0df61bf4491861d0bf5075621c889303aa22e437381e50f0e0f320f2c1d51172216445e84d50dce134c19e41d5917a052644984390876009c45880950ad6162408688bb10ae108c3d281850fb61834304866f029202e413a84c90ece2ad20c2c4d509a604ba05cc02907f60fb41f983fd0872224c0068541049e0bdc00d835d00da1de405c878d05c504de2438822825f127c12884c9095d03960368712812b187421c843b0e661e5c37980270ad61624449850f0cde1dec3c587850cb6025429189df0c1222ec01b88b709c6140c40289cc812b19bc2b5850b0dee22ea007c095117203944588589021a0fec1f983fd11260d6400680c1001e00a42a082fd047a22f40e088ba812b10e407286f30b12224c42c809510e6))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc02e88571169017611f88b112661354269809d067a0fe41c782a513a60c6c24384b7119a236c020803500ba07cc0f780dd026a0612199c5b90da90cb645d85f909a6135445b8a3d11690cae19588750bf222d41968a2f005622ea196c5f50afa22ea10cc203054a10ec1a8821913a10cae3d987b10a150c763738730862b08fc54941478516051c45943138f4a22ea188c51f12110c363ba877f013a1e3407242eb847a0d6417e42d79166147429a42d187b60b061b483c2857b0db41dd42af8556244a14fc25b05110396458848701ca095a14bca3d116909f645e823d1041075622981d484f31fc42c388b284c71f3c3e6850084031b9c100424b893a128a100c8bb06d222f41b7888f10aa0232073c4930402039a120c3f715920c8419a8aa5154623f45654229849622e2110c2d71175087e16088b4843b094c15e421984d20cca109ca11048108463738b3683d7184445a41df93d608820c9c88f1055063e32888bc82f71e9c3fd4161842208720a5c6dd0e89051e12a844c823b0d0c38f40f3931a22ea071c2191171031655e88b8817b0dcc0d48a06816721244af884281630abc13e40a98a4602a2041c06d12dd012e131804a80fb099444b406b8c52230200ec01d0032065a011c023003e065a01cc03d018900a6458826904ce01f44ce832b116a00a40fa860b0fde28045974029864e0c8c130803900fa01fc059849300521404041811d0d7a09a4133899d065a22d42c480bd09aa134c3af876b04a20a0445f80b1143a12d408d806b0b3e084a05ec8b5005201f4447826904ce2674195867b11ea22e403381471166145c58d4083847e193c3268a29117900a603e888f0eca00a43f781f51162079c45988b50a2e2c6a014c07d065a0c8c03f814b04d2099c4ce832b064e22fc058811b010609fc3b2875504d2099c03e899d065a053445988b10a32287407988b51172162c01440838fba02f4458402989be00a201cc11d065a01f41008039064601fc0a5826904ce2674195832707ba206c40f88bd083a020c45f80b102c2053445988b1116a1624305829101c505863ee80bd1161038e25284b4810722f40ae836d024e281c0db812b01c6020a08ec161065a0cac03e826904ce267408e87dd03ce22c20b0c32d065601f41348267133a04743ee81f5064601fc0a5825b04c20c9c33d88b302c202c414088b502f61d7c3b2850b131e08a4298417b8a2e223c58d4161817a22c208ec07f04d2099c03e899d04b60c9c196867b02ba05840a688fb016222cc13f811b11620a7c50e88b511721624305833f0f0e216422b898f03d6137c31a89910a160a5c376411981a22bdc089c715117103ce3728a1d023622d445c88590dd901f618f8327065a19ec447821f023a01f4079858312ae1f6c45a81f5062a182430688b3163222c444784ef117a1b9c20e88f50f0e01fc048852502260c1c45d8731096228d2089c5250a46223c47a879b0dce1e1c0898859036218d4376862b020e1d340ef41139246170c18e40f3843e223c08c88b5022607d408e88bd083a0c9c447867b043e01f4373848b14ca08d418a88b301e6046c34688ba81e722c418f8327065a02c407980c882332a6c45a411383ea047445e841d064e223c33d821f00fa23d4373807f0122122c5328235063e0cb416880b1116a0c5445880c9116603ce06b848680fb087c447807d062a22d203ec8b9023a22f420e8cb1043e223c66a825b1776099c1308323063e0cac193832d0cf622cc55288b51536182430681f5117632642298857118201f445f891106da049c03f8a9f0232007c01180d702262bb40cb895701e634046058bcf0f262cc419a832100162bc457f886b112222342dd88b90bbe264c57785b717b62fc446e8899116a289c4588589111e08fc0bd82eb183e30ac6208465114a1ce46668cbb099a02dc4da8ae517ae2f0c22a85af142619120bdc2f701221bcc298818f108d03ce410835f074a03cc0bd418f8d72158a08cc07f116222e425b895d046a130408c407d9162047445e841d043e0984191831f064e0cb413f807d143a01a44ab8589111e063c37986fb0ec2299449187c1047e17ec1868a430a9e14020c7c5890fc228f43e088b6823b04743d288ba823b047437d867b0ff622ea08ec2611036087c4478323064e0cb433d811d0dfa1d84491818f07de188430c807f061a140425182790d721aec20f841510921d6c45a411d823a22c20c7c5891169047610f888f06260e3429487db062209fc45f8193127e250429388b3094e22d4193888f031e0d9c304860d111e098433d839100fe223c0c7826106460c9c196867b0f2e1e541c186cb0926199c08e81130222255c51e88ba87231e0429887850d760e0a0c9c31103260e3430e883e86cf08fc32a8a648623223c1c68529043e1f6c130881b06460c9c196867b124617ec30c807f06ce0c3428086cb116a1e54306857906210e36130881b043e223c193867b0a4a124445a858905b22a6c535860d031e188413c89830d961e541c1c75b15690c4e4478327062608fc32a8a65031e162445a4313874e0edc130881b043e223c191831f064e0cb4189852508f614644c1803d0f2e0e0c2c088b4870701fc459818f163a25f2189c88f04d20c4c13f86ad11762a043944313843e223c29487db04c2206c191832d0cf6) (q (ReplayFast.packedGroup 6 0x4fe0b2813e85ab0a9c16a41e59662114c4298321146e125407e81e50a720b742bd8aef0a9e09e45228aa4876710e41d9435f9166182c1af45638f4a042a2b0c35113c9129643584a485770aec45d880f10ae13ac28b860b111e145458d84d509a605b22afcaef05b9129625282dc857728dc07e8aa5066a0c8416188c10a7222cc51385870b5e153c15d455b8586214a2a7cb0115fa07321e0cb070f6a0f022a0c0f500da033a29fc88f0a77182c2bd849f07d914e60058b0110d5125651b80fd02a50ebe1b78a3f117a0ebc45d4311862222ca173c28b05cd10c62318494881f131443e420d8a7622ca064c8b10f220322004c20d081e10c40044173931e05ca24fc8b510ea127c45d416b8d261a442b5816a86c3206c1b0449f89a6135424f888f084628bc01543ef86720fba01fc257090e00fc2df43b5911e0ed2108c8610da106461b78211140a064229acc1f136914a630189330c090ee62bd8609077110f6337864888072b24565801d0aea279a0bdc973041d02d633786fb02f502be00783690805005619d80ae80270054009843d01690c4618885388a43051416843c784b610e41e3451f89fe13f4287ca050bf90a6614c896709dd140e45e8a3f13b1067e220819e89f329ec49d855e89cf02c435642d79166061c0b1880f09020b5a26fc459088a0df21eac25b07a9136604e84730bf5135e1a880ec899f0dbc2c183ff11c51306370822a83430684184433d899a0cf225ac20b001112be1b788bb0f4a2362254c2f90b5a020420f85c4894f2adc2b683f6894b264c577448b95e2264a23ec3d307ae231a074c35d01d107560ea879c88e70264458446187d6246222eca1f071d116e56288ba88af004446744558f4a00aa226c2a5049e0e2416a443f9106222c4868bda8583104454a4237954a22cc51b82c311820b0411b818909ca19121b1caf1132508de51b82c311820b0445880fd06c504661f0811880230d6403f8237002110be229873e87fb0acc53243fb890e0e3411a866087f322ec31e87e707450fde55f8ad287eb03c431f40fb95de117407d8b3087470e8c45d42c1916a2bc42d784550582069c59843f3810212fc1ac891887df00a448543ed8c3a24a21d4c857083a22f43d283a887d7107c43c83f514cd086e1c688de83ef307c6058c13185a07dc23289b5016e1334453859a840f081c10d861a87cb296c45d43d5888227f2081c0d1096e07bc08186ea805f29040178712876b142c1da43c591721b74315406f917a0f9c03743c196262ca21dfc7f70ffa2322043cbcf0f262be2032c065010e0bda1decac9159615cc2bb88c88773185c30343b790f20a9453343b18d5a25a21d7c8750dfd0eb61f08255051103fe1a680fe8753107c20a8848874f0f6413083ba874b22d42c486d48747169449c87c2873713ac29f433f86de1fb444786f3067d0e661ee83c280d709e4578879d08a601ac2d788b511d21eaa1cac8b30c16141200bc8b50c16005a1c9c9f5129a0e46393887e871b0e4c1ca839b1441023e04786ee82ef1acc25189fe8187030c0bb4383934222f21afc4eb05ad0d5e00782d0867f239445e433d9976229c49a4311927e14ca17ec6e711510aa61b787a50ca5039601080e482e722cc55086970b5205ca14bc8bd07b20da43be41e1854a12dc17e414f8f4a28f209fc1630cb20c4208cc7d9077504060a7813f07aa0d5a07dc1a7116a2bc41d640d98b520f741e140d3916e28f2012c4d509a622ec06980250be217d406c82510c9a18dc08040d9939e22d206bc5a90cc5034e45d84d309aa22da012c8bb004a22f445a84230be217e426a84d310ea28bc01b4025917600940008ad11169009615481191162079c19f809d029a009425b80d3139200c4512882281a70cfc01282a9117622c426a809d071a274c51880e506ba0d140f0833c804b22ec06b82a91176046445881e709aa134c04e85f9029a27240188025104603e407d80d901a61f7c1818297083e104420b8699116e03843fc851509910a5e0a68919047e0d7c21b869901c215fc1c140d789aa134c2fc88b703c2093c14080d7145e0a5a1c6c4d509a617e420f8411116e078419e87f887071454128435f829a0e0c48f83d706bd0e0e0a683bf026a1a621afc69907790aa645d84d509a617e415482a5116e28f445a4119823222ea19ec24f05021322160cb070f6a2b0a08cc14d067a04641af843b05810d7e45a85f906e9078645885f9054e0b5445a81af06e904662fc835f07a60f5c1d788b1067a053408e8411116a0a9445881e7013a2b44000857f0df618dc18d82ff0606046428681f9071207821afc37511690cf645d835f074e0e9426a84d30706104445a885715a215fc37d823f067a06ea1c1c5f9116a0dd626a84d3116e2b4437d8a3c86bf0cfc25b835f11750d9e20882a513a50d7e26a84d30be217e445b88b510ae2b44545857f0df60c6c1a1c2a510850a5e1c48296867f027445881e714921baa199c8b710ae02ca196c33901c90cae02080dc830b0dd40a1c269028505f633d8626829316a43a3405d9176052402e4179916a215c27183330c59052637d8ad1116904d61ad87ca80bb22ec196832b117a17c42f785f50bf2134c26a805d116e22d442b80371372138c199405d89aa13240a4817902420f6c1b4850b09aa132426988b702fa) (ReplayFast.packedGroup 6 0x7dc48289e6848705142498027080e22e414382fb084a215c45882430f7a19ac31b82b707b60da41808145084a0a94447866f10ae15ec264816d0a16196c25683cd06461e2c54e8141022a24ac1c583710242000c2d241dd9166182c40784eb053a0a440ee82d710220e943428271116e175c2e8863d0cb611443fa865e86e3223c337850b02da13243b3877b095a1e6c1df827085f72f3c0a28a2705be22e45788321111e1e4c64c85df183e302c3da8c4911621e943d6883d0f5e12bc3028cb119aa142c5dd8a37092a0c8c07e81410b6e279404f8b3103ca264c5838aef1616223431a8bc30b7630ac44c8bd71882227c57289f50a6a13344a68cbb115a11bc409880910fa1fcc1d7837115490a1e0a28425054a0da41ed8857082215ec11e8301050e0bec178861d0102154c26587a5106629a42e244cb80fe15ec2e784cb0baa18ec14b84b700061a42323c66f0c060eac3d783b48b33134c2cc460f8a962cd2212c5a905a1101e1d580270f2e19bc39986030f5e196c12843ab8af6215c44783aa82ab1ebc3d6850b0af6223c0178a55116d00be25f80a30b3a2382013c155116613ac30582d7101e009c017864110c2201c45b866a82ab009c32083db053e14842d48369060219ec01788610dce201c08888b70f0e05ea088c1cb0f0e109204fc387154a182c323402f804e00bc459860b101e13ac16b89b309b5014e4db89cb10221c2c36c402791720da420888570b1200bc45981110c16203c275829d004e1e9441c87ad0f5e077416b881104e2094431e827f03c6114404f88010bf20494307402f8926215c2c4852111620f6c1e582ab082202bc202840701360d540178a2106a2014a088c8b30c16203c27581dd129e090c388402f855602bc20283db06d20c041338521079e0f2c0a288b10672026c1aa8a210e2601b40348155024a044408f812b09da00bc12b4691900623e2347c8610c8225cc3c386dd12da1d0c4e3468b84c2244a342c94f04861c421e3c145078d19e613488d283432b9462081a08ceb223c26487768ce719bc0c945e193da1782336cabf0b6d030605880c08ca712445a146518b661fca326c4c910ae2b3a273c5e309cd07062c4888f0381192e4598547148d19165728576881b1e7c58b4355881a0d5438145878272161a31acbc30b2514ce56e89ec83bb07740ed85328b2715ac2c94629947e27522d9caf115b516c61b4876c85c71e9417142f995b23354417412d8b6204b445e427785c6211c37e88b6825b16cc22f864b0fa9045e08b812d05f1013e13b804f0d99189633686028bcb1b9c4264587963e27c42c345bf98561c3440b45598c5e22d219eccb10ade179461585df0679104e615833d9132310444f89f506790e462068409118d068629a839281df20246218c3d08da02dc1c840cd86ba0d4431f40978f46307c61340538b7e014c077403f812e00fa064c8b10ab20334064803d0825066e5648acb033606840cb43238cf60d7419187748c4319ec3c6831f0eed186e1e08af3132518661f083008c2f2f0c29c43119166250c138848306210be6179891b05f118561018a8287f70fec45e434780760d1c0f980ce870b0f741c246118c1a18242e04155917e0552153c2a71165159628b8564854f182c49741b3901e05b20d8cbc50ea104be0978637117504be0c381b1036604ba151c125054e0a8a145c8550ee61dac42587af0f5a142a025c28b009622ca302c36f0f4a245c3664135883604d2301c6370ded17fe3fa82708bfb03f40a985b715de146c07d8b31161e050455183868bf310e415a45f199861ffc66243c787a20f1a2f3c4bb069615ca253c34f094e2a922e5c23d083a0d6438742eb80fe0baa2c7cab70b1d164e58f8587069724345eb432b8b9615441a542b78a4613da15ac8bf0c4d03de07b832a85630a8445c85f905420ac415a82b70566098445a85811172179c45e823d0b2617c22fcc8b3051517c645e88bb07d623944eb8125018222c22c9c893095e0acc15088b91176164c15c45e7908a22ea1a7c34f15a61f9447f842e8bcb302445c8cb10e6d178645a87b51531170e2bd8a448b6f2b4c4f482c28b5f2b6c4f483ae8a8b104411e8748873710441ac823d12310d7e459880f06bd0dc628b82d906e2203c292860b027e12042a2839a896b0d6c25a435f89020d7a2d2c35d0f2e0b021e4c04d079116860e5816a8b3f19043c3869688171904205459b88720b722ccc7970dea1dd22cbc61d0b8909ee1e8827a8b2b0d741a8877a80bf0f6c377405980be0162161c2c315a61f9447f8b228b1f156c55f87e5094e2a94591458b870e2b742b68aa4894b218c252455f87de114c43583c10abd07de0fb88b8805f00bc45a4103820622c20a9c55b02a5161e5f988dc8aef2fcc4a3457397e617822b7cbf1128d10fe30a843e8ad718545ee454f8b6e10fa29cc5b717b909061208afe89530904580400b8482002a190c32115fd114e1908b0087df0c84005427984f21e221d7c2790f390e1e13c8afc869f114c3a542df88a6214a161c2c30e95087e47384a883231104492834e82b7056c1c3413b911e0642080c13b020105e64a581788427084c10f42538d5a0eba004c35b0011084610888b8833f09840cf4013835e004a00ac25300290b7615083ee83fb0b7c4584135840a04d20b2c85d03f9))) (q (ReplayFast.packedGroup 6 0xbd202cc01700b222c444788570b12124c4f285530a96124431684c905ea1f84285832280c322e440386e713ee0c7202cc05900c222c415880150d1622e409d80d70221018602c86a30d4e1aa432d857f0aa61244521405980b2005c03088b280bf0bb410d40599162016404d801710ae1624249888f059a01b445e83510d06017c45c833905420cc41ed867904ce152c1ba8491163209dc0a08203015a107c12789d3011d017e44786e705720a2c17a836f0c0a19ec1ed864111ea1e1c3dd869d0e4501662478059002e223c03688bd10ae16241ed81650a8e152c2ab837509220adc58d83b904ee13243088869099e1dec06983c30cbe12b42d4805e80b30164459860b09d6203c3254061911e16242aa8375126d017e14687f70bfd016600b888f059a018445c85df1816307c6248bcf144e0b7c458849500b2114c1e080fd146e1ed458385891a0206240a0809f1662017c0f28b0b15de335421f80650b76164c5eb889518561e4c0d0406d90ea0b8a032c6511789018644785890dce0ae43f087af11090166338834e805f0eec378836f07f1009e03080650125005e01788b30c16005c01381a70b06145c2aa8528805f00bc036802f0f2e009c00b81ab035219bc0a282b50aa6124402c406d838222f202fc17909c9016632d8603148500be01388b1002e00bc45c81a71206160c24989e5069a0d6c03682a5041204a429089d302fe0f3c1e5805f03160162036c8bd111e04bc0ec405980da01d2017c02f117a10844588017092615844f2835d0c7e1ba4329402f828a009c00b8209035206ac24981290a420ad40bf866f0f0e05a40458058802f042401388b1002e01f401788bd0b060ffc42b888f159e186437d825f07120762084c8b30c1613ac407864a805f009c00b81450a7a00bc458807d04be0e2421281110212160c44783ab10ee1ebc3d6850b02aa1f6a084c8b90ed20e6c084806e822319bc3c386410d421a5a017c0171162009c12a85e3075a22cc31781af0761004e0d681c702ae080c00985f8802f00bc275860b002e203c32540fb89f6193200bc02f1162009c2498017013619e41d98351056619bc0b588b913a2099c1c4862e802f00bc4588027002e0444013802f028a0f442d880fa822304b40a2802705a205c40b788b9054a0442096c8bd11720a94096416b89d6182c2c187870c822a144c7412d89f619bc40784eb0c16215c1f881df074a193436b85a0822319bc40784eb0c16160c42b83f103be0a741d288110f1e1b5c3c6816b03b6270200bc66f09d6182c2c187870c82005c32081450b622a144c74017917a13ec00b898f08161a7431f40178bc6005a07dc8bd09f60ffc302829d10ea19341cc848d042d005e0a285b1117a108427d83d109d6182c2c180170b56094428e848d03d60de4558839904b204b41c48528805f009c01788b30b06223c2aa854b16360174294408b8c8221840a284250222138c1f240599166051445e85b105a210942a58242805f009c02c866f0b060eac30188770f5e142c0178491116d01665e78027146e289c45882df092a16dc22983c101f608dc09c83ef10d6119c21f81f50f2612ec4598aa50f6a2c1c07e8cd50926307c143809b076619e41a882b30d062eec5e18bd715ca15dc615889d104e05cc01381f511620a1c1d9835101361a0c24988b30cf219bc32080590842152c2be8491011505ce45c8c0b0a6a177c4e88a9f016e099c576872719320e2457884cd16620ebc45387f310fa20242368ca3197a333441885f308b22b644178cc9197232c4097860e8117142c3c38861056619bc2c180f104a2201c13f84b1095a274445f808b114205ca02cc787116222cc32082b3028a22f431383690822109418f826703021fa402c89bf049d0a1e143854b0afa124432641118c8205142d882d1084a044434b869d07e90a1e6248c1f179e009c51b8a2711620b7c24a85b708a60f0407d823702720fbc4358467087e07d43c984bb0cde183430488b3028a335445e8cb10b620b442128bbb178632645eb8ae50aee30ac44e8827113e27d42668cbb115a152c12188b90a6a25344478ca31972333c41885f308b22b64248848f056e20bc6648cc3198a0d244f387ff0cbe283454f4243916619bc3c3864102221a5c34e85530c5a0fd20fbc8b91816177c55641d98aaa152c21181d882cb1e2c0b241dd88a60d8c07d41d98a1617ea07ac36701ba03d4243812100bd05fe1ed814502fd075e1ed8369078d072e3c383c482f32a9430585550a9614a2013c027117a215c05a8acf0dfa194a046c57b097a1754195408587e60212013c027011a15ec0e588b30c1613ac16b866f0dce18fc3528193111e15fc2698ae30a3a05e401b41cb804e1e1c32081450cde1094373863f0d3a16c434b408d804e19bc42b857b03ba009c20388b9111e215c249828705f6072c05a808d0dfa194a0e5c3db06d20c0444788b10926072c261823f0afe154c56889e50646124437e8a431169072e0fb81d90396075c23d41f7880e307c45c85df18161e4c0138287179e289c16f83ef15e20c8443581450b622eec1e08881111a16ec44a8b071962335424982fb084a06244478857193215ec3da8c491162090c2758aa5069e2bec51b84e5161e05042fe8adb166216142a5848f162e1fcc58f83e9166a2f0c56a887d0c6e) (q (ReplayFast.packedGroup 6 0x1aec17f88cd06060c144fc857904ae0b8c039835707961a6451081b881ff085c45d40ef914a01142df40eb911e162407580fa81af156445e88bb116603142c48009117a22ec06b87a510ae223c0b583a90cde01b445988b100760f443d281450012172403f800f09ce01641cc816f021a1a0434388cd14762732062c88f0b1222e417e849f001e1b9c3d28857001219bc4b080c50f0e19041008673042a00a446b40d7911e22f445d806d117a22ec3348caf1932177c60f8b31146e156c55282c308a622cc0c4888f0b12139456e81cd15de002445885c901ae302c0228c2b1882003c16e8c4913ea133465d8ccd179e2eec2c283ef10d6119c2a787930976225423288a519aa20c42f9837d15b220bc6648cb9194625344da808703b62f0a06bc88f05fa003c24f82dd0ce502de11c87c8801318bc004406f93a60a8c095404597762f3c3c984f2804f107c20884ee8013223c4598145116200241e8803b03060aec022821b19622a9419a818903d60f6c2c48b31183e28dc2f182c309ca114c56e83c116162bbc0378d01016e22e460585df044622ec42b8605151605ac08e89d319aa0a7c36683ad0ede312464c82c90eba06040348cc3198a009c1d08487068d02de459814507b6162437388e50d9901be00488b3008a05142d881ea804f0d041cb839d004e034407f40098012312459887b5160e2a9419a83ef10da2eec44888b30312307c51b84e505862b7422981cd16162bbc21f8bc30a72179c0e380b71172302c2ef8635185631040378d0119aa0e4c4da89bb0fe62bc456d406f816e22e42ef8c1f166222cc0c48aa5146e0b0c00484e515ba2c2c19a8453039a2bbc5dd8c0b0c6a30ac62087b5160e0fbc4368891087e2f0c29c85e7038e31244fa8727008a086c65881eb06d233544938c99099a32ec456806f010e26d44a6846f1026202443e87f315e22b6a037c06f0ed102de45d8009008a22cc0a281eb0b121b9c3c386410cde20ac33284d309aa0c7445b842508b6167c442869b0afd002606b88b9054222c42ef8c0b16621ed45838aa5066a0fbc4368bbb1122011410d8cb11166062460f8a370d160b0c3c984e5179e114c56e888d07822c2c2dd8aef1786071c09c8087136a040c60980b7184e1c9c45d8cd51932133465d88ad01de215c02288b105420ce4345835103d62a7404d88b30bbe086c658818907b61ed458385891662307c039800915e22b6c3f9887d101211b46518cb9199e20c42f9845915b220bc6648cc3198a243c576838d100206d452082430e2503be68080ef10fa16cc3f9424382360f8a06bc1eb0b12035c37388e481af035c0f588b3008a051445d83db0786249c2d4867b0b120a2c0798ab90b3e24ac2e040d786a222c404d8683116607ac02281451176190410d83db04021044159814902fa1e1c4b686970fd21afc4fc8065050a048436c84d109662b040fa829280cb095c11a845c808b07ac02288b10bc62cc45528335146e0b0c22983c115de157c0078d01112622cc0c48589183e139456e8b0b087e035c45c8c0b0bbe16ec44a88bb10ae335403288b10bc600ec1e88893028a0f6c2c4825b0f7618a447284770ed62a6a032cc4900ca0f440a2823d04aa0d6415482430c5101960458c2b18820e4c4da87b5160e2cc4032808684872a2c03d891881af22cc449858903d601141e8800f028a0f6c37384b911ca22ec3f087af0f762212022cb31154a0cd451b82c30abe114c1e08aef1776153c0078d011126086c65888b30312162460f84e515ba2c2c5e1856b0bce071c06b88b91816177c31a8c2b1882335445d8c9901e611941218bbb166222cc0c48aa5146e0b0c44984e515ba2c2c19a845307822bbc2af854f178615ac2f381c701ae22e42ef8c1f181622ec66a800f1a021ed4583828703d6215c0078893043622cc2c480450242295415b82770992107c47282ee808b0c940f58915047a0ca4197842b086a215c00788930b1201144e28a5504ed0a1e0438c13184e03bc43e87f315e22b6a121cc4913ea133465d88ad102e33341a485f10cde0dd452a82b71256132432f877481af22cc4498589001e1b9c25c80d711761f843d7888481af16240f588930dce23940078ab910e221a40a283db122a22ec507866f01e60a2c2cf86bb01ad086e45d8857111e2b3c37e86fb093e144a10bc893001e01b20f5c8bd1176215c4478acf0dfa1bec24f851283bf1e1c382402799860e5c1ce8aed071a0d3403b8309004d05961a485f10cbd04761ad870281e722240b24073879e0472017c8bb0c822184378802f01e601ca0edcaa5146e0b0c5788afb166213942f041d98f1a07b2081cc1f03b1011611e83e70206011425b41d9904e068461541c7983e226c44a8c2b0bbe302431a41ab855a16ba0d0c56f069615da0c5c021003e0064458809b0659060621f808b0b76104a0bcc5090d6905ce1b9811e81df022c61580ee82e3307c60988270615022e5e781390115043608687c682df128c358835d15ad05ae43c834282d321642c487870b3e25b436c86110f6d056e5e28bd7145905563c989ac825b0a841a88a3082232c5c5e78c1f0a5e16142dd8bc315f20cf2084c43110f9030e45c88b30076030a06bc92b057d027e02c81451166182c2c4855502b5024e40784da811f1be4199408b8f262c7a03ac8570b12) (ReplayFast.packedGroup 6 0x13ac02e895b0a3215444c5403185ae08342a18a5e805b002445988b103ce004c013836d06d602ac10180f701fa0da42c4836f0062223c25c88b91176215c54588e510f2274c6058c49146e156c1f78aa50586114c435805d005a340464c83db02ae1e4c33780d7144e2314576825719aa0e1c1698121039a2eec3778881009a011c51f8067160e2bc43da8b0f03560312018c00911660174009802706da0dac055820306d2162445d885706de0d444588143147e0d9413f807b015a0f24249888f094219bc472872f0df61d8430e89230d661844303402d8026009c1b488bb10ae0dbc0854027917a14fc45e8027111e01b445d4027916622c4004801307fe003c0a040139176004c44780ef0012009c01681570b6200c401383db1176215c2c488b1002613ac3058009101e0a741d2881103be176445c84110132223c1018367010603dc12b81bb047e14542ee83ec806300240ab802d1176016424f8013027e03ea013c8bb117a00b404f801301f6127c09f4013805a00240ab80a5117a0f6c3668012803716a41e14013911e162405288bd116600b445d800902ae080c45881e70282004c00488b3005a050405288bd0132079c101888f0cde16241ed805d1176055c43c840107d601d4191811d07860c9c1e7806100de04840dd805f09a1004e00983a912a617dc11781a50346267411a801b00622b0424340138f6a2c1c45980a50012080c45888bd013200b4552833507de28dc161845310d62eec0ab848b110203dc07e81e7111e19bc2c483db1962017464c88bb183e004c6808a27070e2c3c28d854f0176177c06b80c30012029445e88b10132080c07b88bb06a21a0c57688b3154a0cd41f78a370586114c4358bbb02ae00b424588810f6a2c1c07e8a27070e2c3c28d854f09ca004c68087930cde16241ed8cb11932307c2ef868b19aa0f0c5e785a90b0a12ec57888950b5e2c5c5e18087034230ac0b88c0b09de009c0b4828500c9030e5768cd5078631240c983cf181616ec44a889f130213344fa8c41185601141ac80e9021902ee00480a5117a026445981e7111e0f6c02e802d1176055c45c868d0dce1e1c08d80750c420b6c1e14013840622f404c814103ce223c33783db00ba104408e80bb002622f205dc193117201cc07a806f008e04841c18388814b22cc06188bb0b12223c1d487a510ae00b4337800900ba22c404c85c903fe1d04099814f053221e445c80bb06ba07b404f84a304c6029205dc20300fe026405d81ff01fe237c3e982f705e203e44ce83030d32043c46b40c3911e1624459802d117600240ab806d0e1221d445c83b701ba0f4445881e702820fc406140dd91761c2445c85df10ae2b3c37d86fd181600240ab802d111e01b402c8aa5066a28dc161845307821e942c483ef10d622cc337866900ba326460f8bbb110222c404c81e7028208640d681af046e07746248119087e022c5e185bb1856021c66a8895188226d444f89f5129a133465188a7197a333441885f309be2b644178cc9197232bc21283f90c3a173427e842312b2290c23f845e818b146c088402d9176002421d844103a607440e78445020622f407685f7083a08d411780eb117200b4004805d088222ec222843b020603b407588b90cde22f420e83db03a610b421b81d1039e07240ab88b100ce0372016c8b309d6182c094841d10ae162403f81b7116200b408280f7018903b645d80090876111407680ef8c1616241ba83ec81db04ac5e78009088222ec222843b01d6302c337879311621ed45838aa5066a0fbc43685891166017403085df020622f41ed8cb110ae312468081d3085a10dc0e881cf039232640ab8c1f146e03f416a82c308a60f0406e841f04ee335413a8135161e146c233888d0b76225444f80ed0bbe32c445e812506fe093c661822301dd03b626880ed158200f4292847a81db0e3407b866f01ae208c5768257007603b409841358586289c1c340dd917a01bc0dd8121023e08ec268838d003501be07b88bd07f60374023806f01ae095a095c0091162162408181d3085a10dc0e7810d917a08f430a83c9071a02041c5866109fe107c2cb4103842e22ea07fc3df026903b60228c2a81d3105c3e540d78d0607640fe40098c5e0022062c4b704ae267c1d240b5841201fc04d8351071a03b2004c88f0011010620e820900fe026c26b8419028a0f6c11787bb079e0e32004c0c5117622cc0a28009016a254c06b8129083a0f6c45882090cde03a40078369031e12d4117823f0afe010445d80b50012035c094841d031e08fc2bf800f1166051421286410dce22143d7845a808322e403980b1071a006c14080bd0352047c1ab850b02ce144c0bf865b00821692074c8bb01d21bf437d8923166903a645d80c5001222c42e485890cde01fc10480f3016a035c20e8a3d0fc223943d78a6f0a1608fc3bd87670f3603a424986cb153618243ac40eb8b121b9c15c87e10f5e2b8a062c009005222ec459814501ae162445880c5001222c404d820900fe135c06b8419117602d420e858905ca10ac11f838d0afe08bc472876b0dfa144a062c2dd095e189c15c88b8816b22ec07580091162172406b83db01fe107425a807f0412223c459814511761e9442b8589018a03cc05a866f02d6274c211881b0a16027c54d816f021a07d430486b90d7e)))) (q (q (ReplayFast.packedGroup 6 0x1b203dc07b0119025645c86e709c2196404a4087942a025c043412b8de604aa0abcc1f0e0e18d40ab416188820b72046c19d08ca01b6557808d00d9030e2ef8c1f0c8a04744fa87271576030a0adcbcf0272053a0abc89f114a047403789f502ae137a061cc27134a0584449815a80db051403680c282b7278c455806f02b60df20b0c9e3115601bc22c815b80ce051c64c864282af055c03340ef8b2203bc1284157955e05120aac6fd06c101ce2548072815702ac254414b829612a20a7c793027d04d65e78a19029d020e09a8a87010503b65e780ec82a709f423c414f8f261912055c2df0156035a0a5c58f0ab619b20a4cccf0be5051e66785c680db33340364145999a171a037ccd500dd050e66a8836810715cc04141418b76020a09fc4bb112904f62b98894826b15cc44c4017802e0732072cadd039902d65728c14807300e44584021852a0392009c0130169006600c8020809b10cc0264129887604a2082c1051179007e00c801e80a7061c02940138026162a052c46701490136102804c8267213c433884c82530da4094413187a224444fd412b90ee160408740138026035a094c2550d3d049612a83d1029a27f41548a1a8243223c06441098212046202dc05b1231047660f85df1309034631181f901a2087a08ccc1f03ed043e0878840822322f41ec85e8821f2594423410d9172215438c410b802e2c3a082c41d04ca1f6409385028207215c2b140b58bc215b44748aa50169040625e85d511c103fe2028409015d03ee60f85df135103e621c88c70d320cdc0f4844a81ef177c50a40f588420d82050c0a108d630242ef809e81df03c425540ed82b6304a075c15d057903a634c847d078503965e7815481bb29ec13840d785be129a064c6fb0fc1031642c858110ea1792061c06709bd02ee51b80fd005d02d60178a98815702ac1a740b39932190a056c08b130900c644780308013002445d401f803e0392010c01f0042062c18640ab93d20fda009c2c313d2004a052cbcf0f262232050c567187e11c204fcc3d08d9024e40a8cca811f23b4453408d899a229a043cc2d1885020e615889a80f730ac621400b801621b203ac3ef10d501ce005886a80df3404457406d9a022142033cd01107501963ba82490eed018639a8241066a2afc21787e515f607345778585163e30ac62089f5099a32ec5878a9917862f5c5728c13184e30f44a68ca31972333c3a98ad9001621ac440854f0b76225444f88ab0be601842968d2a80c3113c234889280bf019445e405d8d2222ea02cc1b500b1014e0b1835e809b04f4080404b885201ca020c41b096900be00b8278804f161c0454017869e0e1a009c15315a500260268017001210e42c4844310ae02cc3d288bd06de004c0208013009a005c00484390b12110c42b80b30f4a22f41b7842b086a22cc30584eb05ae023c423841f016a08ba00bc0170012162419f8009009a004c0178053002e162418780411179005e004804d002600bc43080530c82005c0a18369013e1ab405888bd06de070c013827f028a1e5c02e83e1009619bc378868e80bb1954430850107ba1bc414482210d1d009e1b488bd0cf609843cb84a30d7a12640e54017801201740298017004e051432a85070cde1e5c30c86aa80bb009c02989271179009e026800904c2009c00b86550f2e206c2804027809a0984009867b00ba00bc0298641028a218400488bd07b6052437084c3053608fc01380e3013e2554107849d0eaa1aca02ec05301420132029c02f116613ac30582d7136613ac049402f8026013416e88b8804f013416e8013809a002400984390599004e013804d00260b9c1f082610012223c018802f00120134009802705ce09844478627006100be45e887b011a012c3c3866f005d012e025814706ee0872009c009111e009c009803190ee1302009c027111e002402980170026190402e88610dba1e1c3a1887b06a6052c01884d509ea23c4103405d828a19540be881b0f2e1aaa009c00900a6009c459860b09d613ec16b801280a70024013805300ba1cec25987870421017645e804d00ba00242bd802710c219040a28149013e017c30680610d72182424e84e908a2058430f83be80c307d40a288bd03ae05f404d89790d2e00f43c887bf018e0b4407c8145117a05f41ed835506d20f2c1e7838d07221d540bb405f804e21842bd805f004e21842bd881080bf1edc0268027117a017432081d7028a05f40a4849d0f0e1a5a02ec02700a6017c459880f10c2002436e896100ba077a02fc3b30099014e3378027117a014c004804d0c82075c0a28149067221842bd86dd0f0e167c3a187e911e61272029c0271166182c026880f0c8221842bd83b30936014a013c04d001222e40138261055e0b32013c02700120b3402688b905560ce448540278012223c2bd805f09aa134c013405f80be0024166804d04ce061430e888f0af60b6443b897500121e5c174854d0879017e459860b09d60b5c004888f0af6017c269802680bf15ec459860b111e0fb202ec8b310c2182c2bd881080b3071426e404d8c8e0022023c1f5019100c63cb866f049500b643b8036804f21dc3798036802710841a982508013004c0138589111e239437d802d0dfa147445d84eb0c1600c400980270012162444788e50df61bf41b788bb005a) (q (ReplayFast.packedGroup 6 0x4fc51b801f1362191403d8c27016a21f457884c480d7307c2ef88bd07aa1e4c5e78bbb156e002c440888d18161c1c1508351153a03f40f380a7144e2a7c03b8aed0a36289c51b88bd01fa177c60f83d50f262eec6588bcf1816011403d8c27157601ac4d8406982c2001202cc2cd117500e6002804d07aa22e4320814d03ce1104053866f0d1a1e1c37384b302be12742d4869513f60c7c01c404d916614fc026806d01a222ca026c8b3009a22f402c83b30009016633780050012159428b861d0af60da42208069111e016449b875f11760a7440789c080db01341d9800480d3001402683390566110446182670119018e578853280b322cc27c80d9016d0136459861d0b020014447893709aa134c3b580d3117500ce07e8a3715e2084a00ac441002a00cc1b2404984c20642002c005111e0134004853b11660f4402488bb00af21d44478455025e0552024c005009a131c06f80a8800b0134034803b03ce22f42c4888f07a2053400284730252095445d812110ae012415b82a9024a018c45c84c90d92038413a8056800b01a40a6804d07a200ec0f388bd0b12223c03686e711ca026402c881d0d9213b445d82b7000a266421d825d04b21b3459c831904e6041c063899501b6035453081170bde0d4c0ac400589da026437380090c3a013401d81e70b12223c115812115a20f343c68107132a00143698a6108be16e42f6857506f501662c488bd111e01b437388e510b2002430e8069029a145c30589370aca135426988bb09d6018c28a80d3116e016442d86770c6610ec0b1827080db002455b804d117a01a40f3803b07a2053445c80250132223c2c4861d126e0d042a080cf117628dc0a58c99183e2f3c15d8793111a302c2ef870701fa20742768aa50f6a32c46248a2708ea04dc54f801715e2169c1b38aed01761754036851b12c627d410980ac819f1bcc3cb877a80d322ec06786e710b222f403483691166182c00485170b12223c275861d0aca018c02c87ad0cee18e43188a8b0fae250c138823f06f605f427c40cf917a01a445988b91176223c30580090b120fb426984d50aca18741b4843b0a2e013403188b700021bec33b8633011a1b3414e83dd01b901a6459858911760484031c60b0b12223c56883ec8073046c01c40578256215c02682550682160408186ff022205ac45e841f00d208f4067806300ae0892088c10304a60442085c4e109d622e442c88070365012637388590b02040c09288bc8067012401940e7835e0032017ca9901fa00ba06fc4ed1039013600488bb009a0344459814d11721e1c37387a9021a1904403858910b2223c30e82b70e1204ec32c86570a1622f433284d50bea037c2bf87ad06ba176c21d823f02f62a2c10a80d915d21a6c35287a10aba111c21340b79166120c2b48537016d034604a88ba819316240128936809b032402686f3111e00943cb877a819301342c48877111e22cc30583ed09aa134c3798037117502de0b888b2803f289c55b8a3701fa007c03b8963081901d606b8ab7142e0342026c8bb00ea040c026874100ea215c45984eb101e0f94263849f00a60e5433e86890ce901d645d80b70cde223c06480251056302c2c480fd146e039c16f8009156e02ac03a8793179e32c42ef8c1f177631243da861d126e289c552801711022234383810b144e2bc405d410b8a36161402280c3023a26c44fa8b17021631242018c9900d9042e5788462819322ec459888f01ce1604064861d15a224da073c04d0e82013445d80b7111e22cc04c81770c1614142418481034e182c03f88bb101e13ac45e8291054a107405786c70cde160428a85a311461b540b684c903c605a413885d70ba2165436d865f01ce1b2a05bc04d0b9622f2042c36708220a9400e819b050616942d686b70629016e46d8484809b002455b87b5160e002c2ef8c1f1776312405b817f1962013402d8bcf0f2619bc07e80ab0782220444680250326302c5138707146e01dc28d8585018626c458b8af103a901de51b858f156e221c068405b809a05fc45e8581016e079c4478bbb001208f407e809900fa0d6445d885700b622f411e8025056e0214605858106b201dc30e8937154a32c455b87b5160e002c2ef8c49144e2a7c06b80ab15da186c4408c99146e042c28d854f02ae2c5c3cf802312c6236c2ea814913b2246427f8b048293107c1f587b911c102162c08ab90cae107c042405b86de28fc545805b05a901de03b84611539034608589db14c501360bf8cb1117a160405b8009156e1ed4583800b0bbe307c4478bbb18922bc412083c1110203f430e804d179e1e4c337888d004a064c49b8c0b154a1c1c1a7897b0a36011408e89f50e4e22ec64c8aaf115628dc51381d5162e26c455d8c27134a190c0a3814906fa0be466480930806103c08c404d81320da402582a50876053428f807d06b208f429e804d0cc6097c1e580d1167105fe43a8009111e04bc45d87a500560adc0aa40b7911e22cc2c0860b07da135426982a7117613ac4078857053a2b4445b83110afe18dc05b40f5884603d20bec4ff070905de3a082a6812b201c04a417189061b120b7c78709621c6a0b4c2710c7a1b6c2288803048e0a5c29841678f2619120b1c0d909f1057e122811282bb307c2ef8ab2812f1e4c55d408d82be0574226406d913e) (ReplayFast.packedGroup 6 0x193c59f401386b222f428781270091004645c888f0032105400a85171166001c025807d01621ab4152817506060bfc2938457002203042c68013096d007e22b841501620a943568175001e08c2009c03500860d6403f86670b6a082c0fd818d03321a6451c400d946e163a003c0150a46149400c88bb001a03c43208861019a001c2108923100e05bc152830700a9001e00680151176007c40389230002006403f84150a46149407880cd117a1904089865d0f0e21844d1836901e619bc28b88b30a4e003c2bf88b7002608fc10a83fd05e62ba448e83c307ea013c18c83d30f361a6c113859f0f4208b4402826d000e09ac0f980e1007d007e00c80150a46149407880cd10c2190403f8415054a246402a823f060e05bc2bf8922801b223c006401387ae0102006caf10012005445d852300ae006445c859b1892001459880fd0012005428b8aa5156e289c0558a37002e2bbc60584e50026022c08e89f51932177c60f8bcf0f2607944468707113e0a9445d88bd19622abc455800d181622e464c88bb179e2eec018815d0c86011a00ac88f002a1874002849f05b1005644780050c3a0b6426a84d30032005400f88bd06d21624007852914d60e0442c86e70b1219bc3c38415117625ac32088b7006e046c114803d07fa00a4159823b00f2013200fc0150b3619bc0138053003d009e07988ba803f223c45e80050c3a006400a859b004e012c1b4866f054a01fc20a8589001e1b9c535863f019a1e6c048894906060bfc1678045003d009e459860b0b1214a200ac88f000a005430e849f05b1005664c88bb000a002430e801911720a942cd8c49117a172c3c98af1156e09045e78cb10bbe302c60f80fd1662162444780150c26289c5dd8a37154a07942178017002626c4018888d15de04e4013813d02ba03dc44f864313ea2abc4558047828e050c01982f91992024c2018108803322ec00c88b90dba201c32081130e420704023857f1245011e20a801911721b7432081130e7a016445e8369008e01f417583d902a5011e1b4801911721b7432081130e3a1c8403f873d0f0e25ac08d80e30c3a00143378701019a14c421c802901360acc4ae849d00f2162411d8235050a07c42948487008d009655b8b31086218bc55240199176070400c88bd06d2166c152807f082a02c402c861d000a0d6403e850f020a0f6411e82eb004a048c09381e1058a0b2c060888f08920004337859900c5006645d859b082a016430e801880c7248c16c40198f2e19bc44780630cb6148c00c40638c4a0ed200cc00505b222f41b487970cde16243798529068a006452c858914d60e0437982d909aa1e5c33788bb0c4a215c45b8037107e04cc43784e30a12253c298839f047e278202cc61d000a22cc28b860b0b1214a2029c49f032501360f888b910c219043c3804d04f605ea026c8b91166014c085404980fe06fa022c15100fe011402083c307961432022c3dd07a60f5c286828f060605e201ec77f0c56093432f403982860be4019c45911260df2018cb23002626c404b4025917a09f4468401f919e02ba006c589075222e400a80050a2e22cc1e8803b0b12148c29284c911ca2504293822300fe0d04007804b14e61b3433d825d07ae0f4c46780ff001a288424b80bd023e007c04e85eb0195007e3008775147216941638090802b001445c82230b120d0400783690162005400285c2802b22cc488804b02621b3412e83d707a6233c07f861d14420b6404e86c2800b007c002819f1172005418980c5111d005645e80050882007c0cf88b904c20f6407580150f0e216437388bb00620094320896b0de20dbc22d817b09621962012c8bb003e00140cf80a7029a0092018c8bb003e00140cf844104c20f6405383a70602009602488b30676025200fc8bb0012007c2118056803f009445c88bd003e15ec002804d014e079c30e88bb006206f414285d309e21d0417489710b9e107c04082b306a21e1c36787df090e22e4373810d0cfe00d43a74031917a009401c88ba804b0094026801f000a22f42bd80a703ce1874142874105d225c41b3841f090e1bac0964025803e013400282ab067222f40a68441014e079c0188025117500c61a888c301ce099c13488bf071205cc54f82c0804b001419c801f055611043cb804d117a029c0a681e7004a19bc3a0804b06d215ec15b88770c4a040432483dd125a15243dd826704d20f2c59c8389040a07e407f80f914421efc505803d0236028c4ac401f80b2302445c8009156e007c4cd8565154a0cd41fb8073095206f4002804d117a0f543c98bbb1962079c5e787b5014e22ec64c89af144e10bc0728881111a018c28d8585008a00cc4d88083157600c43468c1f0236309c50489ab00f5016600f82850af622f40268005014e079c30e8059153e0ba44b8841f025901660b08004803f007c45e80391175007e0268009000a187445e83d500b201a458385df0542307c65887b5117632641a88a9d111e0324552801f00120014026861d00b2223c0648aa511760d4464c8069160e19bc15080250f6a2adc06b84a9091601ac079857b0242223c15b84ef0dce03bc3c388f50966107c4348525146a0ee4183865f04de1244365401f921e258c3c98bcf17762adc005833507ee12a42458881111a03f419c80a7144e10bc531851b0b0a))) (q (ReplayFast.packedGroup 5 0x5045758ae909120134488890f01da013c0438c27177621f42328809114a01445578145028600cc17c8cc90c862bc4050400391760024001842300ad000e0038011054a0064293800b052e143c05f88bd047a0f6428f841106d218742bd800f0cc60d6445d85a900e2017c178893d10ae000c04085d500ba20cc2cb400b911e22ec5e780051662001c0048ab70c5e15ec00684a907822bbc3da80fd144e2c1c33780190a4a002c03b8a99027200442ef8793154a0cd42af888d183e056c51b8c4901e6148c264800f0a4e22f4208836919620a94459804b1932227c00984c9117a001431788b30c3a15ec0f788cb09a6142c45b86370afe0b8411f830305fe0c14074847d06b6006c1c7893d0746175408a4013802a007454f8489002602745068135143202d4415892b023a03ec0ae811902ca2abc3218093114a051401c4015944e1e4c5e788bd082232c415280150912004c09a8a19016a047407d815d155e190c4558147028600cc17c8cc901262bb408c80cd12ed002e45e801106ce03f400280091662001c55b862f001a12a41e08aef0f262f3c55283350abe2234513842f1962177c4598c1f0f6a2c1c1d9818b01362eec0cb858514c604fc54c8af113622b6c32287f3023a21f405a80fb184e1c9c00f833910ae001400c85230a4a18bc459861d0af607d446584d30a1628dc45b800b0a56000c1218448803f2a7c576801f114a278c0a2814300660be46648c990c85007e3c98bcf146e028200cc011117a104415280050c5e22cc30e857b07d200642878297017e223c00f4019803222ea00fc4d900b5006644780050af618bc45983e90c3a0b6451b809d153e002c6248c99000e1ed40028b310012289c07e8b07146e01d454c857b0c5e22cc1f4861d05b2027454f88bd00220d9c2698a550cde1e4c5e785290c121044013836919620a942ef804b183e2a9455b84f7116e2b44517802b0a560c5c31b85c1050608fc18d84890606236c1828013143206ec57680b5032a0574411864300762a846648af117761e1c6058060802b19bc011808506b60b02005c011183e177c5e780051662001c0048ab7144e02ac1e08aef0f6a03f45838075153204e400580a5029e22f41b38793196218bc55288b30766062c5dd819715da26c43228013023a2bc405a880d08d603ec04f872713c6023c0a2814300660be40598cc8802322ec44780050022001c292852310be15ec43b802d09a612fc05187db0b3a2382009ca2715e20082008c88f0de622ec002857b14aa187416c84d30059001e2c480070032005428b88b300fa148c29288bb00221e1c078801f100e25ac491811b0026) (q (ReplayFast.packedGroup 4 0x1e447894b116a295400785230992149c458862f1166187400180110fb6232c0038bbb134e022427688bb023622d4001894b01a6169c2de8a8e800f22d44a5888f083e21d443b800315e222c43c9862f14aa003c59887b5144e00240068ab7146e001c00887db0c1a22cc30e88cb048212944c98aef087e03f445e8523099223942ef866f183e32c443888690c2e04fc00584ad1176004c04d8a9f193222c407e8a27001232c445e818b025a243c4b180250362059c08e8465114a01bc0198067028a2abc07d80b5017208ca009ca27111e31240c9806518160ef406180250361002e29184c90015004644785230992134c06988ba801f22d44a5888f14aa000c58c84d3001e1bec56888ba801f034c45d400b911e034c45d4007954a00ba001c8b1116a000645d800f000e000c45c88610c82201c3c38011000a18bc459857b111e1a3438482b70dce080452a84b3117a19641288113116e000410a85451222198a003c0050012001c06b87b5160e2cc40058a9915e225ea005c00f01fa00440028009000622e4403800701ea22f42088369196219bc3c98bcf193219046048c1f0c5e2a94459857b0f6a2c1c55b8b31111e1a3415b86e714aa003451384b3146e079403b80cd0226094445b84a9002e223428d80010afe18c4045823f0ae2) (ReplayFast.packedGroup 2 0x22d400280031176223c52a80008007162445a40018006000445a4003911e162442b8003000e000c2884005800a22c2000c0011161001e45b86fd021d000e4588003000a22d2001c8b5000e22e437380031296223c52a8009100e22ea004c0d31175))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000088080005000000000000810008000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000088080005000000000000810008000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000088080005000000000000810008000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 100, 107, 156, 158, 175, 183, 187, 205, 207, 219, 234, 243] 0x804000800a000088080005000000000000810008000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
