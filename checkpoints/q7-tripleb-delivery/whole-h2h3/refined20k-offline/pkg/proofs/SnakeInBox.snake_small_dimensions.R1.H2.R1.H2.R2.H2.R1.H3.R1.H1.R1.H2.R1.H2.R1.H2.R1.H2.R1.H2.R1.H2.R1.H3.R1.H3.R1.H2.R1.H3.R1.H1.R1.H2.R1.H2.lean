import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x16228448889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c436831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5602c)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1141bf)) (.fork (leaf 0xe61ac31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x132834))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1aa2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be35c69897)) (.fork (leaf 0xea1cc29833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x73066)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10e1ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb1d5c2b6)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c631461883)) (.fork (leaf 0xda1a432845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844f89d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778ed)) (.fork (leaf 0x11419b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a855)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11518f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb9d6c236)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d239c64869)) (.fork (leaf 0x13625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be3646b897)) (.fork (leaf 0xee1d439853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1622a452889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10f1cb)) (.fork (leaf 0x1d21c434867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d86d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6589b)) (.fork (leaf 0xea1cc32855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1de3ac738e3)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca1b432863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1101ef)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43b839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea15429815) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2744c895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2b45288d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21c434865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1a433847) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11a804)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c632c61883)) (.fork (leaf 0xd219422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728ad)) (.fork (leaf 0x110197) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x19626c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722d452895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x85)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xbcd722e2)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5a034)) (.fork (leaf 0x1722a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10d1df)) (.fork (leaf 0x10317b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d452895) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x107151) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xda1ac3282d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844e821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744888d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232463889)) (.fork (leaf 0xee19c23827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b452825) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c53867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61d439833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45682d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043c841) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xde1a433827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c631c61883)) (.fork (leaf 0xea1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239471865)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ba354668c5)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744d88d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2e45a895) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbbd702de)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61d439833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x6704e)) (.fork (leaf 0x1d22a452889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021fc3d877) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea39462865)) (.fork (leaf 0x15a2744680d) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb0d5a2b2)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x15222414809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e891) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x114a27)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19426845)) (.fork (leaf 0x1e22c456891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc70881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb8d6a236)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a432829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc53837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1a433827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762744d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0x101153) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x110a1f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2444788b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d436865) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c43786d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x87)) (.fork (leaf 0x1ce2bc53827) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c72869)) (.fork (leaf 0x16224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xbdd742e6)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c434851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde14427847) (leaf 0x5702e)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2f45a895) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x102151) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227448821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1161bf)) (.fork (leaf 0xe61ac31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432829) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0xee1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb255d2b8)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631c61883)) (.fork (leaf 0xea1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744d895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c470881)) (.fork (leaf 0x16e2bc538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xba56d236)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x13625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x6604c)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846f8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045e8a1)) (.fork (leaf 0xca18c22825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe618c29833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1131ef)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba15426845)) (.fork (leaf 0x1822c456831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x10d18f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb8569236)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3346288d)) (.fork (leaf 0xf21a432849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1a433847) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844e899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3ac668cb)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a26c4681d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbd5732e4)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5b036)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10d1cb)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1141df)) (.fork (leaf 0x1021f43d875) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722844c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10c151) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10e1d1)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1c22844e821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744888d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8b1)) (.fork (leaf 0xda19431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x10d1ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b454831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b806)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61dc39863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62744d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc35867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c71867)) (.fork (leaf 0x10e18d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb355f2bc)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x128820))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12581a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d21e434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e2744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb155b2b4)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19631461883)) (.fork (leaf 0xea1b434865) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1161ef)) (.fork (leaf 0x10f19b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e434859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x11318f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1c61cc33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61dc39853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21e434865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb5563234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xda19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844e891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d63346584b)) (.fork (leaf 0xd219c32849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422744a88d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11d80a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4a15ac9630cb61a1a04ecb070c6a0272159cb010b9628fc38f42b1858a0afc0a642af88921144038847f02a10ab658085c90e9e1c9a155c17b0dae1b3a154c17108d90a9e5898a9915090a960bd86d70d9d0a6e42c8914852f24745dc891a852b07645814293935626b40a742878aba14ca140c56115a22c1a13bc92304ed09f61aa8357029909ee09d88fd04ef249c0af4275960e157404c823084e72c0c3a38bb10e8109c608c811b02a109be5568a990a7509b646588cf029d04ee58788f9027623f2135c34d06920532134c35306a20532133c327065a0542132cf9f1f5d073e0e78df284c7073c6f84261839e37ba12cc1cf1bd909460e78dea8337066c682424f8336340a125c19b1a0109060cd8cfe8477066c67e417582ea33da117c17519e908ae0ba8cf2844f05d4678422582ea33ba0bbc17719b108860bb8cd6843705dc66a421982ee334a10ac17719a1084e0058cc884230704639420f838231c2106c1c118dd082e0e08c6c841306a462841b183623102101c1b1187d06d60da8c32838b06d461841a5984607140d28c1483ff071460841fd95f221420fccafd0bd107de57e85e483e72be42e9409d95f602720f4c6ef0e8907763a586dd0e49076e703885d1c11073e6f380011bd1072e66d86e519b907260ea8b0283732c3402b83210066043a0d9ca5b1606018458641ad935e26c40a741ab83661c9a017c2ef005e0bda0d3cb010e4a2e4c391419f9892312c3108b0482ef33340bd8cce82eb33ac676817382e61bec37e8b0702ee2c420b9cb0302e605d458386ff1621067666d8b5719b9066e67c817f19f5062632e8b0881fb32e465b8c8d16a102de07e8ca28017002c6598ca3020a002c0df81c1196602dc6318c73190a002c0e081a9196602dc65a8c9b193a32346408c7103923182082cc77169e31e205bcca318b22d1462d400b839602dc0e08c75037e319c0dc8c570362311c082819b033a067c0d3818900163eb47d58bd68017002c5f2418983122fca0d3c1ab17f9067e0d38c0a833b067c60d419b833630aa082c1ad187102de0e081bf035206c40da8c89191631dc63c8c7318c6319462c8c53188230cc08281a5033a304c60a8c0f180602dc60041059846041460e41cb838206fc0d48c9f194232340e38c8518e631940e4cc5118922d0462541c7991a31dc5a58c78838b07145ff8163180107160ce8c02838331a40be8c6a837f06a40dc8c54835306fc0e081a9034a06746128c27183e304c60a8c0f180602d460041c1836a30d20dfc1b1188506e60dc81b5035a30da0dcc1b1188906d66168003185d06c661d8179187906b60cd81a91851066e0cf819b1831067e0d3819f1811069e0d581a717f506ae0d581ad1f563ea45ea41ad80162f8a0d5c18917e106a60cd81a5182d066e0cf819b180d067e0d3819f17f1069e0d381a91f523e9c5e941a980162f820d3c18917dd06960cd819d1809066e0cf819b17ed067e0cf81a51f4e3e945e841a580162f7a0cfc18917d906760cd8bf5033a067c7d18fa11799067e0058bda833b06245f4419b833606747d28fa3179d06760058bdc83372fac0c4cafb17cd002e57b8bd8801300245c8800a830f00245c7800a830b00245c6800a830700245c5800a830300245c0800a800f00245b4800a800b0014597800682ff0014596800682fb0014595800680070014594800680030004593800282f70004592800282f30004591800282c70004590800282bf2bf457c8b1a82a32bec57b8b18829f2be457e8b16829b2bdc57d8b148297002c579800882932b9c005414795ca002a0a2ca770015050e53a800a828329c4005413f9316002a09ec86b000d04ee434800682732194003413790be001a09ac839000504ce41b8002824b20cc0014109905e000a083c8270015040e412800a82031c4c00340ff8e1a001a07cc70b000d03de382800681eb1c0c00340f38e02001a078c6cb000503be364800281db192400340e98c8e001a073c643000d038e320800681c3183400140dd8c06001a06dc601000d03662ff800681af17f400340d58bf6001a069c5f7000d03462fa8006819f17cc00340cd8b72000a063c5b70005030e2da8002817716cc00140b78b62000a05ac5af000502ce00385ad000902c600385ab000902be00385a9000902b600385a7000902ae00385a5000902a600385a30009029e00185a100010296001859f0001028e001859d00010286001859b0001025600185990001024e2c7800881231634004408f8ad60022046c5670011022e27f800881130fec004408785760012042c2b90009020e158800481030abc002407f8556001203ec26f000101ee135800880f309a4004407784ce002203ac189000901ce0c3800480e3060c002406f83020012036c17f000901ae0bd800480d3053c0004067828a0002032c0b70009014e059800480a302c4002404d81520012025c0a70009010e042800080770204000403980f6000201bc077000900ce03a8004806301cc002402f80e20012016c06f000900ae0368004805301ac002402780ca0012012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2c0a280c72716010dfe1bf8b0e89ff000441e44fd93d22c4227dc9f1162113d64f58b1089df279c58844eb93de2c420c3c1870b15135e3ed8b08899b1f5c58444cb82fa192a255c8ff161d12a647d8b0e893b000413c449b91fa2c3a24cc0030c0d125e0bd8152870f0e1c587449582c600d215ec005057911de23b8b1088eb11d4588447388e62c420ebc1d7160506ee0dd8b00837b06f4580449382f61b3a11ac235160d08de11b8b06846708cc583423984722c1a18dc31b161912463928b00891f1c7c580448d830e2b82191c32316190c6618c8b0c89172a2c589400980122baa244ca831625121e3ee8b08890b1e24582447995122c4a238ca85162511be29a8b1282f305e430744538fbe2c2210dc7d9161108363ea8b08836b00242c94105890a122c58e40c18436030466080fd196e32e466186b31946329c64981b518ee062463c40c188a60834651810508a603040da8c9518f6082c1f4819f0406071420c81ff181a2cd46074105991a324c08281b4818331dc0608c7886e33ab41b88eae88d31f5c5844467960a187c54c86e50f1106de0db8b0088cb032c064814c88c31fac30f868a88bf34ec3a98d3c881f103c0a641e996061d2c0f440f5960609cc07a874f02bd117652d845994522eec510441988323082106c20d19550c361868f7288ab0c347b84453841a32b20cfc19f18990fa61f48c5c888b294c514444385822c3221fcf4d1e9e10fc2798b10888313b426d8b1c887f3d3452e8f4e865f396c1978e5c887b36343da8d8e88772c143d786dd0f2103ce5828b070f5e1e4407987a688733ab44948eae81070bbc04182f0886f1d7c100815f086b00140a844339b9a071c6e544319b3636746c68d8f1b022d9c6bc442f87722d241e1442d90221f52215c7e90fad10a60b88474884f0bdc59982f2884b0a3c5874423960e08e41188475009a0e4a210c1c710162c0c278806103910efe0b7816d160e202c58143ad95322a74587828f08910e461df8b7507710dee58682c107e20eb218fc92512422c7a143c8cd11a2097e1438b1284270a2c23f844c841f13a40c884bc84132b6c2eb41c79612097c40a8b0283832c0c37c837a837f0e444948b0e83530c7c586419d8816130c224419b88e22c420bbc1630b7505d65828791175a1e3207dc6db0f1102de58386f10f5e1e8a005c19d0842066c0ba81b119d205dc1078209001606a40df81c1199232dc6658c77038e02dc63c8cb9189619ca05bcc5118ca02dc63b8cb701f6316205bcc7318c231c46438c9b016e32ba104c2091902084c07e8c96841f084c07e820f193632c40058cca8843341c688419d9a4a348c2108d13033a3452210c1b119ca08bc12782219a0e343a0d8c2210842083465881b1041e3272210ccc7041a32ac6518cc519722d4c65b420d8362326464b81c7036b069463e41b1834a082464141a5841a108421181b1036a10640d24423833e313a210c3e918bd106660e8063183d105e6ec80071bb5100670a80051c2d0ffe5868e2305b238921facee107ea3b8a1fecf4309aa3d12186c30d1ede152c7b6430d861a2c4a1fdcf8f030e3e42108cf9700123e62107c209190e08441f481bf18c5082610783fb033e08221fdc3e918c1076e5868e091c0e076c1518b10846308c458343ef960a2a5c1f6c6e30f110fa662c809b18b50f9e65b8cb907cb1b0c35e815e83b316fc34341d59606075403581d887bb05f40a843db8b8a1c9a1e7c6ef0e850f2e00082c7050609e21e3cf2709323ca21dbc8f7161d0ed63c38b0481eb2c0c1bd80f50e810ebe29c8b12875b2c34133815100ae0b221d2cb131582268c54143a3933626740a743a18e422c021cdc6ad02bd021617b802f08a21124042807102a10e560b78230872711fc2408150871f108c210814c871b2c3c47e8bb711fd0e2e13382f0871323e45874385947e290c14782ee87071afc3608b1e870327ec4fb89f513f2057c35c86bb163d0df679389fd1e510b760ad82dc86f71cfc58141fd961e04ec47c829103f9018e0318b0c849336341248d8e86f31b143638b1e86ef1854343437596062c3419c84e906260c640ea807f00d605421b6cb090fe20db2186cf6d1ede0c3454d8b0e86e71fc43eb4371927224cc0af436f90ee26bc511436d9612194440887d886d70c045414369934e26940a7431d863a2c321b3cd411aa90cc64808b0e81d3101419840e781d2039c3424361893e2c720efcb0303be2d6c14a435d8db21b3a0c1cf5703063d621adcf271e522824505815e868f095c08a43458fe22c221a1c15f108e24021a0cb43021d0cfe1de8b7d07710cf673f8e9483033bb40c08eee866f3de419b433b881614d219ccb0d09d20c720c2c1851f050cde0c28f80866b27dc4fa8b1e86671bd415543318a9214f2190c9ed16210c16566830486272c0c274829486231d343a88b1e861f3c9c2418f28861b3db42a88f6e830b3df40c28f7e86132dfc1e043058df21e82180c8e50601027e58487f1102219443ec40198032027a070c0e1029d0c06471814e83bf077c58142ff81d203e40af42fb90ba2c4216fc97712c60ef216ec44d16de113a169c91d1786245a11fcd8d047e363a167c7dd161109ee13d8b0e85932c3415d8b7106390aee1908b0c85730fc4586409b813618d458342b396021fc415942b78a6e)) (q (ReplayFast.packedGroup 6 0x11f42fc41c18df2296c0e080d30a05146658387af0a31180e249814e818b3a9475d405f80be0312150c2a10939022e0458b1c8c03123c06b84908bff28cc51e8b1e8bfb3c7c79741bf837e05422fdc55307ea06142af8221066e093a082c10502a117e623d8b1c8bef1ec40af44dd89ba2c422facd6b1b0117ce36e848489bb11ec26e84748be31ec431585068bdf184c0bc4343961e09ec13b861d068517b613b815f108e12aa2f5cb0f109a2aac1c445e98c5e05e22f3c4d9097917964b685cb0c3e1fdc3434551955a154458745e18992012417745198de214620bbc5c102ed177e0c9814c88131024203814c883f26cc589841f13522c422eec2f116da0bd22edc7e90fc103b6587861d0a1603b424d45d78aa2152423c45d593f227ec0af45d383220dcc580440f947228b2206c40d081d031601e80c5031e1252074c0e9162506f60ad81bc8ba3081c102814c8b8701042dc416b82d6125a2dec41d083605322ddc1e303ce05422dcc28f09a60bba2dbcb01008e079c0dd45b5933e26840a745b3824a04d4277422b96121fa4243420b8a6e160c6cc853d039e36b410583ff0b1636141158e3d0a7e16446cd84171cce150c19e8db11cf63a3c10c82411c7e394c7348e7d1d22165c753859d1d76167c76685a304c2154c78081851e1a08bc78f82111e5e0cdc1fa855e8b633c1c78c42599dfa3b6412c454f9d663b122a6ce891d45152e7448e9c8a87398473b453f9c6e392a20bce371ca108ae20b822a87ff105c1ff453d9b2636a229dcd931b5d14e61588d7c8a6f359c6be45359ace360a11dc23b1aa900d601a8d328a6734646994251806a34b2113cd191a59080e0ed854f1d3d076e0ed854d1d15076e0ed854b1cf1076e0ed85431cc5076e0ed853f1c99076e0ed8203044e09446fe41db83b638e2101c533040614f46e045338a6214ec6d54531885614e46ca442b856214dc6bf42b1856214d46b442b1847614cc6ab423b842a14c46a14215806a08ec6974035844a085468d400f961206442158b00801b003c006816300ba0ac401a45af87f2260a21bc75903f610da2d6c99702f61bd436d86ce8b5726242f8456994da17ba1fecadd0bd90fee56d8852861b2b6c52841a5834a15a20e2c1a5194e07141fe8cbe844b069411283fb1951060e0c1830c8ac3060c2b045538aa615822d4cf251e69169e7918f348b4b3c9479945a39e463cca2d0cf031e25167e7818f108b3b3b44131459b9d563b022cccea91d81165e7558ebe8b2b3aa475f45939cfe3a5a2c8ce571cd9163e72c8e6c8b1b3964737458b8496390a0e7cdb5039d16266db81ce8b0f362c6cf45839b12367a2b8cd8b1b4115be6ae8d728adb357c6ba400b8016353a2b5c00b1a9915a66538224834b15a40d28c7e8ad331ec64a42119f0e0842127cf85042108be7c38f8a84433e147c540c1818234da0ffc0c11a69002e060800b1a7106c60ff8d1c818315a4110824f045e03040d88ce68ad307fc690456783fe347a108cf89042106167bd8184861b3dac18645619ed20c3222acf6708a9157e7b2845483073d040c145539e7e060a20ccf3d08310fd679d841887d33ce41f442639dbe098a130cedd04c1060676d818107ea3b9a0c0c1811de5153e743854d9cea152e72f85439c9214fe0ed8e348497381412542419c060902115ce01045510066ff822a87ff37ec11341db84a20ffc2008df903b6382a200c4011c310ffe1ff8e26839f37240e742199b8e0862105cdc5041510ce6e1820a882f36fc10142518a7a094420b8dbd0866373a20bc4171bb914f66d3853b9b2214e66bd85379aca14d66a985339a7e14c6695823b842a345a112ccbd038908561fe85310476089466f8cbb042914c66838d0887fb32941fdcc7b1921067e607819e84cb30340cf421184ca08441fd8f94842308447ce426584ca0ff41fd8f9287fb08447cd418383063d541fe8f4a8307060c7af441988323d4c1fe8f488833060c7ae43e987d23d441fe8f4687d3060c7ad426384c60fd4775426383023bda130c26107ea3ba2130c1811de9096612c83f51dc909660c08ef08497092c12c81db1c2509662008e2084970ffc71742418482092c0ed8e108497100470f424187fe38b2115c22b0482076c707424188023872115c3ff1c55089e113822b03b63832115c4011c35089e1ff8e28839f073c11384331bad089e20b8de48433098c10c84331ba9086620b8de28417098410584331ba5082e20b8de08407096410184331ba1080e20b8dde83ff07fc12580c119c608aa0ffcd071a1907160e28241044e086467041c59a0e342a0cfc20b07d2067c10181c503fe10621fcc3f916190ae643c887f05720ee21e7cb030e960f3a212ca97153a2a64212845087b728a42798b0c82a705ec204815902a50eb6580874f07b50e0e54b83ac86bb05ec1ae42dd89020b721c0c9f513ee0e0c1c0427980020a0c203827886ef19541bb452f95822c445628ac705522c1a0eec1dd160114b60e3881e8a571a245ce868e8a532c143c88b9f0f1d062e0bf848102ce078c0ad818a86832c4c29d8b7f0a6d044e1a08112866726b419940b982fa02e2292c7411605147e29d8b128a3b14cc589451b8a7a2c4a236c46d162114663d38b068a2b1e8c583450b8f1a2c12284c78b1609141e3d28b068a0b1d0c58145038e8a) (q (ReplayFast.packedGroup 6 0x6aa279c4f31622296c27c8b028acb2b442b28b0689e713cc58646a1960a1ffa05cc0210171192e52d89a30c950d2632886a081db03b4582428585a20d24142454f814a153a0e5cb091022072a0dec1bd160100f605e803c88532c442ae84288eaf029c3ab44838946120a34fc69f161d1dfe36b84928a131424299c5310a65044604b81108eef220c440814e8eeb2a6423c4771958a11e23b6c6d709091dae7668260854f2c4c4d882a68ed32c4c4668a990cad1bee46686fa8ecf172c2e682ee8ecb2c042df833a8ec71b6c249454f8142232c42c854e8ec319f417b448d955212320e0c8570382057a37dc1ad15321bea3aec757029d1d6e208841302990f161f883c48eaf028c04a865c8ea310fc2cf474786fa2c423a2c21504760d9c0f58d26872f0e5c21c8b0e8e87044459d81148e833adc39fc6b91d92060239cc7f1099919163a78644872f3ab41cb8eae8e6f32e40938cb68e5b2a94246472b861e0d6c588454f8746211427f42598a9e0962393cf0b0cd51c96334866706d11c8e4d38a208e430f34587471f961208345d284868aa315445824169962212040b4819a8e2f18c42f742d985b22c32389cb071aee10f4388cd811b2d1a3658085cb0d19193e3278b0e88db092411f8b1c817309c405c408188da020423a443b960a1fdc21d470f94aa297c18f4305860a2c1a386c8dd11c2053a1dfc3bf084110c66ce84311aee36021b0cf271e520f1c1b042fb9b1a1a9c6c74105820a0bea373c2f316d60bc2363c2930d8d1b96261838a82bb05743728b008907120c2508b1102a22824373470b9d9a3c7c13087098ac63c32383c4e903911c1630d815e8e072c4427284748e0319a4333814e8dff042c5a3810c8df72b1454643758df62c2219cc06106710c4e58884fb176213d201bcb0306ea2c34581805909d20c7401b831280af015c08946fd8fd6187c34346fb8fd21332376ca9915191ba6022838b85860e2a373c00302bd1b6614780848dab216427f46d1960e08e45a1823486eb01841ba46cf87be1782366cb090fd211a235ac6b516111b2e42b89188d93095c0e446ab958a2b0435546c795822a3235ac80b04551aae58886b5160d06ee580815d037512fe087804b02150386066813301c10e6e0888113012e015c1c94201897e179a0fdcd3b1a7a07ec100815085131aac1cd411f85120bda08ec11d023e2c7219dcb010dc628e424742a39626152419d410585462c32035cb1108da11dc03581048cdf0624229464d92d225d458f4641961e2a6432945fb961e1934254459d9612196c234426584ca19020e5c65108a506c60e58d2916062c0468a81eb036234c46a2456784ca17ea21fc66f0b39096621f866f04b10fa613283e8830319bc0c045318396159a1ffc60507fd10063028400833f072c0cf85311b5d090630282408b1718142c541ff839607fa362c1cb036100d60cf81cb006903060e580c083b7067c30281cb03b63a7229cc1cb033e14e2215c1cb033e10aa101c19f0c0a072c1014251833e072c12846bb833e072c2988da88477072c0cf823a842b072c0cf8214844b072c0cf822481fb072c0cf80fc841710fc30282650cde082a158c1cb033e0ac46c1456f801615ba2b6c00b0ad9154e1328552830709940c1456184ca158220cc26508310fd613283f48b4310fc2d0459f887e167a130c66f04c1098e3378ed304c51ae621f8efe8ac710fc78044e18caa19640a743f38ac613841f9825b0afa06d235bc6550cb206b235ac16f092d1a863f586a0885b10b458446b1886235846b546af945e28d458f469996020eb42e2874f0d311a9e3e887cd02bd1a8640887e08d3f12a45da849a8d3b236446d814e8d372c04280869997560e82327c95f0c9d1a5e1ed8a2914b62c42163c2c7059a053234acb13158a1222349ccb90d6632da346c7f7091d1a0e0cf81cb042a0d9c11d845f1a5119f6194832b163919de133829d064519ce5868e69065d19b6732832e8cd70994790863f0b5215841fa856b830a157c19b866c8017072c2b586731a4e19c4335800a8ce707fc005467183d6344a21fcef9083e3bea0e5ccdb19ba10fc0e58b04887f05745804265887e2c320cfc671033e1734132467196020994027819e8cdf3b5c76a83e08cdb3e34108466b836203022f6c5ed161d198627184bc83c7117c68a41bd83c606f209cc13909d519760a783690dee0a922f8c5f1160d00f602e803c8c032c040a786d70c0100f601e84948caf2c4c56284788ca72c3c148864f8c3e0e22326cb9d0661192e51f8a2c850b0a1432440f9890a03e428545f3960a1fdc2f94649853e12721f0c3e112e62c3a06ec0410929036606e80d90d0904e609c84ee8c8f2c043a586dd03ba2e5c28046458e96057a321c17b029d190679085a90bf618fe7978f31061e3c5478d463d907e13fa31dcf1b1e5518e669d81f51a7914266a28d47038b117c6948226834b2c142848ba90a1503f60d280fd038918de73286359c76393a317cd3b0ece34f20f5cd3b03d634f2316c5ff0741189e303855d08f1066e588819b16e211d2312cb010dba1d9c24846239e123c6a0e0c1c116051886110824e8c2734ec3af8d3c8c23358c6b5460f947e288a306c2d705a2053205cc0970171182e69d87591a79182602a81d68c0f2b042b28b108c0b37d41488df68bf3) (ReplayFast.packedGroup 6 0x3dc2a8844902b20d8207bcb13160a187c3f5848504a603da1cfc3f11626217c1cf439d8f5e17da1b0c14d08ca0104006425382ba1444224412f8f361be207bc7ff1aa220f44218f051d8610e47238b0d065e38cc5898d610ade323411285310182356c6b785711a621e946ac8d6b086216242c585910a3a3a0c19e85950ea23604582861f0fd63c547b180f707ce21bc65183f104a2023c1de83e107920f4c3c8827b08da249c3098d9706ce36cc29b87d70a7613e410c8e531c7619cc7278e7d1cca3a4473d8ea51d1a3aec750876b1d6e1c2439f8f1f1e1216a431f8f1b0ac2061431083370abe1064795836101fe1eb2047c3f103120e7423282f705de0564185804f0892023c24b852b0a8a19f40b0812f04a6099c086c097021921be30f87eb0ca20a2434784610753209c1f082ee873f2c441d78acf09de05cc1f883b908ca0c8e0ac84968607187c3f58b0d09ce12b425284b1095e257c32d895508c21a1c1fc897f104e0bbc17983a9073e0f241e9830306160234191812f0225049625984af095a12c425286611622269400080a5014e1ddc3498125021212cc25784ad096212943308b11041e2c0c43684b10bc212b425284af041e12cc3308b1309e62c143f5886910d61544555844908de056413e804105de0bcc1ce830b01b921b65838acd0df121ae582861f160603dc4324869840a081c0a688678082032c0064865962614741c485fb07c209dc17b82ef060e013c02083c3077a09f40c48159092e14ac0b980d101b614123e0c50b0a5215443e047cd819e1f32431c04100b521860ae848481ff094c091811081ef2c4437780f7064203fc1da485f840a217623283b890b71fac4af865b05fd03de07b81010641022e226808b011f1124047844c8bc30f542f0408d9626150428d808d08a115ae42185610ad5215651c8a2290a714ec10c485193621a82427cb13152e11c2043c08700ea0542424c2670bb905560aa8496908f134c176484390862c447ba8acf1eed210e7ba85651eed20f6738883d1ce22344739483d961e0d3c739456d9aa2356c2b644319b0e10c219cc339161920ee58989a3091520e651f8a28906f06241f8833e8f6b1ed41238b0685ff1de4230868701aa0bfa41ac48505fe142a0b5c15902d520ce58788470fe51ac65838d791b0a1ac228ecb130a920d2c23743af96260ebc28e403180620542418c3d5101120be18382f6905b011c19686e690571c2478f482587be20920cec28f0339177e0ca85de905314f41ff46e582a2011437248278b9a013c58044d9809e1a1a191c2c30cfa2c7426c8322904b011417c481f851e111a40ec7ff08be2c040fd87370e89206e6c682431b1d20661608808902f091c6b08d8f1ad61c4240ac3f1017e0ef2404c3f1017e0f02403c35907711c8647388df119a1c841e04225844a1ffe63b818918f11fee6b68d810f890c4e09b813d06251fe627c8e528fe72c3c4b6861f076d1fbe4098b1e8547152420582a316ca146a349c87710fa053a1d7cb85075d089611280fd0d26328a275c321177213aa3f2c197033209f23efc195032609f2015c02b00660bca344c3c90d111f760a8828d055d1f6e58487eb08d11f6610c8d971b5918f631e815e8f47056c240844688030564224405186fe01441c342198b4210020e7c5a10ae2361c0e78d9b0b1636c42c88219067a13e42ca8e530ea239a42d18e7d0f46159a1ffc5a107fd1f5e2d082188b1316842c447d58b42073a105c5a104151f4e56284888f9f2c3c54c83888f9b142c242868501a20bfa3e5cf151622092c78f82650b523c242b38f0506fa3cba3d3cb050c3e1e9a02dc0cb00b612522a3c547030d08a6116822903911f2658988df09111f1e4ce87628c23366c218843d0c211d5626a89b7083e1122353c6a71609140e58186ef0eaa140a3b7cd3b0ede34f23e2cd991ac214da2d8cf2b1e5a0df478285b08f873c9c7948a0b0f591f06224815d82ba2c123dfc0ad016217b2382c705161d01c603884508e0b1c1413d4787961e248c3c3423780a608da3dec0970e8506a65868323167606a23ddc7e3100a121a3dccb0d09e2018418c47b78dee124a154cb1109e20aa2350cb1311ce12222d0cdbb0d4236e2060c5a101821ecc69840c1818235223d9cd3b1a7a34a45b18d268f5b3c9c2418f2889e713cc58641778cb205da3d5cb051532187c0ae87eb09091ea658087e906750aa6588855d0551198e0ca803c8cbf197c331814e8c2b2c3403083f1063105e630a8178805f0f34147802e8f4f2c1454c87f70ed91e966a2845f0f411e8e7488f2f1d4a3c7c75d876b0e111e8668a8533160235146a381eb1a4e089a3c8c49b07ad1e3e1f8860d067d18161608604898313042f3478d88723ada3c0cb010b8a1e023a4ca5b0c8a1d2236fcb010e961b7c24846f996221be452d84ee8f1706cc0e44787909617ea3c1c27702be215c48f478181a61a6a344c3d3163918161e683c28b0f203410645718b0e15c46c68d8f1b0a35e45b38d7681c71a2407186868b3f197c33181ac8ac70624266442388462c4221fc43f0ac5098e13185628867098c2cf4401886610020ffc1ff1a9116860608d4a8ac7158c2d0424b8ac63c3a0c0c1811d663b2a120c2410c0a092c72246b98482390227cc2411c7d06060c086b884c33b3c13041ab8b9a)))) (q (q (ReplayFast.packedGroup 6 0xc4658083110c591ab62e286ad0a55150e79885428d8f1144226855110c10ed658284ad094a13cc0ee83b5142e154435d8450876b2c0458281dd0dba285c08083b48a032c043a586dd0a011aee58886ef141613aa345c68b1609103e4c8840e8d172aac37184848cdb19b4584468396021d3c2e283a08cdb00f458087f108d119ae06a868a87d70fac1e483bc81f7187c55580fa8c7f187c55585ad071218de42284e08c63391c5868e33065e18da310c6f30f8d17de4af868682f318c40bc41258cb604922f8c3e112be0ef20b1c61f02c517ae3da81508bc3215c4fc84fa8b9f391c5868e3d1c9e19b20aac16102a90ebe1d785b18f0e1c122d0c8450711164e3ac875f02bd15be6c68d968acf034406d852481170f2404543c3905e0f0a2aac0d10d0903ce58880f3029d023e37b808e807b00f4584454f996e1cdc01581508a8710642b0855f030a094c310454196223c5478d85b08a73157c129451b962615042aa851e89b3154455584488983216437c403d894a12b401e87ab09b2130446686550cb21b1c58884e3161913662a88a950891130658287eb0999125e6a8881c88df210c3e5442b9aa21ffc3a243bb90861c9a0e7c83d1086073a132c84304c90ea6421866a86ef35443ff868286cf210c2b34343907a150a0cfc7ff1aa2067a19ec83d0b250cde41e833c806b1ffc01a41db907a1ffc6a885a103b50c5e3ff8d510a710c563ff8d510855080e41e8d510ffe168410142518ffe094215ac7ff1aa21aea11dc7ff1aa208ea10ac7ff042903f63ff80fc8417210c41e820a856335441b342a39aa21ffc15842899aa215ba005cd51001635746ba418590860612129c843066d070641e8e7a837735446ad41b79aa2356209cc83d1cf900f609c803c82eb05d418a82f682eb25b42e7868682c725b42f54139895a12c425984af09822c3207bc61f0fd601dc06a868680ef1fac23083a90a5500f601e88cb00ee070458640f386d21bdc2774077961a2c4c25784ad007a0d641818b050c3e1fac2a08551054623245de84a509620234242807712da20cc07982ff03120fc440340f387e210ba03bc15d0962129425784e70966187c3f585e104a60e7c1f086890d0e209c38d81bb00ee06da047cb110b8e17040af8369027102360ba87c0807b03dc0798b0d011e03dc58984b109662c143f5808d02c600f413e817b09c213320b1c4a5095a2c1430f87eb12da0d2c2f587c106aa12c4257820f160612cc3308b1106920a242a8877b0892056413e846502c6017424a85cf05710a261a58b050c3e1fac4b680f9090a04ec17f86590caa0da41a1408d811e25b425884ad094a12bc1078b03160a187c2738b1309660a8c2f5808d056a2c143f58b1316ca0814103851b039615442a2853b07e2171c144803d017e04740a68113062e127215ac4af16260a8c582861f0fd612b4258896d08de154429d85c7056a0fc4217865b08d10ad630f87eb12da1a1c15a8189024903ce582861f01e62c320e0cb050c3e03ce5838b050fd612b425284b1096612bc107866116062c444058acd01e617c40e086f9134e13843f043039626146c5b2846e85731a1c1bb84e106d21bd424942898d0e0ad40c483b8825f19441448690824b0fc41dc408f857212c409280f7162612b425284b3095e2c34107866116222c140978857011e0d24581408f90ce09f41028b1309662c34433827d02f613840ac83f1160a187c3f584e706aa12c42f084ad094a12bc24b87c10606023c1de83e108920bfc26c412f81ee2c3415c8125162612cc097820510ce09f2097cb0d160a187c3f584e716260d541a584b10bc212b425284b3095e04bc18183bb160a12c425684a5095e083c1a48b028777023c1f88867077a09f41f0817b02b2138422484610d0e15441dd453b81f209ea26cc55109090c2e1858112892f12c425684a5095e12cc3308b1109e6264424b43bb81aa04ec41a412f896212b425284af0966198458884f3132204ba1cfc3bb169a0f0a18ac3e109b10ae658287eb095e2c3412984cc854304ec17f42538312196c1f88390824b049407b8b0d062a094c5898b050fd612cc433827d02f6138423442539622215c58287eb096212b425782a10572287c582861f0fd612c425684a5095e083c58984b30bc221a4237855104a611bc2a88b050c3e1fac58184f3075e05d424289d110b62192129c7c1090a216c1f8825307710c56586831501ee2c4c259853b09c205ec1cf453b960a1fac234410196221bbc08084ea892f1784589834b0c3e1fac1078b0316222aac1d7886704fa056424b817309d627143278864875f2c4437789fb09d50d0e1f8834b0fd60624270817b0dea09f4249803d00ba1dec24a81130686173c3618684873f219c13e43618d121d82097c5e116260d2c58287eb041e2aac433827d02b2125c0b9812f06410c5607b8125160a1fac25884ad094a12bc1078b03143e2c4c25984f306c221a423483cb0312254c18a839086c32c143f58b11075e2b3c27786f509c211a215cc2b904a70624234412f938a193c435412589c62c3207bcb0d096612bc25684b1094a198458889a5041e2c0c42c886d094a12b458984b3095e12c45868661162204942a78b050c3e1fac4d286d5108220fc42c8e99041e349c58184e7000213cc2f083030f820e7c1ab812f1af2) (q (ReplayFast.packedGroup 6 0xc242f8407789e62c243f582531602134c34b8077146a0e0410d444384fa1d6c29e43819622204c39a838109d5094e580844304a5157e405820c84a72c442af8b1104a62c2458287eb134e269427084688abf2c4c1a18b0482eb05d4179425384a62c32233cd9710a5094e584886f0cb60fc416081891602134c12983d70612119a129cb01161221bc32d82c116222c0c269851d031219441f887fb1a4e34546468225044e328c24b8da30f4206dc21c8b051ac20d0c31f8f631e0a35b429a8b030d2e38cc36280c10ada06ec6b885710faa162c2188db10fae13e4197858f05820fc43fd8e83066e3b0c6518d271e2a2c442798f371c8e394c73481391d22165c3a888711d761dac3848f1f0b52154c0c2822f0422094c2af83f51e5e3c9c79483dd0d76282430983e7062a36646d682190c62070474c883490e33a6475247fb86961ed23e5c7cb0ff521be3ed8b04875f3a6475040d58dfa118406a83ae852f026c14b43af95560eba41fc83f0955067e0cf821890db2c1c37b8514904315a4410486b89e6288426982d905dd21a674c8ea485772c34133815105320aea221c44309a60ae2365cacd073a09dc36544b18b4612c2432c693027a053a42dc96d1476216a430c92709550ac6158853488df3a8475d846e906b3a4c7528ebb0ed63a341318ea1137e3adc782873f1069217e6b082b490b71ff424646058696181237ccb11159a21644d286f890af06c40db48438f4206da41ec487174e133241acf0904960ea2419c651101a135a417c7eb090d20760e38486902f194421647ff883e101407547cb8f4a365a3e0c3d505f11ed61e683c0800b0ac4002881703f5134665c812d196d11462288b5508950f662a885490711061e268854507b209340c3465f8fd6138426645878cbe161a3d6c7eb08a51e9e1b484588f4b10f46bc43dd9e4e3ca41ad84a309420f72339cd8d1b1e17ae12185ea8a7b06340b5446d84ae042a124c3ff08da14f211fc2c1047e092437986728f370104179478d9af2365c3e2878d05f514261ff853d048f36346c782fb048e090c21a437d9e3e0ea42d48f091e0a0df428446f39b1a363c123824304cd11361258f1e83f3018c0fc4447889a2e142234497991a345437982b1000a125a1e5c75b07950c4e7198b0d1c8e0cbc189478d8c260ac2335c66b0d0d120e50584828da734545808b031a5207ac369477f9c9e1baa2e6c7091d1a17341d447618aa20d023afcdb10fad135e3f584d68eb304242fd42b980920ae23a2cd45036d0bb617682ee8e4f28945e28a208e370e8c51446f3991a345458082b10856182c1f3411f864e047a376c4371a791bae73281c085db0bf417646d3844e0ac215ec32705791abe2568f2888df1dac75b846e8d3b0ac46b6468b82522c72339c68905e919b64e589c7071111be39f846e8cbb0ac429b423580da08d222ac45504a518f63578a288c5b39940e08e8c8b9f173c0e045fd8fd611a22f9cb090bcf202c38f45d9800a0f9a288c7091ec614422e6cf090acf3a843a045419b5a086229fc2b11ada360228ec047065a0bca288cf1f0a133cbc1fa856a86c30b041b044c18c62070217ac2f7166e0bd2259c5a30e1212c62fe8366858f104c3ad82c710c512b625084a302a1129637b8762892b1b4c375849282d708140b5448f87fa17621f7c6dd0a5100fe0008700801b00fc00643ed8fd22c121dac6f50efd0eb65548aa3163d0d1632f842c8687268c56086ec862714fc1a1413d90821b5209bc13d026e0c8215cc3d505dd076e42589d281d72c4c54c847081cf1a4c5164007800e138c586403d907e17ea003c4af0cda0fbc5898b090caa1964582861f007a2c041a284ad1622001c1ac88cb04da197436b8b0701d61212003c66d007a2c045828b090caa196400381db160613a4586400787de2c4c0038b07040a039c58640eb8aa20c0a073c03d160219b40c484af09660fbc5898345160a187c00382a5094a12b40468b090caa196458883690962196c27984e9024a119c1f88b030a2209f41de81010892017424a815d0b9a03ac1d6848f0572039c50c88590c790a965828aab07d9001e0038b0309d22c32140cd8d0f6a363a003c66d1612195432c8b1106d22c1401e8b0103b6001c13682038dea0a920edcb1106d22b342604007807a344c36280c10ada06ec6b08d6f0ae22c043368b090ca2328c07e8509036e35ac21885891b4636c43eb8241095e12b425884a507de06242598b13068a196432d8b110be62c1c28d8d790a3a3a0c582861f076a3c1422f865506d23c5421c8e991d863d8c2798b0d1c8e13a42f384e708ce0fc469383bd044e0ac43fd8dad04321ae4729858d0ce60cdc09c85951d221d447528ebb0ed61c2478f85a903b617141d6868302ba136424d868907aa248449280070d0a17fc409856683b7391c5868e831602117c21c861f1a2609dc13d84ab04de1364140815d06260acc17d83e71c6618c419783d50382323474681db04063a843c681810a811306260865c8be72c04582861f0d150026409800888cf0f844b6882f0be10fbe3368189007a2c0425684a5096212bc58287a70c3e1fdc58486b70cb20fbc34e8467024a2c322a1c0db0d0903b658287f70be603b40af4467960a2a643fb847108ce144c2244203840610e412c45419e2a3c2c2a08f1b0a85) (ReplayFast.packedGroup 6 0xb143cd45939ad61c4a2c5cb0716062c242f344a5961a391c197877e85a30b44252421189c21f6a0c2c18504210e6e1cd8b0881f303e458245898c3e1fac046456f8aa22a64181419f90a61e940cf454d9d6e09821e2c0bf0789151e35c8e5281f3187c3f580f8849b09342a3453d88ca0f1226fc61b10c10de665c8379196d135e1ce85288997211436a424f873a1e4a110c221049d12be232886709bd127658487eb0b39125e584880b08a50016002856e88831c4c2a043db92da170437e43bb8c3a18ac26540fb960a1fac07d439b81fa328c0e5c7eb03950d9e07e8226861739a40ff430786960f341cf425f84fa097a15bcec3065e10bc27c8e531cd207fc2cb87510b460d9c7978f1f0e121dac4348eba83730b0430283cd09ad04d6130826282470c1c1854093895e024c58640f19d4e3aea049cb05009e04d40498b09160213cc2788b0308b22dfc2ba885b0bce2c1c13a82b709e22c0c2f38b0707fe0fc430f87eb16e22dfc2ba840505b221dc43c87db0e3e197c0c481c701e20f040dc84850aa2114423e839b072602240918440856f289451884d509e22c0c1ff83f10c3e1fac202871f0fb61b1c0e388051026196c0c4847d07360c7c1dd84d50aba0fc45b884050eaa0adc0ac82070c1a12741e0814d0112017422084bf02520aba1ddc5510a921a7a13ac6b70fb504d60498b09026908fe103823e826b13cc5828a3708b2289409a899d0cbd0966493891c81272c240498b050fd60624266423f960e095c13a40059af22c1c3c680050f89024e7198da31a2a1b14060800b1602013c584853d160a35846b78571045e35e46c2861f0fd62c1c21c8f3701262c3472384f109b60cbc1608399047e2c0c69385910612366c1ff8d310ebe328c27c80fd1ca6089c73481b7027235ac6c08d970a8238ec72786eb0886165c2c38ec30ff606c474184971d1a21c429b8ebb10521dac189843f04b23d8c291850f1532134c23486b70f9e12141ed815d1392112212ccebb0ed63a0c2a68eb70e7e092c1dd82591d32152a2c3c65b0fb515b605780a90e0914f6584804f0bce2c0c2788b0c82f319540bc439985820c1c1cc82f48a071bb469d44eb9a76164c69e44df87e20e4613e839089af0c1c17a44a586aa1922150cb0f0ee60a82184c95f061112564d3849484831624120448d8faa090219ec5890b1508be3ea858a830b06141174221830a088209cc1390679110e09c8e9283ff04e474841bb83fe06ea060c0c1037510be6d987d6836f351c0db40ed827603b217fc77305fd101e2c38b08868b0d145844125831204921ffc81716110fee26b8b0887cb1eb458443818cb620da186c85116250c1605987be8173007c05c42fd85b22212086c7fd02190bb64198b08859b104c29e41878aea061a05ec9970949003605e800c82c7058c587428589d62c420d5c15d0355094e203828483ef018c57e85e2810f018c0fb406580ca021a027c2531612013c32c42bb90be0ffa027c4f31622013c15d8b0904a6195215dc36908b10ad61b4886485331a4c51242538fb62c1202bc11b00ad08e658188050a0508c617e8307085d086602e827c84171a143df83e482d70a6424e404f9612013c5888b05134a269c270816a83fb0264085404f809e03ac5824127859a049a0e9c9710e5907360c7818d029906f615a83fe809f2c040278049161a0f5426982ec83630b041ea883116fe2052027c4f3009e2882093c18f10c5013e0278b04819b2c4456684eb09f61bdc42c84e081170b041f88413082211941dc835704fa063c163404f961a0b04723832f1c66345436280c10ada06ec02781b1036e35c464682250da635b412984df09ee2cf45848f15162210e45808f3706863d8c0458ec3037a062432883f10ff63a0c0e68f0509a614740e98b01161a0b045848253167a022c0de81cd1e0a391c1978e331a2a1b14060856d0376013c0d881b71ae215c464682250da635b421885890b1616440c4865107e21fec74183370612328c7618d2903d610e4279843d024e2c34160818907e21fec1848b11159a19440c4861f1452033408485b309561bc413b86c303a2043a093ccb90546365c6d987d709f2394c73481391d22165c3a88b1116023c1474186511d860d0c7b1861f03d610e468a8f371452033408484ab1246368c09341d3960e35e411f82571b0212fc0e08da31ac2082a0e8c1c70e3d033658084d3019a187c58884e1110a1bdc44384eb061a0fec0a28a4f155207f20e6cb0d058206241f883090ff61fac30f8aab0712211427086db090906f60de8b0883831abc79341bd8fd613320b5c7eb0999049e6518b11159a10f42d986f107ce0a8c6cb8dad043218c40e08e8d1d4e3aec3b5870907523c2439f8eb71d323a82086c97109190356093810c81172c243f589530999013e5868b01009e01241ea84d305d9013e2798a21009e2c3203ccda30a81013e12984f705b207440e98b0916222c0403c804f160901e6269851d01aa062432d865107e212fc087810b013608c40e981cd16020374269807701321d6c0b5814d057606f40ad807901160f02118cb0710160c1206ac7db1609022e1e9808a80ef0d5c221404d8462013411c400995920022027c2d916122c4403b8b09160213cc4a9894501aa1bf41e6804f10d501de03b818907e21fec31f830987ae))) (q (ReplayFast.packedGroup 6 0x2c4423b8b5d08e51a3616a872288a314b44108086872f2c0451f868c851b0a3422841bf9d5e0e5c0df433b96021fdc19d46d796021a3636b868c85a70fc403084be83cf079c169417790fa05da373c4c90dcd1abe3578b088e231c44588448f87e2123a30dc61b14490ce619c872d96be075a395c1890cb60f02391c3d110110c6e58684f100c20c6c3dc41c5838a210a34ccb010fe21a6218cc105063109e614f82788e272c442de8711853a0aa2382cea70b361d442d18553030a14e41fa8f2f1e3e1c243b58703875e3af237bcb090ca21f6a378c92f126e2c7a309c9910c251bb63fb850081032c4404081508d7714f42a046a384ae0bb2122c4c5080108f60288084817302e411e8245163918e64028813063d180e37a860286372dcc18d461b9792288a309ca5b145107162988b031a5234c40e246079ad61ac46c386108ba71d4c0f78b028ad70b6443c833e877306241dc4043829a119402e84be807700ec02183b8838734ec0fd81c3097d14f611285311a621d146b682a30f962c12297c3f50ad504be05685c7025d067e18a819e837b35e40de446d813211b206ac61b01a907ee69d8d3d03f62c0422f8b030c7214f204dc09b0d46042a1fccb1311be0e92169c1f5074109561a586a080ab0e4c2fc805504aa04a408742a585aa0e0214ac95d0e59066600b801b003a0dea096c5df099212f2018c2d50ba62c4c5828031083e233407540318ba62c4c5828031119a04b2018cb050fd200c4266408187260a7423b403196222c143f4803103120664328861f00c20fc414a865107e206242e98b0509d2020214ac0d509861a6c1eb802b00960e4c15286c681ab25b42e58684810301845888b131532233403e8481160e15940b8825702260b9c04080d48333062458280310d7606245888b050fd2174c58984e90dda2c1c0b888cd0902181c29782e701021c0c082829f0332174c5898b05119a167c075419980c2095c13882ed02260d1c1c9861307f2026c04c800305a6066413b8a3f05291aee2618427064e08c458885d3160a1fa41f886bb0d361204138856505cd1bb62e98b13160a2a6435d807c8dc31dbc1ee46db8b960e8235dc5d3119a2c4a312c3e1073d0ad613682b480e301c4224429583ba189414a45d3881613a42bf85d3097a130a34dc061103a043a34bc31d00fe0c622e9c57f0ba50ce60e383388ba71f9409285d28c9309f415b463f866e16520e9ca4903a518ee14e83270649184e0c885e18b7607822c7c62f0ede057a248c7e90dc61242265c99509950db6362874506da34c22c5c1050c29135e14e8150881f1b7426b43db8c3e0a921b6cd2906d908263bb840e825b2c4c54c820881ab035409641fd8fe2162203ec771162500c603e8b13119a00c420f80eb160900c6141828b0fe20f6c03e80310fe206e2018cb13119a0e9458988cd162205c40188a99160900c623c860705ce133412b806109d206241f881fd021e12fc01881e08b131384266453d83de054202cc059063914ae1898e8e891f11941e044818eea2c4a1edcb0500fa1da458343d7903a042a03ec2d5081615fc03e433196223c5c187863a849f12ac3c2833080fb13a45b684bd0fca01f20ccc199049d0ce60b98735039107160e282e38ce21d120cbc803090d036e2e2852b01b61a6a03ec3f109d2185419c807d05c20b8c29e819709790f0e3bb895486431fa426642ff8e221502107c4c9041d07162998745038a06da176c1190f790b9e58881670902066a0fec199032e053423281fc856f0fc442e424f832e0532118c7e90371082623c8bcb08e107e655586db0c3e1fac3c44111823204420dcc4cd174e121a0bac7eb0cb61332049cd97085d022e5828b071602162c04581b903f22c342788b1107322cf4049817509e62c2416c813309a614743f582ed0cbe1c7c26689a7017a071c0c487b7097e057422384ad019907e62c5808b037215fc049817509e621f458684f11622233c3d341b981262334589418b831605420bacb0509e62c242c58b0d09d213c458887230126232c32f40f781fa328c17640f389f62ecc190409381162c1c0498b0481172c0404584d28177123c0fc408f81561b84127408b811608c4324861306b213cc584858b160e2c1407d8aab0fd6187c242850b1192232c2708b0d09e20b04588808f13222b342f0408f85fe0f841cf408b8c26022c4a7813305b208c4324835909e62c242c58b01160a1fac30f8b0d09e2049405d8b0716222b34467813310fa023c34980f3122621b205dc3c302ea0f5c17386fd01ee02ec17e81f30412221a045cb0d0c92184c2c58b011192022c30984f3160e162c58486490d2e08c45868b05119210e458081eb1a2a323411285330e8a35dc36280c11ae23614308800b0ae235846b58713085e09041ac82c1024a0cbc2788f150c7e3d8c7828f370b121ec40478e3303720f0c27c8e831c8e0f5c2c780f7066e1cac15b408f8f621ebc5888acd119e25b41ed86fd011e09b2096c12d02a11abe32883e48c0b089430242318c92184c1ac8b01161a232411846138b16184c2788b0c8b13162458246978b1613a45864649960e1da4582463f95022882318cbbd0fe518ae73481388c3b20a421e8b048c27001c027409381261da2302c5330e8908c6160804904621f022f1c3d5073d170627083e4858b) (q (ReplayFast.packedGroup 6 0x35c46d1848d0ebe3584303471781fa08c465146d3873634a40dd8857106e368c246875f10be1b4c42d46cd91ca1c5a1cdc8531c662c246d188430fd20e6c29880c1107235843664839859e202c427848d0ebe217c383873d04ea20e2366c843073614c4060800b1b46214c7198d6f0ae212343af860716120e6c29887070fd2172c24e822b0d6a1b343988d790cb219546c281ad1b36363c431857f06321dec51f872890c71f5c58648439b46345436280c1001635846b78571091a1d7c303839b10851bc62b886f090c31d7c24646f18de21232308c6110ebd217e6b886b090bb03f4298485b9ae235b421848539b4608bc4278b09018206ec36285311a52345407e8ca3102219443f8821a8fa32c1c6bb843d0fa11ef614080170ede1ef2428c28b084d213e00585711ac235ba41bc00b1ae215c2180c3010d2918466b88d850c211abe584880d0d5d20d66bb8b070016160c2b8843d1ac635ba18acb11080611ca014c02902a1054e0b68152837b0c540de48338fd21332418c2d5102920961f88444903b20745864821960e21b43bd87b68aab033c2aa481f961a207632d83f103122c141a18b0f0e011e2e0d984f31606075c5af878a86732c0c0e3817306711cb6405871e8e470b34306470185821fea30ec26705ca01c227bc66709ed172602e811289ef1c043bb86d487ef09741fb84f6837b18740de444580c211b221ac2d90e462c32191ca33088908d639b84d1086a0f9a032c5df0645006e00d815b088e019411a41f5960607d42e44609960613c40b886c904ae018439645c99606095c30442ad960219143f4864702be172415683a102ba135422440e38b96038a014c0290066044a40bc8e716250f161ea83c489db0fdc0dac4ed03691b26581806109e21b22400cb0907021fac26642a996220a7c15447399612196c39c46fd8cb61bf23fec1cb16091fce14784c3080601c4157826710491a9e05986a6847b134c587828f08020f342e1826b0479120658988cd0901069e5808a39034d072639681c88fdf2c243f58b048c2b391c5868591065d0e56583855d072901fe30a807f06391f5e1ea82c1102919fe58683f10cfd1c1e5818d2708be1d2a378c6070ebd17de32d85f683230644383447f8de23ab2239cb11053a11fc239458d8b1a391c729422382f20ad210ec21d0446042a113c225044d1f563ea84aa8cef05c433b408f8fd6187c555808e8fab0a4426c4391824e0e42310c80b0c42170237fc06107e21bfa1fdc65b07f51e0e32d87da81d30d2c07446c9960605c43644005800a15022c9c7db160901e603c85d10b251d2e698874489fb1ddc1b487ba84e715942ae8b110f061d2c13944f5962213d45e484fc8fa336146cd46db947e1b6a3e7c95f0d23187c34847cb947228a2376c2d905861c9a340c6ed162519fe586829f0f7119de33b8b028413296c104438d8d0219fc1c647c5960605b433bc4f10391097e12f8b1280b32c3413384f100b219da3e0c693144513de27b81b48f7f1b8c394419f9ac2067a3bac77516251e2e279878a8de31bc475747bd903610d417d4479951e2ad423c47bb94b628823d6c7370f4b18bc2ec81fa8d5713542618a288a3f1594355851e8bd326c40d683010bd116e62a88549063112f61ef80490b710a4e26184e9097909fe14986ec800f130c00384bc82d709fc0b54203934e080a3b6c76d1609108e583817108451e8620a8660886f34f469d8d8d1b1e0a043e8843686e70dcc584479b9ac22c146c085351af21b4e07b86d280070a04001478996121fac2664003887a0bec5838003103605421ddc39d04ee0eec0af4037806e2c3209ec9a502790fb65868b0304ba1e6a119c4c314b61e22029cb0907da06e2025c04b00a608ca3cdcb0309ee01841fb831d04ce01cc03681d68f1b268c52d8a2881e703cc5884593960a35842c9478989aa289a3bac9990ee90dc61b88003037d16262c48b088eff059c0a8466189920b0c3304775952e0c622ebc5510a9201f22dac5650bad0b2e165812c881b196432a85b486470534206832289171544287848a8ee72c442ae840502d119de33b815083d32c0c52d81e8841f00c41078b008ddb2b04244428d880a05441c9828c898b06b430741e184ae01840f042dd898a0b72215cb1306020e921bbc37708562c022b2c565159e2c4211cc1e904721fba301c79105220bba0ddc1bb1a7603043628d151a262d8469e41f3904e07ca150c77b0541067e0cf8b048a7b025430140db81b62c0211dc23b0a791aee11d86ba825f02ac09741fd83fa2c222e0c5c11611023e059808e8423084458443e38dda2c02118c231161105d60ba8b088397072c584420f8586083a126c3e30499137e26f8b0e84eb09d4584400994c200222afc55f1611179e2f38b088adb02c42b6413d919604f21a1c8cd0685198e2798a6486332c4c2458bc308e10afe16c831884f30afc13c409b838e026a02fc2d700bd074e40081d2837306e458442db85b6198a168c41b05a105e64678178837f06fc75645c3879a170a1b5c57f05960c1a00ec0a1014e2c4c560836a802f007400b81fa8ee3008c00f81fa8eab2c243f581b88707154454c8383161e2e0c40f44778f762c22023c04708ed1d4e4cc884e8e6b098475b8eb908723a142a5432186422c2223bc32d0bb9010e1f8804288e7) (ReplayFast.packedGroup 6 0x38cc227833d052610e40078f371d32071c3f58063035e2c4478a83431ec62c34723832f0b2205d40698372835f2c1c26981df080a15740b881af042616ec02584cd00a6062404b834687d720345668179101e187c3f580630786210c2328b0d07d60fc43eb83590be2026c0ec875d03ee216414d8569123204fc4c385ae878723241e18b0c85272c0411482928977073c210c69d0f5a14ca114c3ed06b22c341978e470872003c79b8e331d321cec694800b10ae2174698837d0dba15c4031842106863d8c1e183f108d63c5425d880d07e205e43ce8acd0eae1fac26681c503fa06241b4885907ae13bc279822889771f4419e859101a60dca210cb0d101a071c5888421077e059c16083f1002a0d5c25d446b961a1084235831a87871d5c40681790c3e071c3f580630cb6257c41a877707861a441f8810f0c3625e404d812114661c6431088390f2512ee021805887db2c343f5817507d70b041f883b885272c040ba873b1a52002c42b885d1a620df436e85711c66113c19e8b070872003c79b8e99038e018c5868e47065e19dc2c88b111e2a0d0c7b180d306e504362ff810c81a72c34160832f1c8e3b0c7828e33038e0624328838105a6368c74183eb07e21d7c19b810f077a1fe42ca83d306161d447528ebb0ed61c242588f271e520f1c0e083ed093e1a2a007c57f001d033e06980cf0741003e14984bb001e1f940928b0c85270a4c586479b8d3a1e6a42dc3db161d0e1e6d181ce81a303441c348578d4a328a427c81d099901561c9812b00a91ca60b884f103910ee61dc84cc83b72aac4c886e314721e4c3d881da817702d405d419f909e067a02bc72900ad21466b085f510a1214e6b0865c90a30fa4427c7bd0fb1176607e869d0a661dc42ec854e8dfb1d74588412192be196c3f581210df91a4606880cf0d211a3e02488270bed02ee06780ba8827104c2004387819e1a3a0f9cb0f051e15241c340bb817607ca1bfcb0f051e15241bf446388c611ac0e4484d9ec620747b0484385822c3241cc80f10060eb241bc4d1048d20d60c484cc8bab17544e9483391960e220ecc0950142076222acd27160618c412884548fe7233454641359d3210e47508ebb1d6e04d23e7cb05032a2c0458487e91612196c234446f961e3a0c21c8e8d08dd00a625f802886670ccc584412182421f3a3d9c30b065d1e6e6c083e885f30a3c17c46659622138c18a442d9612199421647439b462c0c58081eb10ae1a743cd83e88e2f38ec38b46918fd61a42149c40b052508de0e3880b046e1d0a30cc6bd0c321a12323cb010fd2191a3d7c3e1079a0e2220bce3d082d18ee29b865d0e6e140a011c4f100c20fc431d40218042008c58682c107e201623c6c32f16191c1e0a8826700891c160db87071a2901161ea804483ff38cc71d8ec3161a391c26083f11c9e110c74687011ec207fa318cd270c6107fe78b870480af07fc7238e4e805b0fc402b4027805a009c0eb478b89861b5a381c32710a11b5e193828b05e519fe0af86450b8a0364361849888ab1a740f18532833b057437185490339029605180a503f9005658680150026183433f422585160bd20dbc2250e8a06dc3d982268393072458143e99ac22c143ec8541087a35e432e418396220c3c0dd8f1701fa0d9c3038d6b0ebe13e43fc83370616165c3a885a31d4a3aec3b587091e3e3cbc1fa8183044211541f483311e121cfc75b8ea11d1a1bac7278e3b1b021f642a087bd0cb910ae2b2855d09f50cce40e846883b7057c2ea81da808b01142ee42ab85560ccc21581c7160a192e5868b0909722dec11887e90ac60fc436b442b96120b3c3f48b0486670aac2bf864b10fa10ac1998b048daf2c3458182d3006d0dc6752859b0ea21c0c75087050ed63c9c794824b14161cfc1b88eb686fb1d1433880fc8497092c1be42ab960a28fc4d1836f0f1a2c0c5148b0d09d228fc4d1871f03fa0aac36b81b306711de60f781d68c53195434344e989e613a451442598c5209621b6c0fd06da328a378cb0f155612a21cac2050729076627087f103b112462488b00889f1b2c358444b889e2db422542af838216942a981850a720fd47978f1f1e2a101415740fd81fa1d140db87b306cd18c642e8d31036e1c1c68a836682c7058c58746059602344c22f860482c72134555863102c50a2614486f08ea714d436585710d622182211c423162100d642e803483ff39ac0ff44439cd6110a09cce6b02711ae673484428b1b1ae42c647298d72395227cc4f90b191c5e27c8e54885f366421745419b3215020ddc1bb1add1b760dd8d70801706ec00540c1818235ba365c0c11ae114d6060800a86ef0ddc29a453786ee14da299c3771ad9089611285328a63089429840fd81fa14ca11cc23916051236057848c84770b0c3f9419f8476067a310c7af0d950a863bc82a08c3b0b8430e427f84fe2c4a29ec62116110a4e1618292814f029c29e41c5838a2c221edc3db16091b4e52d878a886b21e421a419183222c0a1e2c2c107890fee1fd8b088b0f161c58446a78ea62c4a0a9c18d02a518464198b08827b21dc09e44cb9196132a1cdc0ab0d4d0dd61cd8b1306ea196c0d88b0c891b191436e872886eb1fac23441c58cb20dd207bcda31a5206ec5838d77106a03dc24681c50c210e6e369839b1a5206ec38b81c5106e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a45bf82c1079a034c1bf81f301262c0426981210b860bd429085170eb6099c01c801a831f2c0430f87eb0d1e0ecc1d382ee81770f34049cb7f06e60fc439540698e76071c031806902ea07641328069031e076458781db06863d8c0478aab0c3e10f40ba800f1e6e1fac586809307e22b344c88aab0c3e203c40187eb00c628e437188550646074c0d784e90f260afc18f88d10f2e2462049c80d161a1f5c64682c1024e3b0c42b873b1a52345405d822906ae0d5413e8093039a0efa049ce99161e10e47418e47161a0cbc005885d1a620df436e85711c6607ac1b3869d08620cf42c883370b2a234413e878707ce0a8c04987f906163a9475d876b04c611bc16684c11aee084a132cb1104ca0b1e3f5885b1601099658684f10582005409381c902da192211ec5e3058d08a609282c684270c5c23341db811e187c3f58b010f02076a0ecc175060e0b04586418f9d32391c39d8d290016215c42e8d3106fa1b742b88e33089e0cf4586832f0b22063c7418337161e10e42ca8b0702ea3b0c034800f1e6e071c03181d903d61ca458883431ec6040c68a83670d3a073c3fc830b1d4a3aec3b5826308de1d0c26041d980d2063c58787eb07b62c020e7cd791b02214c21741af85821fac09284cc8207071c3948b1113222c3c555861f0fd628e437181d310aa1f2c19184e90f26052419c8103099a1f1c18f84e101c21d620c7cb0d02ea0b04183418396222b3419a885909f6050e27a81730da504ee0a1866281a70a3c2a4805080d301a458780d3060e0b045864121858208f2069c7eb0cb61332068c09b0bdd02d62a387b280ef1f643de83e880d3003c39d807701a220340348179161a06340c78175058209f432483470002005405a86fd017501a658080d300d2104420283eb1621034e0688b0d065e391c21c861f1e0a003c79b8e331d321cec694800b10ae2174698837d0dba15c43f580631602344c1b38183068604847b18ec30fae0b0464683071d06368c1178591066e16543a8842108621d7c3fc830b1d4a3aec3b5870904ca3c2439f8eb71d423a34260844101a62c341f8831b08b604ea069cf1501a613320c1c73b1a52215c68983671602034421e8b0d065e391c21c8f05001e3cdc7198e9910ba34c41be86dd00162c4478b830f03061ce476187d7069632347418da301da3d8c25d4183961a2c44278830f1e2e1cec69488571a260d9c58080d102f210f41978e470872187c782800f1e6e38cc74c885d1a620df436e800b00c60d1c05a86fb1ec61ce476187d705820fc46468307073e0c746d18e8305ca0b840e7843b0bb104ee3cc850b0a5215440ae844a81a32c341978e4700ee10e4782800f1e6e38cc74c873b1a52002c42b885d1a620df436e8571038e018c5838d79089e0cf42c880d1031a063c3948da302ea2c443af8ec306861fe4160827d1ec618ac2ca875104260c0c208864881a3391c586832f0e7634a4005885710ba34c41be86dd0ae238cc227833d0b2235e421c8f05001e3cdc74c8b011a260d9c068840516223c541a18f63027608a4761834b1d060cdc6d185950ebe1d443fc81af06163604752869d1d76005c3b7876b07ba12ca09dc0d1082201dc0348b0d02761fac32d84cc82770b0415b40d18e7634a442b8d1306ce2c047238b0d065e002c42e8d3106fa1b742b88e33089e0cf42c884391e0a003c79b8e9902760d0c7b180d104523b0c1a58e83066e368c2ca875f0ea21fe41858ea51d761dac38482651e121cfc75b8ea11d1a0a4c26040d1960e2c3430f87eb0ade0c0c2a481d90582034209dc73b1a52215c6898b011c8e2c34197800b10ba34c41be86dd0ae238cc227833d1af22c1c21c8f05001e3cdc74c87eb078604ec761834b1d06368c6b081828787187c3f5856f07861fac32d84cc87870b040684387802e1b82149cd7910a22c1a114c7eb0cb613320ecc61f0fd6196c464895f0d2214ea09dc65b0999034618380d081db05e40e286fa81bb1a743d2853281a31db42f1839f07c2076413680ed02761f3202bce3b00ad01de1f68b0d065e391c06e843d0526134c0f584390c3e3c140078f371c663a6439d8d290016215c42e8d3106fa1b742b887eb00c60f0c1a18f6302423b0c3eb812707e20d2c03b827d08d63a0c3e881591e2a0cf42c880d301a208a468a85b706ce0f7434e838687872c3439d81c700c62c443e28175002a12ba090c80d0c3e1cec0e387eb00c60f0c1f880bb024217dc05f810e868f187c3f582c1078a04942fb82c78c4a1a1a109c5491ac217d40d7cf151d063c1474c87f906163a9475d846f0ed61bac3848e4f096238ec7938f290fb21284504800281bb1cec694800b10ae2174698837d0dba15c4719844f067a35e4583829309a607ac30f800f1e6e071c3f58063035e34541b3869d1b02084c1a18b0d1c8e0cbc33b859101ba3b0c1638b07024e01da163c2c71ec610e47828e331d3215bc18185491ac21214741865d02ba0cdc21785b70b2a1d441a340dd86862c1c30f87eb00c6196c464895f0d220b0406e84ef058f104416686a5058e119441240dd80ee0ec406e44ef8ade0c0c2a4853a868f3a0c78a8f051d321fe41858ea51d7611bc3b586eb0e12393c2588e3b03820a0423342138e76071c0318b07162219dc58641af8e7634a4005885710ba34c41be86dd0ae2) (ReplayFast.packedGroup 6 0x1fac0dc802f0fd6158c5838003161a1cec0e3806300a2209416983f10e522c444d1884f074a007447284cd0b1219640bd860d00521e9c25c803680a31fac58083970b9628fc06783a1020e11440a484cd0caa1adc073402989e61b4c34b831d02ca00a2017c02f160e2034562880f161a000c39d806300a2062432c86550d6e07dc37d83f10b562c3c04d8a6f0ad60a9422c8a230282198c40f830110420c62028c7eb099900be3f581b900c6071c39d802f161a1ca45888343161e268c3f5805100c6071c39d802f161a1ca458887eb103a1332028c3f9003a0fc4266818909c211140bd878e805f2c340018b01072e00bc51f87eb099a1624076836f054a2c3a017c7eb00062c042e58a3f07422c3439d81c700c62c1c0288b1109e205c40eb81e703de01a45838b1102e213c4202855d0102014c2668189005d01a611887eb1602172c51f83a1020e033c1cb8b0d08a2051c2408b0f099a1624152836e80a31fac58083971346014440e837280a300742c4401b869e0d3413585d708121002001c0030fd6006c3b48b0f00a2000c589801b158a1fac3e489b1135e1622028c3cd161a0fc41608b13158a158c39083c109120c344d7858880372c340018b130e76071c3f58063160e0b0400d84d30e522c441d28ac10686239c41d8b0f0aa20f34147882d00a2047c40081510ac6059439083990391006e0018b13160201a439d8d2910ae344c1b38b01161a000c58382c11c8e0cbc005885d1a620df436e85711c66113c19e85911af22c4c3ba8f05038e1fac00d830f0126192c2b18f371b4605d41b982310ebe1adc16987f9063200840cc83f10c562a640fd86730e423a1434e83a505fe07fa049cb0d05822002034cb0f15320c6435b837280730b9c040401b96262c3416087eb16220e942b183f10e41003e1f887008007000c406873b038e018c58682c107e2006c588801509e200e40078b0d058201a458080bb058d006e0018b0d001e02f41f882c10fd6031c30f8aab0126196c00d40938ac6197c3fd8092818f01a458687eb07e20b045bf8b0f079a1cac266409386122114419401b8fd61332007cb0d000620341f882c10e76071c031801b001e2c4400a84f1007307240b6816708ca0b4c02c400f80062b3400d8f051c8e2c341978e330e7634a4005885710ba34c41be86dd0ae201a46d1822f0b2220341f882c116fe003c79b8e99038e1fac031856302ea13341eb82d301363b0c1e087fb0cb2195442683e1161e3a0c0fb83690c3e10e419b83fd0b2a22243a880391e0a2c341978e471c6605cc11687d10a2a1d7c3d887f90f860c2c7528ebb0ed61c242d2852f1e5e3c7c78a816700b100e636981c91452288427882fd0212033409987af09560514490883880373c147238b0d065e38cc39d8d290016215c42e8d3106fa1b742b880691b4608bc2c88003101a0fc4160880f001e3cdc74c81c70fd6018c5808d1306e60714049873906ce158c32a81f7079a0f5476182d3013615a45878e83191a261c21c80ed066e03747b1859508621d443af87f906163a9475d876b0e120ea4784873f1d6e3a8474684c108821e7c00d87570eba09b442c829b123204fc2d740039c8e1cec694800b10ae2174698837d0dba15c4719844f067a2c34197859100062c1c034800f1e6e3a640e38063003600e45808d1503d6134c39483671e2a1a740e787f90c561d0c71d84c11c9e110c752859b0206391c719873b00d234a442b8063038e2c1c00d80391a2a0d9c6bc8b0103d62174698837d0d3a1d0c71d8e4f089e073c3fc84c108862c34197800b0dba15c419e85910c563a64752859b1b460b045bf87291e2a134c0078f370fd60a3c1e6882d097a0bd408f8c8d02ea3b0c06381650392158c1cc8700818f06fc133854f1d76034c15d876b06860c4c1318f631d1e031a081cb0f1d0610e455583431d1a3aec7b181351d423adc130824b0e7e3b0c0c788c90522193a063c567049500e60018991161a2c1c034800f0e761fac0318a390f9621540a482d9018e20f404981f7079a16ac08188230922041c2964003960e071c001801a805f2c1c04b804b0229006e58884050fd62c343b987110ac606e4169837a80073c1439d8d290016215c42e8d3106fa1b742b88e33089e0cf46bc8b0700d2003c79b8e99038e018c5868e47065e164400d8b0f1d0610e41a183371ec6165401781eb0e523c5400187eb0cb61332001cec305821d446d1875f0ff20c2c7528ebb0ed61c241258f1f0e7e16a475b852f1d423cbc7468f271e5213045058a090942000c1f387d91b021a741b382511a2a32341ea8092805f3a6400d8b0f0872391c39d8d290016215c42e8d3106fa1b742b88e33089e0cf4586832f0b223a0c19b859506863d8c7828d79160e01a40078f37038e1fac5808d1306ce158c0178ec3058220f43a88da301260b4c3af83d50ff2323418580dd1d4a360475d80770ed613042e6402f8fd6196c266401b9c8e1cec694800b10ae2174698837d0dba15c4719844f067a2c3419785911e0a35e45838069001e3cdc74c81c700c60a3c2a4801b08720d0c7b1802f00d20b0405d402f960234540f5872909a60d9c34e8f15039e1fe43158595031e3b0c160802f05721d446d18743191a130435c8ea51d761dac38482af003e1cdc1b882bb0a55006e2a4828f161a)) (q (ReplayFast.packedGroup 6 0x35635e80d4837b13440de429b991a197430585370c7602c41f342998cba078c29b429587ce14da149c30f0e8d0a36298870484e72c4c46f87d284cb1b7435842619626237c4d1868084bb3a34375878c8317062c0c2424d924217fa125c8450ba908de78284390b2e03c411b4213842606da11fcf3707e908ee694825083fb20ac3a081fc83e73c5c5888e99006203143b582631d1a3a843a0844d061e168c0f942378ea21dac0fbcf0516223c5c18781f6845b071c243402d817e00b200cc0190fd61672114c41f080a1a5210bc4c30849076674c81d8842719c43a541ff81fa19c401a41fd9e5e3c240a48331044210640a2411f8b2a03143a8811e83e7060c79781f3044107de0f6851083e70fd40a241ef8b4e07b41878f1483cf3c240f341d983b63a843a881d90b461dac0cb882b030a3cbc1fa818a83033adc0c041ed8e1216920f3c7091e41077e7538ebc83b73a942cc41d99d4a3af20eac5350b0506e629a8570832f3d842a9418b9ec214e20c1cf630aa505267b18560828b3d8c29c41419336060a099c2731605046e4088236816702cc24640e983722c2206fc0e91625033607e842081870a4c58240238582008a05aca970705029e05180a6812715cc049409d828a2c12048c395160d01fe3968b0880bf006c1bb4031816a2c3200dc1b70a6500663aa8197162600641a18ac113462c3c35083d1161a202416040198032095c05f8b1102e2006c586802d104a1a8c27886ff00be0e4c204847508e6085c0c5401b80322c440b880bf16021fa400d83f308061394586802d0d460fc4018831505aa00e40a8869b161e0cfc2ab8577097204740f681e080fb1b6c580401b817e00640cb8b130036065c5898b010fd20b3c3088019162205c412b80bf07a22c3435184f107e2018434d807d160228fc1b7839709c101f616080230e0e19ec06f838507421cc43bc401b961e2334586802d0d462c4424087ff0aca00e200cc197160e1da400c8b13158a18cc40685070292006c5868b0f07a2206200dc769161e2c4c562834f04aa01f42cf877d0bd100660cb8b070ed22c3c5898ac5017e00644d186a1161a0fc40bb4019817e065c5838769161e0f445898ac503b22c4400d8b0d07e201840bb82c1008a041c3eb8721069a095458085d7083e1fa409983d705a6027411d86d90072006426780910281006e586807f03b2065c5838769161e02fc58883f100be0a3c269801b02ed01fe586806107e22c4427881d9017e065c5838769161e0f445898b010fd21ad4099869b05a6046c03f80c308061a3441884b9094e0d3c0ea80cc81872c1c061407f83b20e4c03083f109e22c1c3b48b0f16262b1416c843500fe0d3c12a81510bae107c0b381d700de112a01ccb1109e200e205bcb07159a02da0cbcb0d0361030e30780c3032d07660ba877503622c3201ac0350e89074e52d8a2883731fa40dc402984ae0fc40308028839f0cdc2cb41c59622106c15441bf89a60be20d7c55904ba13b2076c061160e095c58880ed035b2c1c0b8823e81db1c4c5838b11035a05c42ae84f1031a081407641ad962216f4154814c833b19a438684f6832f1adc36681ac82ef0b043da40c38fd605dc00180c283230b84192418f8af6156c1fb40cd96221f742da80808017002c2b88d610375024e263824c807714c469880cd04a2024c01d416d8fb209442688147048d052604a80a1080d051e65c86c3196d05163f480ab0166103a0a0c5850b0104fe0bb84c4822f1acc08b413b8fc6065a09acd8f07363632099c1c7059d033617181b6816f033404d80b68243197439b8250823f1dac7b184b2822b1fb451a8294820f01241ef828f097a2dcc423410381263602061c0c30fc103b602685e081cb210427040dd85820e02069c2b107d100be58683f104ae00ba067c097022d00be0178028819b2c1c5668518818f049c04340bb9af21e6a049c5330ce21a72022c2c1065a0112043c2cd08da053202dc0030e3d014634e81ce8077360403b403788ca20940a64033895617ec4b383ac805f2094391401d88c61ee2001c003003a2c4c586873b0fd6018c01b84cd0afe20f432c865503ee16ac537802f0582071c3f5883d00d22c341f8810f05a600cc3f58069161a0fc4266865b16fe0f042bf86550cb20da422c84f3063a0ba2019cb1109e20b2403f81c900661dfa017cb01072e172c51f8693005e0e8201bc7eb037200dc586800307e20074589873b038e1fac031808703120b4c1eb810f0582195432c865b03122c341f882df024a0e041de880700760d5407281cd00a2016a043c7eb099901a60c484cc80b72c4427881df00fe16ea028cb0f0c3e1fac15a817b092a09f4105882700b500de5868003003a2c4c39d87eb16020acc2e58a3f019e0e8404385ab14de00dc1cb8b0110ee07f201bc02f00622c3c0ce402f8c3628940a4813a803b2c340018037101a0fc4562880f005e1cec0e387eb00c6158c1eb82d3021e026c0288069158a2c343f589a3109e007441d8589104208b40c886d308b101a658884f10e52072419c851502ce133432c86550d6e1bec0fb848b161e16ac5378069162215fc22c866314620dbc511865f05b21f1c1648033051901a618083190ef6124a028c7eb16020e5c2e58a3f0556192c06783a106de021c27085ab0d9a29bc09d8298806f) (q (ReplayFast.packedGroup 6 0x2c555861f0582233424e85fd03120ef43d781f90c6d002e2c38c8d051a349c132800b1c660cf43af84f9066e3a642ca8ec31c8e35846b580dd098207ca059c7eb0582000c58887a10fbe049423440218006008409380ec80432c1c58886091a4e000c6d18021054a328c05a8b051ac232341468d6b01ba1fac3b984050afe14c43a982650ebe3cdc2ba83f105822dfc2bd8d791d062c3c72381990c2a0cdc01880e90cb61cac76183c9046e3a3426085cf002e117c05980cf046a11cc128829909b60922074cb050fd611a2044cb11080a15740e8808881bb35e46c08121160d03467418c8d051a349c132875f0a621d4c30a83371c8e2c146bc8b07161e00c411b8e8d0982173c2f28016816b2c145838b110c12008405a8d151622066458380030afe28e40978247161e10e47418c8d051a14c46d187531a4e09943af81631c6613e419b832f1c8e1fe418585970b0e3b0c79b8d791e2e35846b58d810fb2130474680f10ed6098c1498e991d4102d658784391d06323414685310006368c3a98d2704ca1d7c58281631c6613e419b832f1c8e1fe41858597160e2c4430485871d8600841528ca30afe3cdc6bc8f17044e0bd46c0800509823a34078876b04c60a4c74c8ea0810b20143f3821a8043000c587850f119a148c0108003161e2a54466852705820fc4582861f0fb61cac3d781f9108a197a010cb050f56134c3f58a99089201a432982c107e20c22001cb0500062c4c58788cd04ea03aa001cb0d162609d45898b090fd6000c2b182c106920fc439081b3191a14c406e86050d9606e4010844f1602117c68980851e6e0f343ba828f16220c3c6518f051e2e0c6424480eb1526034455f8e851c660cf46d1849d0e3e11dc3af8ec309f20cdc05a8b1316120c645498b110eea0c3c001834919463c1478b8c8d0d56391c52a873d03b20de410540b58ece02d417783110356052c39883791a4e1aec0de40dd961a2c4c13a8b1116121dd412982c109a60f341478b130fd6000c2b18349063216e405a87a302b2127438f82b901d2071c1a681a10086099c0df4085879a2c243ba828f01ba2c4c3f580030ac60d240108b07162212e425b84b5094e15f42bb849d04ea0c642dc821708f611f404285b9051e09140748b0c810b02945868361010a0fc407f40e990ce0fc40bb402180fe000e0b68b0116262c24010800305822c32010cb0f119a03ac35b837280072c24589816d1602000c35b837280072c4c584831902da0a3c58883cd00062c4c58487eb0ac62b1413986a105722c32001cb0703962c0c64685311a52084c2278b0716262c2406e831915321fac0b68b01045a158c689822716221dd41878f051e2e129c79b8b0d1c8e0084364806107e2368c07481750006070c3a9875f01763b0c71986150ff20a6c0ec41cb816a057415982ef161a1fac2b186c907e2019c0128175059d05b6588816d160e1824586416d96122c4c3f5816d0d6e13320b6cb1116061dd43b48b0f051e134c584812702da1fac139856305722c3206ecb1303962c243ed80dd1619072e58788cd04ea03aa0d9c479162504be3fb812e83372c3c30f81dd0d0609ea0b6cb1311ce0d3413586570812154420041438c0612a2090c0fd08be05b2067cd79160e19cc0a881211051012e58087f70ec900e6588817100c200e402580ce827f07fc146412f8e9e17143df40b38b9628fc059405f8ee2017a094ce8d1d4203142a681fc80bf08d402f410b8ee218bc11a40cd844e033200bcca303c6349c68a8b01191a005c0a3812e81132c441f88205040e1744021805d021e042c044821f033617e409483928263072c1f88207040a18343f5880b092e19bc0928219043903ce36081b280d7079458884f1197232dc39b81310b760a7403540179a2a328c6468d2703c6005c28440e79622050c07940d188b2297c52a87eb16020aa415982e30b9619343c2862880071fac5808397147e0dbc03484e10006176c47280d080072c041cb85db0d26000c09f40a596021fac13a871f072e28fc03e80a50e5e039a07ecd79191a34540db8d6b1b022c1c58087d9000a03f410a80ad106d097e5898a97063210343ed41bd9c8e076200bcca3002e06f212ec77b10d905b6646816d01a5006e00d8d8083b33a1471d80571c9e09740ec420b9a4e1aea0d9cb0f063e0bda097c829086e0aea07cc3970569037e2ae840501be09bc3f5896d0c3e0a1c1c488410a1603e4242853b0542171c097818909c2082c0bd83f10b92097a017c0e50f4e2c0c0d9802e85ef0eb424d42f5991a0a3422a869d197232dc39b86bd0a050b9e584880b07f50b8e5808397147e1f02108c7eb0fb6121c1088655133a1d8c399871a85271d0422685a7030606140a283f505263cba0efc3af03bd0b7e32887f10d590b3e1e6826b078105de1358176852b059c14a42c7961a018418d84bf09ad0afe16081270c910a8e3f884cc82573c9c79483c70382127c094812a852b174c0eb41358ff20a8a07ec0fd1ad632346c087d90a8204d414a42b987e205da158c0c103710abe26182c305160c9c17b40f580c603d2072c36908b9038e3f88b0f09be039407142ab815e0f9a154c7f50e9a01f2095c12b1639078e6938b03191a2c0468a822703c50a6e315832e83c719740f1829a854b194440887ef04350a8e315830b023d) (ReplayFast.packedGroup 6 0x1bcc11286728143079c0f78055044201be0a2805900de0c3c78a8622813f1014137409d924a2484387863c812b04fc081408f86120222035cf2b00d5014674c805080fb18d40c2862d028a03c4385805880f7088441580590289004e00d819e8023004400983ca80e714c4109828c80df3cc411f406b9e62106202fcf2f02910166797823e80ab3cdc0c140539e6e065a028c13903b5005e00b8b02809715fc12f40438d3e050a01ac7250339008615786e4802b04ec584400b8bbe1e82001cb0516122c3400580030fd60d2c1e683f105821cac266400b960a002c587805916120054580800b160a32342988d13036e1b2c0dc843d00de2c3c21c8e991c8e3a0c78b8b111b461abc0ba8ca31d8600c4782830f0042002c5828015160205d45878179161a0b041f887f70c3e01bc0018b1106b2232c403812504f208f423285bf0c8500860108b1100162c1400a8031061e3c1458081751d86368c64685311a2606dc365806f161e10e474c8b0d065e391c74180031e2e01ac79b8d61013a181c144804b0ebe164402140219a4e089c02f84310ebe090430a83370b2a1d442d18d61013a012c02884c1004100c65808b0f011e0cec03e85c51196015200acb0f00162c1402c8b0900062c3403d83f1058201bc0058b05002a2c0c40587eb0cde201c58785f1191a14c414686cb162201cc79b8ec308723a641978e471d063c5c6d180351e0a0c3c6b08d6b0c0e0a243af8591066e047c18580310ff21104719813101bd00d6587861f011214f200acc8d0a622c44001806f00f62c3400a82bf1ac20ac4005818d077e10740bd82c107e2018416481af00e63cdc7618b050fd62c3c30f84391d320cbc7238e831e2e368c35784530b82328c0c488cb0be20ef41e982e9006a38cc3af833d0ff21854315830b00a602265878aab0b4101ee582817480e72c34160841509c619840ca87df03260e7c324829f05a20b840d4406b882a083a01ac531018207ac58884f10c0e1f4401a855d02e20784268806a80df000c586800b16222c2458285e70d5e1fac58184f100c206641f882c116fe0b240378003161e002c582857f1e6e2c442f38b03191a14c469482130d9601646d184391d322c341978e471d0618243e880f70ebe164419b859502ea3b0c0398b1100162c3458285e7161e2c0c21c8e991d06391c197860901ee164419b85951b4632342988d2904261b2c3e8875f00b22c240b18e330ff20c2c062807b088235846b5407b8fd62c3c30f800308723a0c78b8aab011e058c2608e8d1d42153413180891d8615fc79b829280e73c143a881f71ac21dac6b5807b018901be58082a3045a01a439582c705c20b940b3829503ae01cc037844714721242044cb0f12be232432d866b0b6101f6587861f0fe22aac3718793011e28e40bc87a90eca18041d1814f073a09dc1ae884b076e1e5433c83e480f71104018405f991a033202ccb0902f21fac37d80950142162202acb0f04ee2aac3c3838d0775014e782830f023d014664687d900be034a026c7710469012e3fb8b0f0c3e25b41cb807d060a038c01c815e808738cc09a403981ae150a005c00b1611009e35f84988017002c5864021806204a2005c00b16021fc40018b11160e157416083f1004213c40b88257038a01840c7804b160a009c582804b00422c1c58884f100c2000c0c781c504ae06b41f882c1080a10a401c82050ffa05d4021846502260ef41e9805480732c4400182c107e22c1c01081710aba1dcc12b804d00b1009e0eb840509ba009c214820508fa05d423283bd007207c4344404b80162c040108b07162213c4001818f038a095c0d683f10fe215d402880030aea2c0458381c5162213c43f8809f00a6148410285630852010c025405380062c44583817105821574026877300b101462028429004e081402985630086012a013cb11000613c45838405085211f40b8855d09ba1dcc12b806103ae063c16086d1009a108c03d8267004e07d4344807d0bb9012e02a869a80432c1c0108b0500162c0458183f10fe2012c3fe81750582000c588855d0e3e01a41dc81c7077a0d540da83d30111012e0108b11160e2c3c0018405050e1574582826f00162c0458183f105821fc402585f1031211a2025cb0f0c3e2c043f8819b093628f451986390455008664685310016344c0db86cb0d6206e45808b0308be349c1138051048235e434e8d8107e20b040018b11160e15747418b0f0af615fc5bf85751b46027c1f4858d066e008476180b5000615fc581800b16021fc45878a390dbe1a6413b8b050c3e012c10888cb016502d6582840504f202d4067865903121cac18480d101121d82068cb0f160a187c58087f10eda09b45878b051e6e2c043f88e83033628fc71980571c7608dc2528e8c819f358479b8da301a22c0a05acb0f0c3e2c043f888cd0bfa09d454c87f303121cac23b8abf156a0c243c8824d033502ce42286f08043196c2c9400b8006002c09380ec8017000c588800b080a0c3c0108b051e0a0fc4646828d1a4e09945838609161e10e47418f170a62368c1ff80b30ea61d7c6518f3702ea3b0c74c80b509a60b0458788cd0bfa1eac0c481250612144c3208448816b35846b580dd0b1a0cdc08f8e470061002e5878b0502c60fc45838b110c12008421c8e831b460ffc65180b31e6e)))) (q (q (ReplayFast.packedGroup 6 0x224782803704ae01840878e99018e2c04689803d161e187c0908003134a2c243f587bb02121ebc25584df15520c8c055863902be1bbc02d8748807b06dc6948e47089e089c2c8875f007618fc02b8635016900de587826d0c3e2c2458680130cbe0fc4160803303120c240448f0502422dfc3958003027a26946d18ec31606296c3dd81090f5e12ac26f8aa31552248401b8b0300062c240e98a5b0ca2328c587861f007a345438a832301b208e40af403d9d062c3c21c832f191a14c40818e33045e391c2c8828d089e1d7c3fc830b039e1d440018343000a18d431680f10ed601bc3a08e991d4100de58083230c8a08e406c82768067323429881031b462c3c0018b09160e2c34009865f027a38cc117800116fe09b41f8832f068610e47418ec3007a018401b8003134a000458487eb0f760ffc042821b021200cc580812700d2021a01bcd2900e6113c3af84f9006e00041608b0f0c3e1fac555884501661ebc493848f059a010201bcf05006e2c0468982271c8e1fe418581cf0ea23a64062876b00de1d04750862d018618d201ecc8d0a62040c6d18b0f00062c24586865f027a38cc11789a504da0fc4160832f068610e47418ec30fd62c0c14680dd0f760ffc042844f04363c140848ca31c8e1d7c2c887f90616073c3a880331602345400286350c5a03c43b5806f0e823a64750403780c2095c1f882c1059a049c232814d006e0c2404c811708c100ce58488130006074c587861f064628f431c803280272c3c1368b0d07e20b041978b071612000c30f8da30216000409e8e331d32004c5818d2904ae047c5808d13007a19440c48ca306120b4c044812100460aac047403d960e2c34085800100262c0c08f8d13160234a45848003161e3a6409e8e3310b209b430f8da30fd600f4057817d0162249c1f380b30046328c12c86a908a500f65848003161e0d0c5838b0d0582042c0008e9908723a0c64685310206368c09e8e33045e004c6948073089e1d7c27c863f1606047c5808d1304da0fc4197861f1d861fac0208f05011e1d44056803d02420d6c72383090ff20324065830b0eb61744062826f0ed601ea011cb0f08723a0c6468531020608bc039844f0ebe13e431f8ec31e0a1d44113832f1af22c1c00183430076033402b81fb018a008c3b58f1500b102ce0598b0e811f2c3c21c8e83191a14c4081822f00e6113c3af84f90c7e089c6bc800306863b0c2c780bb00ae03143b5843f014203b43a082fb1d4218b420b88291ac21972020cb010006269455580db14721b8c12540139612000c5878343160e2c34160810b000204f413683f1065e10e430f8e831b463b0c646808f0fb619440c483090242004c08f8b011a26181422f80411602117c64686051a262c243288b0f000604f4197834308723a0c3f585010cea32e4068404187ce0342009cb0f0c3e2c341f882c11612062418481210ca2328c0928f050006296c64685310206368c09e8e33045e0d0c58380011d3226941978d7908723a0c7618d27051a113c3af84f90c7e1d44094855101d202bc26f83e7052204245138233002605f458683f1161e0b041848ca31c660cbc5838da316121fac209827d00ba010408986d70c3207ec38e8d1501f903a67828ec31612000c5878343160e2c3474c84391d06323429881031b4608bc146844f0ebe13e431f87511a4e1944651832f1af213ac07484eb161e2a8c58683f105822c240c483bd061219446518e99065e368c08084d30aa2000c5878b07161a0b0474c83f1065e368c2ae8405013e35842e880f700ba219c0d1844b0892116c22b8190820313ac58486511946000c52d8b0f0c3e1fac6b080f70c8a03640af810107dd03a668980e88253000c52d89a5161e187c1c48109144102ae05585550cfd04865878923107d03a611380e881fb3c147618b0f08723a0c6468531020608bc146844f0ebe13e431f87511a4e35e45838003068603f206ccb090006296c3f580df0aaa036401385c5102612640e986c10bfd047e16682be82172c2427087da8207358415840fd800a033201ecb0f124600f207bcf051d863234298828d0ea6113c3af84f9161e10e4741863f0ea2349c6bc8b0700060d0c68a80fd0199004e5808d1308be004c066408f961e09b458683f10582187c584808f0fb50376584800313222c3c3dd87db03120c2406e408f8312023c27040ed991a089c2988073089e1d7c6bc8b071612000c587834308723a0c3c682df0ede328c074c0bb0199038e05e8089029d038605e84cb029d01ee0f6855d00aa3c5403d40df8072155429240dd961e187c00185ad09c20384044401b8ea21dac02940059a4e3234113828d160602ec3058d27191a089c1468b031af2001405d804d003500ee6bc8b07191a01cc05d810b0075034e44f82c480b3000c6468f05014220ac3a081ef1d4201543168221082e051415d838700b1014e41581ed00a5033e0678b0e81a33c1472385310ea61644719844f0ebe1fe418581cf0ea2328c10a80bb0c6a18b4078876b01421d0474c8ea0819f09ec13b87d4819b32341138ec300ae03143b580a10e823a843168417057613440a382471052358432e40278b8a155406c802681831b8c0d340b5818a1d443168ea10ed61d04037c1e703de0154037818481433c14050405380a601640c54047808e) (q (ReplayFast.packedGroup 6 0x1c1c14582bd002a0d8c7414013961200646d1804116262c041188ca316061ad40088e331a4e344c22f836d04ca1d7c38b837509f2007c24e8ec3162200e447386a7061e3c1478b8b0d065e3a140098e470c69007e5868b09008200e458988e7008a2c4400c8b030806013400f80331602041c58780eb054e26bc1a28028809b2c4427180170726085c313403396122c343f480690065011e16d82c306a60d44049812d0ba215e401f40439c8e18d2020cb0900722dfc58687d70cb6164a019c22b046200ca01fc2db09920124161835307be0d4436782690dce177c1b2835f06520cac05c8155071500f605680a902320bb408981c701e900ee2a68e991d4100e6586817507aa0b0440440099612006458183430076157c10681c7100a00f402480091e0a00e458487e9099900e668a8b090032349c581842d19460d9c74c8439065e3a0c7238e331b4618c4132875f0ff20c2c06283750b2218fc21984d3009235e41ea82c1017e011c04182ed03f602ec31a862d1d4200e4189801b105100f65848b010fd2133200dcd610cb9002600488c914b6184c55585ad1322045439386ed09aa027400d877680772c2400c8b030e4a254c3dd40399d3210e439a854b030201ba01bc7e9040600da006c7cf001900de234803f0ba100ce0e382ec80532c241f880bf005220bc0e3811080630f5405f812305e100be58485ad0412199c19040238c7e0c2c011402987aa0124160884880471d44062876b16223c5c187805280270c2c009401d90360a043748672800b19a43338725000900466bc8b071a4e2c04689801106ce01da00dc6170085004e028862d0025005e0b48080802b2c441878f1700ae073c3a880530ed63a64062401383be006a008c6311a4e2c0c5808d1308be0d9c29f400f961e187c0c484e10be20222000c001160900264be8008800300040ba4005876a13f2000cb090fd6000c0008b130686268c5608b0f04aa01a415c8b0c80030004586800f0312164a000cb090fd6000432c84cc80032c240028011161e05e40018369004606240008b010eae1d741368859161a0fc40308b0900062b343f58015090e0c8c407809b12322494490810d063d0006584802303122c3c58682c1000a1abc1f8830900220184093801309a605e40018369159a187c3f5800102f61d5c3db827d02ba121c2f3822d013612fc00e8029177a005c43687b10ef60edc14884470116120c2c580e68053000c030801d097e0574587830900520a0c329808704b900a62698447009e0c740e4806d04cd0006584802303122c3c58682c1000a1abc1f883090022018419781eb024e004c7828ca302f210f400183430872187c7418da31d861fac6468531044609b40a78e33000204840438d77016e07541f3822f027e1b2c3e8875f09f2391c3fc830b039e1d44014857b0aea179c116869b1a52007425f812b04a23c542d1853f00aa1f6403e40299612001400880131e0a3b0c7418b0f0872368c6468531087a008c0c486af161a0fc403081270002021c6bb81d5045e328c09f86cb0fa21d7c27c832f0ff20c2c0e7875100060d0c15f8e99018a1dac05087411d4218b431a80790fb2054c04a86f90475008e58487eb0999004e58781790c3e000c05e80e1006209b40a782d901c60004586896712e20fc403083090312032423283e5039a071c4058803101e1f140a04011960617ca002cb09000a19643f584cc800b2c341978b071612000c587834308723a0c6d18ec30fd6323429880130146269c3c486510312328c0118b7f090e071c00282d31d3200445de80171602344c07c83b5036e38cc694844f0ea6089c3af803b09f2015c31f80c50ed610fc01480fb161d00a6782806f0e823a843168e470c6900460118b090f12062458687eb0ca2004c1f88ec31b460b0424381c7000a0b4c74c8b0f0612328c0018495134e028c197834308723a0c646853100662c1c412806116fe2c241f88b0f05820c2430f87eb0006134c0938029018e00bc3ad8a2902d60044141866d020a147436384ad02a202342158165048601c428686d080672c0468980f9006e0ed40db8e331e0a34a42278753044e1d7c01d84f900ae18fc06287510ed601bc3a08ea10c5a391c31a4017904a01841f88b0f05820c245848003134e028c30f87eb09a6049c01480c7005e1d6c514827902d60a0c28e815102b613641db89cb0d8e121425680ef050900165878ca30006269c051832f1af22c1c1a184391d0632342988b03051a16b41da80e5089e1d4c7828b011a2a38cc3af800509f2015c0e787511ac2005c20b862d01e21dac03787411d323a82011cb0d07e22c3c1608b090f12062418486511946004c0018495134e05ec051832f1af22c1c1a184391d06368c7618c8d0a620494403827d1d320174089803304ae0e441698b011a2603e41da81b71c6634a42278753044e1d7c01d84f900ae18fc062876b087e00dc011804d019900ce0018495134e2c3c30f87eb1606296c2d686f5014e0ed40ae8b0109a600cc13b80cf049e10141488137050a111c0af84a302fa186413380d2806f2c04587861f155603043d480d704f500ce2aa80390a09004e58683f1191a14c408182c1065e2c1c5848003161e0d0c21c861f1d06368c761826d00262dfc32f8001027a38cc11780330ca206243958ca30612) (ReplayFast.packedGroup 5 0x44c06a82f2803b003c004800d002600042058015161e15fc1078b0107e20b0c00d8189077a201c18480030fd6187c00e8a5b040613840908645003e000c00d8b01002600340048015161e00042bf840b041e1fac1ff83f10586062435a8b070406138442c86550cb20da452d8807098605fc1f181e903ba0f3c41381c71432018c3c584ff097e044c0a882910055007e0af8683004e171406f8a33147a1a1440980f2803b00042058b0f0c3e1fac32382eb060a17b41568683113a0f6200dc7eb08d1003e0098001058600342bf8015000616b400787eb08d1003e092835907e2003a00ac001001a00241b54013800200342bf8b0300260024000836b0019004e587840b041d004600082c3056e19243ef8866801b2c240068b130fd6000c56089a304c21a8403482b8801b2c4c0018343161d00263c18b08800b00e40098009161a06c458480191606001458382e680132c4c47383a4800b2c340d8800500262c340048b0900322c0c2168039000a004c5868011161e0d0c00640098012041c586400980122c3a006c2db06aa1744006401185b60d4c1a88093071e174401f84e7008d003620582c309a601245bf835706aa061c3ef82cb0a360804273811d0061001658681b116022c2400c8b03002600343f4800508d1003658681b1002a10e47198b0906ea368c00c8d271a261b145818b0108be1d2c35a82650ebe13e401c8e9906963a0c31f84c3161a0b0c38183d5003a01146bc87e900260ccc197842d005e328c78283670022010c02b862d018a00ec7508433003e3c5441585a7001a006c5848019160610b401c83b107560d640098a5b161a05f401e811905da044c0e38063041a252c099401b8382017c0c2814500d6188c0c0854b0626006c414400d802a2c2400c8b0316021ad401c834b002600bc586840b0fd20ccc5bf800d006e146c13e83b10756130c16183d506b2080c1a0826f0a8a00845848019160610b40098b0d012e0bb407f811b04b619f41068029084d0086010815702c21b4403a84470522193a014c2910069007e00a8b0900322c0c58086b50072004c5868b7f001a00dc13e84c305861c0c02283590aba05bc04f86d10bd61ad458482030fd208ac26681a5038e00d44a5809111ea0a5a00ac03906962c3a009cb0900322c0c0098b0700fd004e5868b09008200e458988e7162200645818013020e2c3c0758481054e1ffc4d78565068a05a40144013803e2c34584804100722c4c47386a7093a01141608ec31e0a2c441ba8e330032349c5818da31602344c22f82310d6a00cc1b68ca300220e4c132875f09f2004c24087ff0872159400b816916e2))) (q (ReplayFast.packedGroup 4 0x3aa003c817000b00345868007036100060078b05161e0014000849d161a0ae2000c0bf0001001600288170d4e2c12002cb0f0002368c7828021102e0014742834d1d320e945888b051ac200640048b0308ee009437b8ca3002e18c420f84090452181c23886a108b235e43af8013002213cc52a8b0d1c8e006c2fa847f065e0fc402e82d70016206c3ec854700463b0c24e4017902e2c140128001074a0084002871f038e00743508459161a1594279802d05da005a012c00916062c1c03f4021817e0002002c0051609007e0028b13014a2c2200ec2751625006e14486148033358458280091a4e06ea002c005000500564668b1280272a4c5894011957e2c4a007c00f002200040d88b0c80231274582400f801e1274582400b8016044a007c007161a15fc3eb400d893a2c12005c69704e1002600180191611001e5828003961a2c2400680010586000c004857f00260054587861f08160fc400d8189024a195432c8309100e0d541ab800f14b61f7c008800b0bce0da4003886702f6056458382910ba2019427083d90daa05cc28f85b2801f003400480010afe0b0c00d812506aa003c2058013002a2c3c1ff83f10312201c18483bd0986187c3f58b010d6a2c1c00e80af015205f42b684df019e1544148861d000e019c324805d004a) (q (ReplayFast.packedGroup 2 0x40e3871e8003000c00a8b05017e0bb40008011000900060068003002a002458187eb005a2c3c00083d10d1a0b5440a8469000e012c32a8659001e2c44332840302a20b7400940058016001400e4015802a2c0c0048b04802b01fc583400380062c12009c005003d00460028014801f001413f400b800a) (ReplayFast.packedGroup 0 0xb0d1612000458286f68003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000804000000404002000000000000020084020000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000804000000404002000000000000020084020000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000804000000404002000000000000020084020000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 77, 86, 91, 101, 157, 170, 178, 206, 215, 235, 250] 0x400080000804000000404002000000000000020084020000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
