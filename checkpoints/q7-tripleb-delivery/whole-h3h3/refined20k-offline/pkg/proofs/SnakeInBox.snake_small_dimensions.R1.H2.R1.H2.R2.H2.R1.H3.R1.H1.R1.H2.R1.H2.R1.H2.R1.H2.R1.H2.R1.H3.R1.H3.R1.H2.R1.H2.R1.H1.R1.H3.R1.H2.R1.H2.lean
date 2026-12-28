import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1656c3298)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xe615c29813) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x63e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x102145) (leaf 0x1161f7)) (.fork (leaf 0x1822844e891) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1528f4)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1642b847) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434865) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3a473867)) (.fork (leaf 0x11018f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10114b) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(finish h)⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f8ee)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xba15422815) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x106a0b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0xf21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722844c889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c43786d) (leaf 0x129822))) (.fork (.fork (leaf 0x105147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x15687c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043e861) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61ac3182b) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x118a2f)) (.fork (leaf 0xda19422825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45582b) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1696cb29a)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1742c855) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc33837) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x110197) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842f85d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39471865)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61b43584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432845) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x173ee02a0)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b853) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433829) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18ff1862e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xf21642a849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14d8ea)) (leaf 0x1622bc558a7)) (.fork (leaf 0xea15429815) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc33857) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844e821) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1538f6)) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43685d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2844f897) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2b44e83d)) (.fork (leaf 0xea19431825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ce38c63867)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x6d05a)) (.fork (leaf 0x1d22a453889) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 52 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x150870)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a839) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xe21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434851) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15787e)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xf21642b819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023045e8b1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc32835) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac4582b) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16bed029c)) (leaf 0x1622bc4782f)) (.fork (leaf 0xb215422815) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2344580d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1558fa)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b855) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219422825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12e25449883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x176ee65ca)) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe1642b847) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61ac33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2b9)) (leaf 0x1722d44a835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023846f8a1)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f821) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x165ec4298)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1742a853) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ce39471863)) (.fork (leaf 0x11e23445883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17aeee2a4)) (leaf 0x1822c457831)) (.fork (leaf 0x1ae17c2b853) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x103163) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c63867)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10614b) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16fed829e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a869) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219c32829) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744680d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c436851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1887092ac)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0xf21642b849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4e891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235469895)) (.fork (leaf 0xfa1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 61 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14e86c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1742c855) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021842f821) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629c51883) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x181efc2a8)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b855) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da374668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1b434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a228448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c29817) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744681d) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b5)) (leaf 0x1722d452895)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023846f8dd)) (.fork (leaf 0x18624c41803) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x168eca29a)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1aa15429815) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3946686d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1101a1) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x172ede2a0)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434867) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18bf102ae)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b21642b819) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x202304588a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x19222424809)) (.fork (leaf 0x17a2b45582d) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 55 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16ced229c)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722644a889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc778bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1857032aa)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043f879) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a23346288d)) (.fork (leaf 0xf61bc3582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xea1b432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1622bc56891)) (.fork (leaf 0xbe1642b817) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2bd)) (leaf 0x16a2944a835)) (.fork (leaf 0x10815d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a472869)) (.fork (leaf 0x10f195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1942a835) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1656c3584)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1a61cc2b853) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x103145) (leaf 0x1181f7)) (.fork (leaf 0x1c22844e891) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17a6ed2a4)) (leaf 0x1622bc54831)) (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10a17b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432849) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c638a7)) (.fork (leaf 0x11518f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xf61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10314b) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16f6d729e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1aa1742a845) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43b839) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394628a5)) (.fork (leaf 0x15a2744680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c436869) (leaf 0x1298a2))) (.fork (.fork (leaf 0x107147) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1568fc)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043e841) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3446688d)) (.fork (leaf 0xf61ac2582b) (leaf 0x12689c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1b432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1696cb594)) (leaf 0x1622bc5382f)) (.fork (leaf 0xba1642a815) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3345686d)) (.fork (leaf 0x117197) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16629451883) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1816fb2a8)) (leaf 0x1e22c456831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a32c6288d)) (.fork (leaf 0xf61b43582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1a432825) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x151872)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d232463889)) (.fork (leaf 0x1d21e434867) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17a2744a81d) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0xf61d439853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b3)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x116a2b)) (.fork (leaf 0x14624c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2c45682d) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1686c929a)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa1d42a853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc2b837) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x19623c45883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3382f) (leaf 0x128820))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17def42a6)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f42e83d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b63346588b)) (.fork (leaf 0xde1b43582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1d432863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469853)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1508f0)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434839) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1151c7)) (.fork (leaf 0xe21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744681d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c434831) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1578fe)) (leaf 0x17a2d459835)) (.fork (leaf 0x1b21e42c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x20220430841) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023045e8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5282d) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16c6d129c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa1642a845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc778df)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x184f022aa)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a819) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043f87d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da344668c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b45582b) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1776e72a2)) (leaf 0x1822c4578ad)) (.fork (leaf 0xee17c2c857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619c31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3a473867)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc39863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2bb)) (leaf 0x17a2d452835)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023846e8a1)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233c6388f)) (.fork (leaf 0x1da1b435865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10e195) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 56 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(start h 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x165ec4586)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xaa14c22815) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0x15623445883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844e821) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x153876)) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b435863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2844f897) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219431825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x14224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1706d929e)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a859) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a433865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436831) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x188f0a2ac)) (leaf 0x10f1b3)) (.fork (leaf 0x1b21642b849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c841) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5582b) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 61 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14e8ec)) (leaf 0x17e2c45782f)) (.fork (leaf 0xea1642a845) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e324638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644b889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842e859) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16629c51883) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15587a)) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a849) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3184b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee62a2)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b853) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466851)) (.fork (leaf 0x1e61d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x85)) (.fork (leaf 0x10f1a5) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023846f8d9)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c48821) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c31847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d432855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b44682d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x168eca592)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xba1642a845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce19c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5983b)) (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c51863)) (.fork (leaf 0x15a2444688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10ea1b)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x1822c456831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1b434865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7506a)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1736df2a0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2844e81d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc3a873) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18c7112ae)) (leaf 0x16a2cc52835)) (.fork (leaf 0xc21642a849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45582d) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f86e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xea1742a845) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22644a889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x104147) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x185703604)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da374688cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1161bf)) (.fork (leaf 0x1ca1d436865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11620c05803)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x152874)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23746d89d)) (.fork (leaf 0x102a03) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d236464889)) (.fork (leaf 0xf21a432829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x12b826))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2bf)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x10c15d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239464869)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(start h 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4e5de88b306250c864868b6115550bf617e8bc485f30be45e2431d8a2e310c28c431b91a2227218cc9dd032505f60be87b317950c0e1818bc4862f17445e84313977a291c39d430f8b1616344154307833e21743d2879c85d32f4442e82e796ce2d2a172c7bf10550b7e122830285b7116c22b819685b31f5415342d596be2c445ca42d397a22d645ba82cc859f266c648899e859b2d3c5e842cb977a0264186810685932a2c5468192858f26ac4d28198858b1cfc5de42b994b2298c5ee42a98e862ef2153c7bf151a1e72152c83518fa20ba099c133026a065a151cc3b11010a8630985cc853f2ba4556429d8b9a0a6620083ff02fd0a2615b8c1f05650a1e1fe83fb02fd0a16838908084030804762428384023b0a140c2011d8109fe1008ebe8397072c6ec427d8396375a13cc1cb1ba909de0e58dd284eb072c6e841e183c2372a139c1e11b9109c60f08dc684df07846e2426b83c2370a0f1c1e31b5909960f18daa84b3078c6d4424383c6369a119c1e31b4908c60058d9c83fb07f46a5422d83fa3522115c1fd1a8d08a60fe8d4483bf077c69541f583ea346a113c1f51a3107de0fb8d0c83af07dc68541cd99fa07340eb8cee844b07346754217976e1ed210acbbb0e15084e5e48a2f193228ca108cbcd16fa249456b420f9792274c5308a2c841b20d4638883284171ef441942098ee61dd45ee4207979624245748aae840b067437589c90dc1080e76c89271db5080675c80011d7507fe0ce89c713c22f1c047808683f3348c692809f8dea027c5e341e39b42067c6d141e19b7e37040cac7c1032a2f320eccdaf182e36c20e7cddb1bba06f60de8bc10fb5072e6e681a31b9d06ce6c68d8b1ac2303c6b1400b9a9e002c0fd81fd1b0e06cc69d8d4b1ab6002c0fe81df1b0e06cc6c48d6f1ae235846b18d571a9207fc69c41b39aee34c46028d328017080410181fd1a9a07ec69f81f91a5e07d469081e30396073c0ec81e10366002c83f907d1961002e0058cbe836706cc66641e183c2335a0ecc1d919c9073e0e78cf48397072c68241e383c6344a101cd4f1abd08060fe81fb03be35cc6ba8d611ac6353c6ad8d4b1a7a07fe6958d2317fa34920e6c1cd19b2066c66d41cd839a33720fecd410342350a0fdc1df03f234b20efc1fb03fa077c0eb81cd19fe340467c8ced19de33a466e80f119b507f60fb8d0e83f707d468e41f983f207dc0f18d1083f307d468f41f79a0e000c68441f59a2a067468b41e38396077c68141cb839e072c67941cf83b2073c67141d983c2076466a41e183c2078c83e907b195d078e0058cbc83c306cc66541df8396075c67841cb839e072c67041cf83b2073c66941d983b2077c83d90791959077e0058cba83b306cc66441d78396073466f41cb839e072c66841cf839e075c83c90771955075e0058cb8839f06cc66341cd8396333c0e681cf20ea41cc65341cf801632d20e6c1b31985072e0e581cd20ee41d465441cd801632da0e5ccc503672ee4660400b976a32ca004c00918ca002a0d7c00918c6002a0d4c00918c2002a0d3c00918be002a0d2c00918a2002a003c009187a002a002c00517da001a0d1c00517d6001a0d0c00517d2001a001c00517ce001a000c00117ca000a0cfc00117c6000a0cec00117c2000a0cdc00117be000a0cccbbb176e2f620cbcbb9176a2f5a0c9cbb717762f520bfcbb517722f4a0b4c00b175600220b1c00b175200220b0c00b174e00220afc00b174a00220aec00b174600220adcb930015056653d800a82af24fc0034149927a001a0a3c939000d05164998006828724bc0034141925a001a09fc8f7000504f64798002826323c4001412f91da002a096c8eb001504ae474800a82531f3400341278f96001a092c7c5000d048e3e18006823f1e5c001411d8e46001a08bc71f000d045638b800682231b7c001410f8dba000a086c6d7000d042636a800681ff1b4c00340fd8d9a001a07dc6cb000d03e6363800681ef1b1400340f58d12000a079c687000503c6342800281df001c341800481d7001c340800481d3001c33f800481cf001c33e800481bb001c33d800481b7001c33c800481b3000c33b8000818f000c33a8000818b000c33980008187000c33880008183000c3378000817f000c3368000817b0024335800a81770024334800a81730024333800a816f0024331800a816b195400440a78c9e0022052c649001102863168008813b188c004408b8b460022042c49b0011020e249800881030ed4002407f8762001203ec3af000901ee1d6800480f30eac00240778752001203ac3a5000901ce1b8800080e30dbc000406f86d20002036c365000101ae1af800880d30d54004406783520012032c1a70009018e0d2800480c3068c002405f8342001202ec19f0009016e0ce800480ab066c002405183320012027c1970009012e0ae8000809305640004047818e0012022c0c50009010e0618004807703040024035817a0012019c0bb000900c605c8004805f02d4002402d81060002015c07f000100a60388004804f01b4002402580d60012011c035000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x2e522cfcb4f17a116565a48bd08b1f2aa45e5458d96a22f422c2cb4d17a1160e5a58bd08aff173c5e842ff85fe2f12180c301178915ee0ce86e08acb22745e2456391322f1212cc0090cb108ae5e58b0b08fe10ea020c0410d4e2f020fbc259045636546cb8d8d1b1606cc0fb822b1b2a362c6c6876a83ef2ef409d8d771afa359c6a781f6845708ac2b185650456353c0fb8d691aa208a427581cf044e075c27c822519ce2fc467445658456358c6b38d4f03ed158e6b08d671a9e07da2b0c24506760c122afcbc51136320c44f41eb83d62f022aec3b9077605fa2adcbcd0c362f340c881e08ab32f245168c970871155e70888411c250c861908bca8aab29a44a2899e8aa712ac0bf4551801218e432c454f8336251c35b868c841720e4105454b854a049441e819889f313e467d422d845a41122a4c22d208508ae1158d82839f073c69344eb89d634d22a0c0b1068e0ab229fc29118320a5229ecbcf0af2145424f856c8a773df450b8f7e8a7325445174531909208fc0cc8005032d14be74f833f1d3914b67368e4b1ca514ae79589ad1e5914a65de810318120402293c8d111311456590858d1799143e30d80a90559142e23c8bc90632084a284cb5f16b22f72283c61b055914065e281bb06160c0219fc8d9067e2f1227ecbc506220bea27dcbc10aea09040f6448b83760bea118cbc102f60c7c0f541f981fa04244b441e38a2a2f320f0c599091505f60cd868c82f705ec0be8bc083bf27244e2819283b3116422a8bda83972f245188c9b1459002e0ec84fb039607840fa8dbd03c6002c6a781df1aae08c40d98d6a801708c40d981f91ade36140058d9e89f707046f341d99bf637e427d8de903b237aa27dc1f51b7209cc13e8265838237920fac26509f608ac6c281f503f235c227dcd9b045636046bb8d991b1a30446c5422b83ea35b46a781f7839a354a0fac1cd03be35620e6c22b09f613f40fa81f709f2073227ec1cf1a5113ee2758d3689f333dc35d8cf889ef3aac0038eac89e73b9c0028ee889e32f2477a89511ded124e7d88a711f650d7e1af8bcb202e2c3480a435fa02a103c80b422d845a410423f903e845b2f2c1169041092640fa116c35f17a107f683081af20c507ee834800920d507e60ef8d5d03fa13ac0fd8d3a83bf08b40fc81cf03bd07e62758d38839f348c0fc8bbd013634920e0cddb0382376c0e78bc50fc237720e0cbc11bba07045e742039db6080c5e683991db113be04b8093178e290c5de44ed97920c640c9894d145913ae69880b31a6513a67928f391e763cac7968f1f188e3c5a271c6930e75137e4a58a470d2a25aa26ec6a1148e0d5a269c1a1032d132e1c883b906e913163de88308987065405982ac89373fe42968ffa821b20bc092810d033112661208bda824b20ac092882e8843108424bc0a9032d12560c48422892717ac248c47f1795123e2e98bd0891b23443ac448b872e14420dec1bd0fc22f12244c9cb1791048e0918127105911fe5b285ef17a111f63ad84450eca066223dc741177911ce5ff829288e30af40b9829488df17d4160829088d7063c15644698492021a0adcbcb0af212a427541598a4614940cb412d82b204b40ad8bdc88cb0344069817e88c7130425f817e88c315d42be8bda88a72f1c4868a41138e2d8422044458eb604543ac4443979a01540338516888327d45e3443d8bce129c2ec443b95562f2a21cca331791108e15e82b488430ab41598055083b0afc0cb441b8132040a20ccff915da3fea20aca21144e0662209ca3717910a3e1478bf90525103e2bd8bce865f05d4197440d979e15b4622856688172f341c785230813146c60e851486d70fd41b5440794b6299c5ee4405871e119c22443598c260d621fdcbc913be28b21f8c051032d0c664ef831887d725240c943e3979227741f143e5a08e187c82443e3929228ba1eecbc511660f7201cc03906a22ef21efcbc913be28ba1afd03f20820d7c5b48bc687bb2f143eb88d111390f6e70b8e2c8587397c1618e6087af1f5417243d5979e12cc1e9c589077d0f464fe8bc6879f2c8c1e043cd924a2c7c19543c7979e12cc2c583be873b2f24523839c85f70bec5e243c595b6324456f43c38fba1e9c3ce43c1979e159462a856886e72f3c2c48372877f15945e743bda052069c81543b58f7a06621d0cbc9148e0e821d9cc3705f50ec67be845d1efd0ebe7fc8ffb15e62bd40cc43ad8faa20021d5cf4f1ec90ea67de81a51f7d0e6e825839a874f24345e543a5989617521d1c4a70b9d0e865e4894506890e7e5e4839d928a28c20d4c1a920a90e6e0d4905286cb0d945e3438395ce2b945ee43078faa1efc183438196f62dd45ee437f95ba2f321bec75d18da1d7a1b7c37d06dd0dce24f856486e32dec46b8ba086df24445e5436d979a2b646528adc86d7179c2e843698bda092c2e9436790aa1e721b2c42b187e10b21b1cff90a4e3fea1afd03f0bfe41021aecb270ac90d6e4d08c71133d0d6612585d886af25ac64a89688353413c0d4905086ab25244ee88fb11f10d4e5e48a4706890d465e48a47128a0d121a5c6b906950d3e4aa895f13350d36431886103250d2e4688758868b2f241a0ca6914610cde4158c7f10590cd64d389a917b90cce4938bcc86632f043fe8c7f0ff50cbe2778c3f09e10cae4cc8c95132d)) (q (ReplayFast.packedGroup 6 0x128e25284a302fd1a6e19f80b30eb11a660b681ab0b65166e5e681910c36156c4cf899b0732166c2884693978e1bac5b98669978e2434334468f83320b1c48c89a08d1b2f2c2d185a712121ebc0cc468b947a29141c1468995022a0c0c946879202175a33eca810cf91a16309861f0b291a0e12d81648d032ba457581988cff2d8c2c1409f813e2ef215bc2b5180e0ada23fc5ed08fe160a33ec9030001154e254855288372ef418f841a8cf70e541ba436986d22f4233cc26304c205fa33bc37906e919d646688a50b7912f60c585b2897712f425d817e8bff086c10f819688d30264213440988122f32046c0af011a11a223fc47f0bfe2f2a339cbc1063e05b40f5467188f2294c5e3466f81322f1a336ca871512064a335ca87123a175a334cbc71482110216acbc50fca158a0d7ca45035e230c16a4667977a042c5fd81048ccb2f3430d818f0a21198e5de814f012a041a330cfd91fd509e67e68fa904f1197e7c18f948cbb3d647b6465b9e623d1a32ccf071e3509be7838f20844f089c13746579cca39e2311ce651cfd13ae2758e4e8a6338ec727452f9c76395213ac2751c5907060e08e0889f337bc70444f78382380a279cdef1c0513c6278852f1cf513c627884f91ccd13c627584f71ca113ae27584f31c7913ae13a84f11c5d09d613582751c3109ae0e0826b1c09070611981c11be1021e0ce80d1011e097404343c3908608dc29843bd978a1f94468889886cf1f8c541819f0f7e1ea41b34285833e2a2443083c284e72e4438841cd839a09ca0ebc1cd1afa075c1de8d928467073411982851afd08b6275822c86bf0d7c311465589d6188a329cff5200d19467fb90048c9f3fd4802464d9fa63f92325cfd31fc519267d082808c8f3dec7c846459ef63e3a321cf791f1d19067a78f668c7f3c9c79e463d9e523cf231acf291e7d18be1018f1284033a14100462d9d0e0802315ce5b1cdd18a672e8e708c4f38d4723400b8016389213ec00b1c4509ce6be8232839b09cc0e68d5484e735446b441fba0b207ea132d05920b907d60fa8e0c844b07d4705400b83ea002c70741f7844a37ca0fac62704ca09f413981f703ea36ea313c2251bed18961128df483f7416c0fd41a9a09a06a2116d03d0459188e81d822c8a9340e42a44621a06e15221afd01306bd13ae808835e892740342754283a0160a0a140cfaf050109fe7d6827e87533eac1d484931f6d0ea61d48fc284073b5410142779da609da138ced104e109be766826e84033a6410042439d2a090a114ce930451089e74782268a5f398c27cce4d09ef38e4279ce2b09e3385413ace0104d707046f642339b22075a0e0c3bd038209d41358db31b1e08ca0e0c1c11bbd0ef66bd82859aa235920e7cce9039d07f667381ce83f70a140fd81fd20cd07ee0fd906e850b0a141de81fd20c90ef60fd906c86bf0ef4813835f20390ef61de903089d713ac812835f203513ae1de902e85070a0c811835f20310a0e1de902c85030a042498fba85030ea47e3427f84fe124c7dc427f87523f1213cc27909263ed213cc3a91f81080e13c827f04063b9213fc4f31de509e62788f0084ef09dc13c82031dc509e62798ef084ef13c477f427184e209dc1018ee084ef13cc777427189e23bf2137c26f04e2080c76f427189e63bb2137c4f11df50806100826f0a5e3aa2137c4f71d6d090e14182430a5e3a9a121c4f71d6908a614082290a5e3a92114c4f71d65089e13f82270a5e3a8a113c4f71d610896112827903ee36dc13842258382378a0ebc1d704ee09bc1218db483af07046f041cf845213ac0e7822703ae089427c44b980822ef2256c4b9179a12b45428bca8c2f407c28a90208c172a243d4885d06c104be467875b025e20b214ecbd10c1e0a720e2cbd10c260a720b2c19f038a062c0b24609861605e414940018002253448f88f8898b20e42624607978a234444c44cb8002132a065c19f094a05bc0b240ab833a032c05580868bf322645e24473857a05cc239847086d70dac5e845f3833a02bc0434469833a11a2197cbcb0a4a0cba211c18508450dc60ce808f07ee021a0c6c19f038606340b2435580020d52004c00906e1100e5e8840305410b7e5e2830d05bd17be5e88b63150e2d2a153c19f054d0b660cf82d88bd7215c10245e588a2300c22545e1945e2f222efc8db00122c945378ba0860f2a3418345db913a2f12064c1a1019117562ea8bd08b9b17345e845118a222f32213c427178d175e00088f8834f069c59545d3955a2f2a2e8cad91799173e5708bcc8b8f2b6c5e645c595ae2f322e1cadf179917060d7864c820f041c5de45bf8e7a2ef22dec89f178916ee44d8bc486eb00041ba4215816608522dcca2f179116de5188bc88b67067c0b24425884a2f1a214c429178d10ae2158bc6885f10bc5e3449d834a1272216c42d178d16c60ce8086820304045de410b82162ef2081c103177904160828bbc806f066c01b45af946a2f221dbc005076d144e2898bcc8a37146c5e645198a322f3228bc517179916b60d385ac83e707cc5e041ed83da2f020f4c1e9178107be0f78bc083e307c45e0456d8ada2f3a2b3c567179d15ae2b58bce8ad315a45e74361833e1e72003c00706c116ae5168bc88adf15bc5e745a9955e2f2a2d3cab1179516963fe8bc08b472acc5e545a1835e) (q (ReplayFast.packedGroup 6 0x2f244e98a650ab119de1c883f30ced16fe5de88c10b7d1df65e489c70ef919ee25a867a8a6714cc5ed48018fb2153a2dfcbbd148e1a842df47ff9792271c52185b888d7186c23547fd864e0c3418dc31b17891e4e72f87931cc11fee5e0831103d91f3e5e487cf0b5519be04d8313148219ba056c0ad0b611fe63cf8fde8b4322bc58385a08fef2f241f185b912960d32229c09908a51fce5e6858b0a211fc65e6858b0a3114d629a8aed17991fbe5e3837b0b9d1fb65248a4108551fae0bd858e8fb71134620844a87e307c401383f08b9f2f1c2178bfb0851171e3ed8bca813f2f342e78c7d0b8d026e04d809e8fc31d3400181968fb7174c63c85a28baf248c2eb47d396c62d4a3e8cbc9041e29843e7c94f09d90f3653083cc8f9b2a1c2af47cb856a300415847c9957a2ad23e1c7c317911f1e0b687c5863e0a323e1ca470b71157e4a48686847b2f1442c88ab0abd08e611c823d03b1084658f82108e7b2f2c0c9866d0e791f065248a41084d0c4e5de86a106250a8653f8b7d16a504160818035020908fe5e8825f054108de7088e13046e08fc0cb405d83d601740f647bb9792251452385b68f6b0a3402f82908f671ae43ad46cd91a21b321b8c0af06e10e8e5e885e707451eb631d85828f5706e40f5413b836608cc09d8d768eeb1f7c35a84a48e4f2c7c172872706551c1e5e3870708491c265e380990f1e17f4383cc49084d19262f684268c5f29a42d5422d86de1dd42eb41fd83fa08b2312c7070c9109e6384870704f10a0e0fe828287531c1c1d446178c2e1892113c521044d09c6290827084ef148413b42258a4218ba0fbc6170449073e30b81f68383073c30b81c083eb185c0fa44eb8c2e073c27544f7839e185c27b44f18c2e073c27842758c2e073c13a426b8c2e073c13542338c2e073c11941b38c2e073c0d946278016189a32ac1fd0ca90d7e0fe835e892707f4249464d8e121932325c7090c9509fe383827e85031c1c7d182808f431c247e7479f8e123f421b7c90f06de2f1a3cec18f0b651e6e5e2833b05bd071e5e489df0b55009e0f5802703e1070e0e181c702fd149e2938bc48f3307440e9817e8f2f15ac615856e8f2b0b0c735447d81ce1ab423e4793911a22240cc439997820c440dd81ea86670e6419947918d722c7c4cb42d79cbe0b5c730478f978e02642fe84248ed736343b58d8a855f186c0c882ae8f1b05ec3d882948f17234441a427d8cda09f40c94789978a072419c83008f0f2f1419d80cf05fd1e160e7861704d60f6c2ab4783978a0c440dd83028f03298451c477f92961df652085b8857f024c15f82948e2317f4388477b86720c0a3bccf1f1e063c2a3b9c1a90c420e6c3b947759286251c0c9476f95da14dc5e6427d97962d84481843a8017185c13e87751bfa1c7c3b7800a8eeb0894005471f844637a2384cbcf1f9212b47e546179b5e05ec6d841fd8c2e2f3a0e7c1cf0e3e2ef435281fc8a4314843848bc68e0f3e9c7d2870714ae2ef23b9d05f03f51dbe0fb81f48ae306ec2c485708ed31acc2524767977a034c188803d02051d962ab8dea8eaf2f341cb87558b1214423a9cbc1007a15e40bc81ea8ea306e439d474f821e1d62026c04d007200da0f0c1e117991d365808aff03311d2e23a847717b51d1e52485e08d8b1c6436281968e8729c453284508e831acc0be473f871e115c2f2413b9b1a04ec6c54145828a170a39ec9010875015e02b873b807a00da39cc0f10eb1103e586840e8e6f2f0458587b10661103e2078bca87270e4c1ba4733815e021a393c91f03250c7641c87bd1059028e0ac831c8113028c0444145828a1712392cbcf037615e42b346f5858e1bd40cc47238a2a266a2b9c57317b51bde5e283390ded1c8641c81988e23026438841d7979a061c292831c839b3dc47c341b3839a06cc0eb471f83fa01040e7471d9e163c7a38dce11109a384a083cff916023fea012c107004a040a38ccbc7012a116c1b242239c22088c709446d9efa11b47bf47179782065c2ff803f0d8d1c567ed8fec8e2738444248e128e2305e414644418bd2176220acf7d082a3dfa08bc3d1022e1102387c3950a211c3612d825d02fd0946127825102fd1c2e70888431c251c26763836f1d911c1e7d286711f4d1486763890f1d91147e290851e881310245e647019b1a362c37ec14f02aa065a2d6c361032510261ca8408845f08bc2d646fb837a2f0237ccf751f15022604485b08def072417c46f5921225ba28fc51f17b51bc63ea87d903251bbe71f8e528db32f3c2c586d88dd31a5c0c94129887604a42d146e3876e065a348c69102f91b865e781bb0dbf2f3c2bc840c8dbb2f4412985ed0afd1b2e3658bce8db71a84585896a8db32f3c0e483be8d9707242c983be8c0322cc36544918c0212422a0c61b03221502346cbcb0d021a322cdc2cf0b351b5e30985cc8dab257c4ac85a28da722ac34e88a28da30ac460d82b28d9f064c358817c8d9b22ac365c7d711451b265de803f02aa0412363cbc103da30540f946c5978e0dec22b842e8d8702cc08987588d83218c34e84a506991afe2b18c810b791af634a817c8d770af40c282b68d631f943f181928d5706dc0bf46a9816602c43ac46a791fa245c2eb43c5878a2f32351c339060904364cb899b0286043234ec7df0fba064a252c69702f9) (ReplayFast.packedGroup 6 0x4ea0a3ce411ca623620a0c141028e027a0abc157179d0c6e5e48a4103be178212aca691345055e1aa8929013e055c0758bcd01ce1a045e584a70dae0c6c42d8255125a2f1c5208bc8925b0f445a3840292471ebc791485b9252027c0ab83550dae0c6c0758bcd01ce1a045e584a7178a2164491431b978e18ec5e28bc9190a215c48d89c50d620c6a36bc0eb179a039c04f86811796129c30986d70c762f1442c885b06d51b5e1fa84a70dae202412a8bc4925705e445d435581d62f340738929013e1a045e5814902ae2f3c30985e9049a129c5e4892b06d20d5412688090c762f141b48bc9069a1f9448e8bbd08fa1ff43888bc092572f1c48d89c7104e0c5a494c91917990da630983f50bda0c5c62e8368924f291c5de492390b61b5c20183f512362f22490c85510ae064a3b5c4a7113108ce119876a923b1a544a58a4712e1246e5e38a4107a111f64a5847c922f0724351448b978a0c2c5e2825309151eae5e0803d0f552456020897092272ef409a88f2922302c4223490f845239a473e490b87e605fa483c3a91fb5111e2238c490891240e48185948c9b210c41640cb831e032a114c64d0451089e326822684871934121462d8c9a18b2100c64d040124161cb835a9207321c2c648ff948e28e247ec61b0152112a391c5890e4523ee028804f03e120de3dc8361024e20da47cca690219178e2f185c091ef2f1431d85d091eb0ccc1ca83910f222f32479cbbd007e199a1fcc3f913962f1a478cbc50fc6181a477cbcf093e15e42b5402d83221472015c02b005a111a476cbc90d6a251453488b08067114401984468c3b183c30e859e91d70c2c35148e98632067c33b48e787f2084a173cbd1138e0b9a472c17906160944048828c91c72f444e9859491c322b445148df979229a452085b691bb17f4146476f89222d8c14645358a6a1dbc0cb44ad895a2f3a37bc6b30d7917465e2878918161bda2c7c58f19421742432c94f10c9214670888511c25049635c88d1024923661618e688fc31dbc3f0458f93e227bc2c745d193e227bc21d45c5979a171465085d091af2f24520894508251d56153875506c1235606080bf0fa1234e42c86cc8fc314d43f042b386760acc02a82ac9197016c28d48c98b121472149c2bd05250a861a682a08eab2f340ca87548fe72f340c887f285830b0415d8bda840b217c10247cb857a06243e548c790ba217c0c9464d9d160c8c74441f58c9a07d44628e0683eb07d470f48c59c22384c6178dfc89133d0c7a083f909122f1a461c66d0b5922fe2c78ca108751dc63b8877703310c9e19383be821f1614087866c917b091c25b879c9177026418f828d117330c414548b79782010418f81f2916b01d403b842c8713020403f842c8443290452487ed00fa109a10ec38906e9015e0df805681932f2c2e98c8b0b4d025e110821d17b500d60cb841d012e00be01a8043005e03220f0cbcd03c216641cb8c530a250ece6f584f91782386c70e82231bfa13ca17ecbc507660bf2458cbc9063216aa351c2450d4522be5e2830d08ca0bea454c0990519229e1fc8bc71143271c5e4489f85262ffc14a489d9792274c53285aa885f2f1c2168bff085d226e2fd85c091332f442f4881e8c5318a47258e56912b18ec23185cc91272f2c5b1843a91230fe42ac479f9482271c51c477b861a192e129830487af2c7c1eb4625978a07243bd45218c4a1482140c2810a4109c6140864a845308a413841f783ee387a326c1f51c4114863cf864c84ef1e7c7f0420384ee14841018f14911f09dc78847af84ee3c3a13fcf9f04fd0c9e28a8bce86470c8c5e0832711922ef23b4c0dd0f5d19de2ae817f0aa619da13ec27d179511a65e385fd08d118be3178bc888fb1f643b440cd81ba11f202bc0cd00ad1dfe3bf8bc88daf21645e8885b0dad19d633a8bc48cd72764335480197a22d8453f8b4a87270ee41c947cd93ba1f32299c6971001126e7fc8ffb093614ca445c4a907e60de426542f985f22f123a8c0d30ea11e5e3cb8bce911316441a185508d7f1afc5e2488790ae1bfc372857a8cfb271433e44f98c2e13e2442cbc9148610e2441cb7d0b1922065b3858490ff12d425b817e90fb21642c1487b8d62228a43ccbd108c615fa43bcb6117a121d62598bcc90e706ec5e04393896a0e4a436cf9d04fd21a635c882a8f5f1ebc5e5486780b200da432c6b702191ebe34087af0ba520d63d48360896303fc07c8834895f0c3414840d7895e12c40bf40d581aa035c0bf48538c4a192a427c41917992136135827507b6088c6fe402f805e00c414847a19f0e0ea63d08f99075120fe57c8ffa907b290429c40438076011c1484035806a010c148483b977a0b14633847a8e4320f43904839803e00743808bbd0ed5208e5e4882704262904411465f9e56311c79642798cbe09e2413c9cb104d20c60e5882787ea2f1a411c3f5178d20865e487c307d7252c1f5481f97a215fc62685d4903b29a440dc6b91335205e5348758837306d40dc817e8a3f147c0a6815302b120567298e6890272f342c5851718861fc2408c5fd01320a5a09dcbbd1ac604ea20ec2bd083914662f685d880f3144403c851882332ef406781190ccd15ce2bb8572901f2f2452089c70efe0f8c0c9480987ea184c21e42f98602302c17c4805979a29fc34085c29007)))) (q (q (ReplayFast.packedGroup 6 0x1562144cbd10c1e208c2e641ed81a2034c0678bc914d20a240f6830f033e1564520846507f22f1c1bc846885132f2452481ec80d72f240358a4903db2f24534839e80d72f24035894511be02645e3406b979607b406880d30946033c17882f705c20bd4035829d1792271c144429d978e0de4232819f01420c3c42c86e117821b32035c4a3053a207c0cf84db081a01aa0f6c0d101a62f2c2518bc905e20bdc1b9829d03da1c245e543a38a620e26311822886e703440698bcb0946033c5e482f105ee067c44c8709138e2f2417b82f5061e20f41b9435d94d2235a038c03f020101465e880710c1e01445e3430f979e128c5e482f105ee0bd4534806b0af225141448bc103960fe43ba8bc711620e8a035cbc914d22f3c2b68567061e2c9c2c58951178e18bc03888d10d72277c18c844500d62192187cbc914d2072c4a8856685132f244a2862e83db25143be414f97a22d8c43e402980522f3a071ca7114ca1122050c17111b901261fc89c7085900a65e480d301a20bc417b82f500ca012401487e50fc60efc4a8831b178e01c418c862e80e32f4430783f51129018602f82b68053012403280cf11a2038c06f8bc905e20bac17b82f514d21ae421987590d86053c0aa8029033e11941ca8bc90512186c26182ad00aa06440cb882b163e0d7428d895100e2072c1c4402991a22f2453486b90d86012403280d305e20bac17b82f5005202fc235829d116225441df402991a22f2453486b90d8600a406980d105e20bac03087cf07f21f44235861b08ca02161ca844a80c32f245e8860f112a0fe41fa88d7178d012603280cf11a203845e480d30866053c30d88d1179229a435c86c3088a162c59382f105d60bdc17082f500c21f5c3f287e3055a2f045e48195105a0f0c0f98049053a251445840618d720c3c0ca806080d71f943f184ec805300a430d8bc905e20bac468806194d21ae436182ac80532f3c014819500c223443eb843480c301845e7806500d6028430d8029010a2f2417882eb05ee0b8417a856d077e25441e882f7179e019417a8bc9077e25440ca861b0052034c178843117920bc417b819f08fa0c6c5e38c490b9a07b44584431853a0a140f6877511610f465e5857304b229c421881cb0b9a0f4446944358d720c3a219ca690f650f4607180df178e1c2446e837902e211920b3c48504b1018617582f1179223441448a690d721aa2028cbc914821df42f088270b9901160c882b68053186c0148065179d00a606880cf01c20bd417082f705d60bc40698733179600a40b38045087e0e542358464808b2f24022805100c2065c4688a6907a101465e48a69179215644ef89dd179e01442c58589164e234435886b9128a1012028c0450a3a23441e88051032d019625b84b508c90186032806103e5101622288f880a3014402781f287a3055435c875a83db29a45e4418397921df45e7895107a5059e5e4845708ce2f1c5b089c7121a246a014c733178201145e48bd1097617342ea829d086e10c46248827086610d42488167178e2f2c334890d14820f4408b8405032e00a40f681f3081e05ec02487eb0b1e1f840f141678306059c2d947339782011425186c700521ccc22b8bc711322f243be89510e491cce5e0819700ba15e45e746f197a2271c44046d782f2237232fc65f1e2d14b672c852c8d571ac446888a285530b1463482a88a9f094c44c44bd82de12f2214ce27049a38a2208ce4b1cae1e52079c0f317910a7e20e853e84f300a40cb42339fda3e1c48341e98ff23fc20abc94d129e064a0a0c1e917a103ce0a080f302ae2f420f4c4a7029106fe03182da82932f44309836a828b0b6c21440f3828203cc0ab858c82872f2c57485a2823f06fc35541118cae089a043c0af07ee021a033c17f08ca0a642f9405b80b6019c15b40f58cba09e2079c9c7178e27740a1824d02822f3408880f50292271c5e3811101ea116c45389dd028605045e68733023e217407988c6823f271c5e3824d000a02641868945179e047c5238a4903d2051446e853f0e1205c420e837908ca00920f4c30d01322f040dd871108e22f2c14f82db15d205ec2d1840f004d047e4b98971081e0104635811f073105265e28859069a2474299809917820c7c239871105b62f2c14f803f15d205ec2d1828d081e10440f48029020105165e58ae90b8d047e5e0817b02f20a7a088c14302822f345de891d0632047c58f814481eb271c5e38099138e2f1c45381430282251407a8bcd028225145e789c7114e050c126800502222f1c1b2847912e625c4207804118d60e640bc8bc082232f2c14f8ae902f60c342d185c7081e2f041cc803f10de1b5a07acbc510b208cc1b285fd08f224ac4b9897118d62f02079cbcf125e252c0cd89c7178e27744538111049a00142a9854f0de203cc3f480f5178225c42bc8a29059e19dc0a4816f007e24b42d9454f9296271c5e389dd114e153c29983188a9f2f042bc8915178215e44a589c7178e27744538a290a9e01040788149059d24564b8891501e2052458f8928925f21bc14f492d8302065a494c9191339216e2278c0708a11b5e20e829482932f0412683110e660e64388816f118e066c33b41438286052404f429f853e2f2a1aac33b03760c44067863b060908ce5e68bcb15d2246404f416582e2059209dcd4f0466) (ReplayFast.packedGroup 6 0x5e40f848ed978215e40bc8398915f094445745af8d72205a27acbc90b5d07ee2bc81790bfa13d20d4c1a903f523ae4b0851c91cb184c14c85d88e8b23444a28a69103a1ae43a246bd8d72111235bc6b70d7908d611a819691bf0b1c34786af059d22f61fa86dc912b2c0c57285a2880b234453484048e0b234438245e3911e3c8a055c26301550ca619485e2815b130423182990159110e23184428d130e0c5ee8b030b5116b635885ac8abf00f429444df8d12157c0c94495881e137a0dbc1b709290d662f683f506b116be53485ae81f303e40cc48939b1a1dc46c5457f98b615fa442c1b309e52206791887d9e720a723c2c7851eb921a62f68099052121364268bc888930e2c224484d94c2235a3f0cf771f1508ee708823b1c251bd637a8e10846708cc7fe462d9ff21f847fd44af9c2212bc70943e58026003447242038c5a080a100c20104050896316822484cb080411241a9835209920c1c18307c9210e0c18f62853b060c7b041f783ee0a720fac1f50539090e741824283db38740f6446b88d62ef206bc24b01ad019e38680668543274c15044eb89d62f1208bc117178d10de21b8bc886ab097c1aa410d821a2f321b4c36917a11bde3f286f6874f103c2bc83a706ad1da60748768845b031c06c822c886b10d45e442a985522ef23bac9470ee9085e0bd82168caf05ec3ce42278cae089a3a2c445058d1a5634a87448d5b1ab43ad47959b1a362c3ca870088bf117c7fd483b8bd215fa1c2c38506e920be0d688ea905b05cc14b45618ac23fe2045c8531f16022a40fce6907111fce72581468fd3179c40f47cb8f7e182a1cfc39f0a5d195e1ed82c30cad1c16359882a86fb1c141be427f85da0bcc15641cd839a09fa3cdc91305b507be0f88bef03dd1d76059875c87670ecc0f6430f9e6e0c3a3c2cf0b024d15165e08311035a102e2058716897b0b1c40e41a39b1a362c0d18700835706ac25e45438f0a089a269cff91ff60ebc2a2854309a51e5600287708f1709dc7f8430986120c123c2c5490cad1dce48f879089fb2f1423284fc8e9b00f45de41279e3e1b62019c85b0066049a2a7c54f17a105460a8851e8e673a0412147279ff214d47fd40518f960142383ce1b03d906d60da80ca8deb0f0c70946d99e6a0c3a366cbd116ce217c2c141a383461dc2361cbc91482084a104c2090d011aa6279839e8d4b00c402387da8d3729042f0466992a22f2232dcbc5019e1e6a2b0c5611ff519061cf8e408c4f02cc368462391a221a2304c2450c1115261cf8530892f0b6c24b43738a920dca06bc61301ad188629881108c3b3cd41878f5c8bab38447098237034212ba2c7cf710f41125e228844d0716125a114ce7d045115ce1cf8e411ca50ace05882b2811721b432787f91fe24004249808a88830e441ba40d781ae11021e8c3d1044d15862a18545032d045e4868b61022d01ae7fc806b1ff5152e1ff867a8a3b064c0bec6b502f9110e221817e89ef0a6422044f1819e0c342b044eb91a2149c64285648813196420442d19cbe0b4473043d78d720f5a26dc1710b65082e10581990d5a152a258cdfd07a612c225dc6b702f911b65e282450f11119e23681971efa119c7bf44b1873e1d9421444af908621240cc449582da22f2244c1e71bd511ee0b685b281f303e407f882e88f306840cc446b907611ec35281ea86032f14184832d060111a60b7839888bf2bbc5788bdc88870a64265443f8c420dca21bca650b5d10d64df8a65110910a62148d4f109910c62148d4f0f091026244865a87cb122432043ab89120eaa0e0cd4f03810f6e6a7842909d50f4e6a784f687a3353c21484f084eb353c214827484d7353c13541b39a9e06ca1cfc42907b50e6e2148626801710a40058e351c9106a61f281a886e70f941cd430f89123d2a14ec4291c6507b62148e30830712247a6418182de16ca052c1810b65022e1f2835f0ee501ae29a81a10e990196248810f0e0d01460c482bd092a1a6c158402985ea0bdc5e4802900ca01444a883d3179d014630d82f505ee00a40328bcf0b120bc406880d300a2060c1df855d081a0e5c03582eb02ce19945e3840f072e29fc0c788c90b662bb404584d502f607b42d4849116c6043c1b784af0e0e029423a82c08513043c3b741ed919216cc0f2caed031b05ec064412d85b62f1a093c45f032d01960328bce821f2d8404c8bc6805300a40328bce821b186c3f9402985ea0bdc17880cf05122f24534806b00520b845e7829d138e277c4ee8bc7128a1eec1cf81e50182067c4308a8908ca0e5408681e505ea0bdc178828910c22f24014806b03da0a744e38bc714d20e7c5e782e10db2162c2b6840f0132234435c8a891792067c232806d07f2271c5e38479084e124430e842d08b60e5406080cf14d21eec4a28817088a043c54487a91126169c4ac87e1059e1022087c5ed021e049c3f08ac10811049e06486d502f61e9c16782951782110c0c6410f97a2043c2cf410d91a21f8c21986b90d561114393810d0a2a2c9458c856d025a103c5aa830f0c3a14440ca878b118612c409386f4861f11e402080990201079617b82f105122f24014829d138e2f1c17089df13ba23b4187418d9792271c5e38101007e079416d818d009201b4232430f979229a41cf84790f76251436780410132040214ecbc914d2)) (q (ReplayFast.packedGroup 6 0x14f2423c9c717911cde5e88a7f029d1c6e5e086a10e6d18de05f83eb0949002658e8008834f26e442381a688f31c6c23c82368b8318dc4964315862a1702502c38f08ae112a47fca69128a23fa501c17b11512806207840c93fb00f433341458f6a05124e4c099139127ee1fa8582878f19a41e345118a22065a4fcc57912e527de4d582ce937726ec21549f582fe154c0c0495197a2271c4a845b5892216d42cf49f39fce2aec7f449139482244a482c3331209028e5e6849f014525d65e885e70942255a0a3ce4b028d1d7e0bd828886e30dc433b4703895a29fc3708bca823b25d4381811d0ebd27c612688590c1912963ef84a493df1a745e04927859225141fd47878cd215742db8087124d196e5e287871856196a2bfcbd10afe123a2a7cbd1094e18ec2a749ed97821a742d2464b8616192a172c6b9163e0b9237fcb1b0dfd27ae534879e865f2f2c2bc832e93d30364062817b02f2230c5e548f1979218bc388c8f106311bfe53780088dcb0c645e8460d863e1c42302c6050c1905d65e08175043607ba2bdc6e50dfe15ea4f2cbcd072e1992130c26104c61572258c13b09610afe122830d057d10c62188429178104b600e8017114e271c09687da907720ec5e849db81d603a4449498b93162f22367c1930d661b3a4c1c3eb179110f64da843c8a37030428d41f783ee38440fa81cf1bd637a46168e12856b215415a46898d122f2a3f9c3eb130509d613a87f290cf003c433496d938e25b24a6c94d1791250643089408d0f2a0434345d79502175a123c599048d24be4978bd0926f24dc5e246b78fca1ada194c4770651225644a8bca874b2f441d285cc87fb276c5e2408f87fa023a153c7e3054d26261ff898882cb12ac0b24301978a097c180498d8036005c11b446b8042007411b42c5858a0c8c23548838082040a3a4c49116c6043c3e3453d963e14f45e642a98e920aa22b7cbcf077e30942b747a38f460322390cbcb14fe2d8c34641a7962e069a354ca7f110512c625886a8841b1c8410647b98f320efa2c2c58517a1170e5de802512a916b63dc87a30b59056e5e585fd17960de40ad451b979a1efc4c68a9b0b85145e5e6851b183e145a44dc57d1135278e04882490519147e19c833f0ac907ee24f819702b20dec0fd415190b22d8c2cf414b8a3e05440a58158843b0ddc10e49e1979229a40e549db8aca32142b149d994e215624eac5fd0455273e3368bd092fb2d844be40ab914e271c217408f811e02aa16cc7a705b111ce122830b08e527362078566919706ec3f38bc4897b251425e45cb897e13042e584fc8d5337f45e08de90aae1aa2288c8cb0a2122a618685ed04a622a24e4c2530bda1ed22ebc9010bad271623e83070325270e126825f059926de1998925089525063ee8940854f218415349b5936a26da4e0c09b01320c4a1d4cf89075126f65e481570c5d1f4e42c87d29377009416d49b79792251431749b58c762f244ee89df168e20124d9c9c7178e0dec4b643e787ce0b024d8c45707161d0a4d6cbbd00ba26b24d7c6690b6d26b6099866693470b240c983190001015e2ae8056933f01f403a874293372f2453481c71009265652d85b6932721640c9866d0f5216b24c7c40f0ad520165e286b10c0d0ed61da8804931b1efc2d6415b979605e40ad498b938e2904109479f928a1e7a4abc95717a111a65e0857908d1262625f84ca829b2ef404a8475029a0402433c1c310cd2616191824d05ba16ea4c1c4a5032526065e0857902f217fc0d881ee926b24d45e447f582f60c8c02087f503d51fce09d86171c0e1c1c3f9497f979a0e5425a810c92fb2f444e3858292f7215c2bd448d816602c4246484d909a2f224bccd63044d25de7f38ac11fd1117e22f8ff892eb29b43818a1083df07bc5e04973979e127c2c5856c92e33c0c2044693978e27243494687923e1a1a2d8c0910b6108de11b8bc10aad25be1fc85e084f31b1c02e827891c72f445be88e292db229c22b85ce92d70b6c2e74963889a29c44cb475397820c7c3a943c5965e2cc41e24787978a0c34122878692b71e6427849578c220c5a4a8cbd116c22542283c1910a0d2556494802e8c03234430047c582f21f124a9c177051525463368582929b29041f585e0909b26fc4264941951a0d8249fca7f179924f61d586429257271c20143ed883a0fb4160405780ae05fa1aec35d17910f76495813b07b924ee5e8885905cd0f761ee8d62927318640b347f196ce1612323c75b088a0822017c41d005e065a123c61b0c8d059612381648c8f0e5c016435794a21a841ab432197962c2c3d38a89064113a65e681910fe101fe03f84e882a7054c0cb44e980ea144a045cf0b09d23c9414e86351eea060c323808a926f22cc2ed493594d2055c0e54933979229942ac449d82721272249d009092520fe41f8ff88db70fac36d402f812600ba306c60d17b524c65e6860f0ead24be1258613062d08265728ae7041124b63068166902b38fc40a8228925713e4383855692530af40bb828e8b0b16146528582856b2dcc3d488350de622b40ca82a305692476734824291031ebc44045158a2a2f3a48dc17b07311c5e00c801700361c5a48acf39030519767a9865c91f32f042bc8bc1061623e2450c63b11422f42489c90d12d5241e486897488133c5c295840891f3) (q (ReplayFast.packedGroup 6 0x34c17b82f505e20bac1708463000e2f245248340800f001c1b7806f026211940258abd033e168c4c189b912ce1b3a003cbc90ab2271c5e388a717822f2c53f8065059a187c55e80c9082605ec0df857d0aea151c49c842f08ae076410481f3007e038420e8006837f2f1c02f802703d60b6c072842c801328041188bc90ab2271c5e389df027a2f340048a7f11a22ae455e81bf0a360a9c3d48a03059908c6118836f099611940cf8983137225943674231979616a43af85a28413115c11c8234840f2f2410387e50fc60c642ac420797920e745de80cf11a216bc219811500522f3458f86b90046247c0a48bcb14fe15641a0894511be277c40d883711d5051e240845510b504c603780d301a2012c231859e81e32f24524843913be26e206fc85108f1012e0a48bcb05e20b84232804b051103562318358819b030c09888b0811738dc16183d08047008c5e680f1019a022c5e740cd97a212cc5e7408b80462f340148bbd01e212dc25a8bc901aa2344219894507f616dc2d5872d0e52277435588610d9d008e0788bcf004603346b182ad01a603442318bd1086a00a41049009095a3da40a482f105d60b842068b1f17962f441b6840f179200248198fe71f2623446bb81b30c2e07d400584191faa1f342ac834b178237ac1d98e451e0618a406f84291c82051c2968243044a1ebc045820717921f342ac89df0d6200244688e4b04622afc0df860b1c6e0e8a118c37f08f61efc4c14207813e17143df81bf979215644ef89b906322914359864681bf362c44980df040d008e1568bc9179e034c07880d108c62f4400488d1095a05245e582f50f9a15644ef86b10696008c1b388591372064c45182d3147a29142d287f5114a25943444023979e0ab406980f101a2118c5e88bc90ab2271c5e3809902922f2c3e689df0d6200a410482f705ea0bc417582e11782008c01f80ed008216941a68319033e1efc4f4846503de0a5403781be80471ac44688bcf095a08c433982a70046064c4c185690d661a443c885150b260c9c415434b88fa0d3416c8318819b0bac1788149179603c410480cc855b2ef410482eb05e205240788bcb019b234406684ad069602cc2e684ff0a060ab22e6c6b9088a1a0458f832706fd14663dd8bbc80bf017c47d82b689870e045ee8b5516a5104e054812c881b2f244e385588413033c1ce8bbc82d305a43b68208877f12145ed4327888a1d6434084c30c3e027a0c5c60f0a3103c6078818b163e0cac35c418b979a00a41ce8bbc825705ec3f58ca30b5103c65e782f705ea104c2e68bcf05ee0bd4206840f064e0efc2c48bc90316173417a82f7179e103420780f1128a04ac2db4413979a00a42c48bbd17920efc52389ae86db2bac3de836c840f2f2c53f8909040e050c0bd876e825705245e587cd14fe0bc41758a47147a291464b8bbd019e15641fd86b111a2002423d838308261114359834d0632228c3df812b106511ee468809f06da187c3df84c303261ce4367432781e2062c0a48bcb05ea0bc433483b907f62f243e685b70d62291c5de8465033e1b3c0c987050d2e065423d8bc081e305245e58a7f05ee0bd41788327163a19a41dc83fb17921f342db8a47148a2ef40678465033e2344367819312ca1a5c0788bc1088a1d2420985a28b9b0bdc3c382f705e22f1c20188d688271a0410486ac83172f2417b82f103162f1c52089451256104a0c5cbcf0b9a0bdc36583b9179225140c58bc10f0e2f242db8a47177a11940cf88b108f91e1e45e8bd08317173417882f703162f245e787870d95049645281248e4b187c309859e8b9b0e745de802917922f344a28790837f06fc02443a597920e942e68bc71396235a34cc6af13ed16964a5874080a7014c10f821880bf017c03181f089c328245e040e781d6039c346840f081910d6401843505ee0bc45e8884d178e184c1d244db97a218441d2418b83161a621c2c377070910d65e784db097e13042328bbd086a200c2704435886a2f1a270cbcf05e20da226dcbd110050e8e16183a2880b168c63d85a887f316dc64e85b887b71ec440343899792291c47942a987b60b0c1c4429382f2009a039c1770525008e039802302fd0a5e5de822d104105260a48bcf095212ac23283a1177908b65de88ad1792277c373897b055215620c2c6b9080905c6545891f045905260a486690c5e2f241fc8171177a0e820b8cbc914d20d0452480d105e20bdc2708bc7030a0524011866905ea0b8404c85fd0e120de40bf819f09b605c44588297179e1dd402a8bc111da00fc362456d8a2a15b2270c1490cd20bdc178877d113106163f48bd080c30614030414985ee1c945e084e110762f1c17888d302910d061a08bc889c32f2417a82f70e4a2f044e6856710762f1c17882e10bfa270414684e10b4a2ef43848a49068325141a045a582f62f243928bc111661a8452382130b4a1f743ef83191131282635085a490770bdc1788bc906ba272c4e3883a82d702640508676824b233445140a582d6029207cc12501f11fee05980b10df723442d7456f8ade1bec1df45ff832e17fc01f87fa940f11143ad810903311c3e3878bcc93db1ec44f64801938e2002045cbc71eaa0ec404549b9979223ce1f585b684f32ef45e08017003600fc13c88f2913711dc44d492d94d2111229ecbcf0376) (ReplayFast.packedGroup 6 0x8a131c8230941078e5e68bc90152005c30d8589072e127c28b89e503c614e426784d104c604b42a582db01c615622a5cbcd0c362f245e38a41015204b44a285e084c716245e882630a95050612f81408a9715742a54539979a186c5e480a9072e127c2c489e50f2e0ee41dd855d0e1a15040968539179a186c0548bc9025a1e5c3348087178e29042f04539977a291c29c467993a62f4433c836a8a832f345e884b30c7619940e244e197822c2c27042af97a2092c3b541ed8162150461882ae827704ec38381ed118a0e8a0e1c1c3061a1a8a307c49116c6123a2cfc7070e3e06ca284c5090702167a28bcbcd0b12145a271c3f50c1d008e41e89d90045058e5e08b0b02c50fbe45984e287db103418243e787ce0fbc20e43e787ce0fb23f3c6170821011e5e8863b008d1c6e5e287e509d5183e308824b0c1d1886460871a8a972f3c2a5862083c30e8c2a441638d2e1b320b0ce4b0586394c48e415f83c22f320aec16102be05740b1838108091f4e53488f4836706cc38381ed118a22123e3c7491c0e07b426d87bb9bd622123dcc4f90c8237ac2ab44b1873612c2100c52f0c2e18a42088200898729fc26141c18e92070214ecf3b05391ebe79d884283073cec0c143d1911e0f423d1c88f1e491e063d783d08edf1ebc79241f783ee390a390c1f71c89002e0fb800a83eb07d4721461783ea3912297c1f5001510c6218852e8a6310c429844f98862390209dc13b09f117fe09d8616836706cc27c434b93ba0d2a2e3c927179105160a28bc6855306b42ff427584ea0aa20dcc8550b8d032e0dc80ca8b4b16945e7447988f22f422e2c5c501910ece06c83b2864f0c9c5e446598e422f12108ca8d042116b654185ac828319640a046a98d522f42226c01d08990f7e1ef8bc8838f071c5e442e185c22f423b6c97d17a1104e4e9841282a305445e845a196e216823b5c76b17a10c96192889a8c6f030431b476190022f42096c9d302590c5e4818bd084c72f44309826308020c5a090c33f016604843b042eb95120baa1fcc3f917911ade4a386b681f3111407c4769800e29a45e4475f83b21f6a2ebc94913a2175a3acc9450f011b365e088ab13d90ba636682e9129912c631484b084031ccc10044b1896208021dac859115a0ed23a6ce4b058618aa3a4c1b30c2d1ce65e481c9061a18ec3518a69000d1cb63008d628257392c161812a83c306440f0438d979a127c1c647258e4a186c49f4729938e2f22172c7e305c91c863f1852685cb234417242118f7e0842382c33517ba2c544d046df8fae1f9c36f8bc0850b1efc1424257813217b412b87c68de302643e343a7916e0e9c0f746ed978e115c3f746cb97822f2c0ad875302fd16467f38fe913e62b144d042598b220962356c11f13e91a4641988d0880f0cd420389a08b4f2f2c41a87a9157e169a201c33f06721afa049c9c70805007e00f8017061a107404982450a7d0a1e5e882870db91a265e48a450b6d05a60b483828d0f2f1c1fa896a82ef05dc20e88108ce72f2c5b18a7f0e420664645876880d73844709898d00d6212232cc9b51011191e4a289dd0d0d04c65e6897f026118f604c88dc8c6b209c2f4c8a717a112865e885e90942092c4ab4621979e18ec3dc460f8bda173e18b89b5096617622e6c63b12b50c3e36c830f0cbe19621eacbcf03a60f522e3c7e311c117165e587a70b8e16be48081928b5b2bac3d14569896618ec2b445a9977a1bb41894471863e11c22d2c5530dbd15ee43a89308a4b2f4449d8ca50de1078e5e681890a4a078a065c70d019605fa2b4c2530315151e5e6887f0ead11be04c846e83170fd40c542c587a23c0c3d7409b8af205e4146809b0589146e3618bc68a3305fc2ae803d10cd0fa61f483e68a07252c37b44f3978a0d3440244db9bfa155c19544b188221cca23dc8ab115a1d345e04479937e275c5e385ed062f123c62e831688ab19a43ff41c794d2071a1efca4707bd114e4ef857a88a3218419c8bc4889b005c00f8034886b12c429844298c260fd424b440d800e29a45e4440594fe1f4a1c6cbcd071a148c28b43d18c6a18f432f8f22876b291c1f183df10f50ece534891f02ae265a1d1c13b09e50dfe03a823686db2f2c4848ae905e908a646c822880eb01d403e84508657381c383432783be235a17ac40517950bc65e381d90b9d0bae06080c501b221842d642e194fe238a156c5fd1251090e5b1861b179a29fc39242418136114a11fc32d067a2f6a11cc4ad14fe08fa11ac8bf179508c61d08d6284131f5c3f388ef1781081e35c8a6f164a0caa0dfc24110822f02098c1b702fd04ae72b8e6a824f2bdc57d8bdc81fb233c46d8bdc819b12c431040659e2e14ac093404797a2097c26d40318062011c2264023888e2f1a003cbcf000e2f4401184c1097e119428c404b9c22384c422884b17b9008e17882f7000e100c2ac400982562f2a003c023000e21840668007112e05245e5839d177a00a406788d117920d34359875b088a15644308863179a29fc59d8b3301e62c7c0ab851d01fa0ed2003c39d177a05245e5802300522f340038bc90ab204f41a54007979e05245e5839d177a00a45e68a7f019e2f2401182f705ea0bc417082070ab204f445389df00122f242ac89df004604f41038bcf02922f2c21a839d177a00a45e68a7f01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x153c5e7438f8396153c5e741cb9792072c42c8a69128a16ac4ee899a805b127c30d838f0a4600b225cc00b0e99101e4a28a690dfe03ec53f8b6310b21cdc0a882d3066a0b3c35a83190f5203245728ab7157a101a251ca49068112867818f170a562202032cf0b00c91276241849c88f73fe47fd81070a6e1e5217ac95912be0bd20e5cbd1179e072c0778bc6865315f419441cb9792251453481ca88e727844a28bc8868f2f2c58587dd0fbe1cf20f6c34703d9115658f8fe884b3186412c4313977a0c4c52386370dce16bc36d444d9792297451e85b688433c5c2f18420889302a422d87da887b26dc4b1443789461c3a213c26113f50f3e72984f9079e1902092c8590249108e5e68973093e135427444218a5621f2205cbc917a22f1c34989c70efe25421fbcbcd093e1c6420543df904a1acc4c943db97a22f244e386c281eb2f1c7aa83b101e903ee52285a081ef03ec07b896887b30fd416d87da85471bac2f582a30c4d0f3e2358794879722ac58583da87831a2c2d08382873f0e7c13743b9861e3d721dace070b3d0e6642c8bd08527392c149438d86de0bd2017cbd110b214945e3802f17961cdc121841282c319040b04373911a18b21b8c6d90f5d0a762f1829c80773c2c01d42938c820a4a1b5c641073d00ee3d1803a86d329c42d5415197a229fc0a8428386e6402414140ef84960da2074c0dd01d203bc33942ff9cea103473942ef8c3e108c210419d92860672105c9d30415047e5e0817f023e1d4a16ec8d10f650abe72582c30a850a763bc829c852f0b0c40a42939ca609be161890e84c7026432442618c6a2f220bacbc10af205d2051cbcd0b16028a124cf0b0edd08b61fa84a7087a0daa105ca470eb10826786826e83ff0fdc48541e3849217ca0dec67f17a106e65e2830318560bfa016c58b00590676480866a82b306f45e088ca81f31ae407c87b2804f2f042bc8026825b3fe457e8ffa81e304ec26d8dea815f0e5c30d84871221026e2ab88850a9101ce6fe87c6807721f414e865f1e3d00d65e0830b05250046008802f178e22845e48a41042500be0178bc9002218ec5e882f305c630ac2068035179229a42ac403593ba277c445803b02fe23a423e819f07d62f042bc816f03d61ac428184b90e8100be0178351177900be00882f3005e10341dd804d05c617f40398035179218ec5e889b3179229a42ac402f979200bc5348558805f008c5e480110c762f44017819b063227744ef885911a61aac1538bc108f605ec2bc8398805f0d445de4011881a2f24011802f0022093412d825d04be0b74177855d17a214945e386770336013446888d3178215e438188e307821b8404d89df13ba0c6435581b9054e11ec48d8bbc8137234c468840d0d0a276404d8bc10e7600f43d583d90796017426384cd088e0b6c05486e281372ef40dc829680232f24206802f013602bc0e88011055e234c2d28bc0815f0abc42c8023025a14945e3803b0ced026e01782af081a234c0e98bc917821d4c0578bbd067e08b40dc83eb076900be206824501362ef418680f1178e222c2fe803b01320ab423787990a7e028418282bb0aba0dc419e83c1009a160401782db0e960dec3c7412d894e184c27b40f1855e2f244e38a410425026e5e482af01362f1c4a287fe815f06ec185830481372f241578245081a00ec04d86690aba067c52383e307be064c281409b91161034122803b0f322f241578023079e03c4057870317821804523809b0fed02be445840d048a00ec3cc8023079e0abc078809b015e222c206824500761e642fe8bc9055e291c4ec87f70c021a145e08579061605e42398609060a009c16d80350536112204dcbc913ba277c358888b081a091401d87990bfa008c523850311d20d3418c86010d561efc5e088f90ea60c8c348809b089a1d8c1e140f191161034122803b0f32164c1e040af855e200a01dc0af07ee16c2015c8d10fae082a011c03b0056008c5e683970b122f4431d825f07aa150201dc03b07422ef201dcbc900762f1c52089c7128a1782026c1d3009900ee0158023179a0e5c24f8517007605642c489e51116021c2328799009a19da015c023179a127c1cb858913ca19a41dc83bb0aba1c340578bc90a8200ac538815f177a021c23281ff178e29042f0402b979a162424f89e5072e008c1dc855d07761c342a08bc90cd2186c07880d100562ef44e9812c81e32f3430d83970b12127c4f280230772157405783bb0e1a15045e4866901e22f2405783b907761c34334808703fe2f1c52085e081e32ef452380f1178e11545de415f9792291c2db412d948e10da078cbc9088e19e421b4023979a127c30d802317a203c4334826117920dac5e38a69039503c65e68589178a186c0af8209093e1d5c0ca86231322261c5e68bc50b1208240118bd10396181c4188bc7049a25d2011cbc9179a186c5e288d10b12127c4f28397025a19a42ae889d033a02bc01189dd0d62159440284eb01e104b65e28bcd11a2162410485f90bb613ac4318861137a03c61918861179a127c1cb85170b1227944e3863506322f1c534819b0bfa19dc4f1809109b203c4213403b979a186c2c4838d072e005c0548bc903c62f144688263025a128410485f90bb613ac1268323053e00ec27780e30871098e5e6826317a112865e48669113a) (ReplayFast.packedGroup 6 0x1aea0d8c1b1179d101e41c81ae835b0c2c0d681f283c3392c16181e1103d0fde5e488210a060c6202dc05b032d07866fe81e087df0b0c48e41e1978237a42ab81e0806700cc7ae431d963e0c721f4c7bd0c990d5e4868b0b06ad0c567ee8314873f09bc1cf8765035d0f9e189865308323fa21efc363109d0f6e5de835081632f2405840f18bfe03c21e5cbd113ba17ba042c17f03fe02121e3cbcd086e05fa09dc23102750f061d18230876717fc11843ab86f61c221c7c2c903510d0e1c3838f179d059e2ce834302cd07665e381d90e9610b21cdc46500990d7e1af813a871f2f1412f88f6870f00bc4268387179200bc53089d3128a16aa1c3cbcf01de2f1a1b9c73309410d7e38f832a810706cc38f80828693194c18983631fcd0bde7ed82f6868f3c5c295863e865319847ff427784ee194218ac2771fe50c4e3fc865085ef1fe47f942f38a5e18aa176c39b0c550b9e29786288017002c31442e3a0661952168d03306bd0b26819843e856b40d432a42a9a06a10fa151c9bb178d05de00c817684c7161c2664259869209620d8c1b113f108461318bc682c702fc0b141f187d20f9a0ebc9d308f1072e06383b2838718cc18a41c18c620ca2077c0ef17a101361dd804c835f03fc21841ab84222f320bac5ad1795052642f845281ff04ec27c4089811205fa041c1c10e0d01961d5864480bf397c73082d106e500ce7818064805f2f3c019802f00be12cc5e888d280bf2f245e78033005e12cc5e88859095a0b9c5e381cb1782017c01483a1010e21fc01e84a30835017e1d08bbc805f2f240d5802f178e271c28d402f979200bc02f8bcf0396072407f402f835600cc256814917962d8c01786b901062f320a4c033179e05d40e5814900be12a404381c282eb2ef41a8405f805e06ac5e68033095a2f3c0e5863b1792017c5e581510e6e277c4ee869d17962d8c42c87751616169c18c405f80be2f340d58bcf03962f24019802f010e154c0cd8a69179225141fd84ed060d017e5de83a0805f2f240d58bcd035e2f3c0e5803310b214940eb817517961cdc4ee89df03e2072c5e0840d105e072c5e781d7035e2f3401781ab00662164292817517961cdc4ee89df095a2d8c213824306722f0418881c905e6153402f82a90716115c4d8844b07be12320f8c407114a1aaa0bac08717820c440e48c5502ea1c5c2a987ab14d2128c26488910d89075e1a88bbc835f2f240e581d7179e06ac4da81cb105e2f020d5cbd10356072c0198bcf097e13042328c5d067207243bd41ab979200cc5e78bd1094e2f2c0d587b1177a22b430981cb04be0ce45e684ad035e2f1c5b9867d14861bcc1f7892105461a7415a819283af29a400341af979e03bc5e841ab97922f045e881cb067200cc5e78c5d039229a4003864a8163251452385b714d100ce5e781cb039200cc05880ff861a1a8c3b440b1977a0d42041cbbd06262c2c35085a90b7e1a343ee80ff079500ce0e58bc900662f3417982ed0ff6141a019cbcf03962f240d7863b17a22d8c42c803302a21cdc53f89df13ba020c3d88b0b068e169c0c983eb094a1a5c1e5881881072f3c0e58bc90c762f4442c81af0e6e27744ef803301622f0404140b1880e22943554083979e072c31d8bd1035e2f2439b89dd13be21643558367114a020c1f5844c81072f3c0e5863b17a206bc5e488590a4a2f1c04180870e6e229c0a88b7b14fe03ec5b182f7006614241e0889501920dbc0bd84cb0d061462041c3a1177900ce0198bc707b6020c01981ab178e2f3c0e580b1179a07241e3877c83572f3c2a781ca8163072c5e781af00662f1c263838f108e1ce439b40838066072c0d78bcf0c762f4442c840a806706bc5e781cb039205045e8885916c600cc3928423179206bc0e58bcf02821cdc0a88bd113be2774041869d03962f3c00881af0f6225140a08bd114fe2d8c42c8b0b0162072c0198149105d02c60b186cd11861ae45668ad1157e26744ae8ab48107072c5e7814117a221640198945035e05445bd8b7516c629fc21387250022131c0e48bc102ea15e4188856d0e2e03ec16d86b9087a02cc058881714d223340eb403383960ce41798bc907ee2f3c0e58bc902822f440d7873716c6216439286330c720bcc17184c700662f3c0e58bc902822f4439b89df13ba1a743d88011128a03ec0a88b7b16ea21643698a69119a11343ba84cf0e0900ce0a08bd1114e021c0e48bc102ea1c5c2bc81ab05b60b240cb837b1366135c27285f10f5607c40bf8097070e00cc04183b687ef0fdc5e644cf95a2230a263cbbd07410fde28387fa835f06bc5e4433584b606aa0ebc3350b3506be2638bcb099e0b240d78bcb179e2f342c581d70c36133c0e584c711a61512164ca690f3e2f1c25188910e3106be2638bcb03962f3c00886ff128a29a442c879f178e050416481af0eea18bc0e385c713ba135418c42c99796072c1648149105e2f02164c2c917962f3c5e6858b03ae186c0e582e3099e29a426381c90f3e15641a088a714920fdc46942c989a2131c5e581cb179e004437f89b514d221640d789450ab21dd40e389dd06320b2426ac6d30f4a250416988cd066a166c41244d1899e072c5e784c7136a21642928bc7010e2f2c17981c9178206ac36544cf977a0d4218ac5770bee11dc18a44cd8c2a1542263c1cb1796)) (q (ReplayFast.packedGroup 6 0x37e113820881471e040b2405f94821bac4ff4059887a00ba01acf690762163a005c52b1e2e3c0c73a801d1bfa0e846b1800b04ca18fc27b8bc914d21ae44a28f55178e3f5c5e58f93079a1a647b483b1028224f401a801d0d722f245e38087179605045348945059e26a44d38b1f0ee61e445648ad500b211f402f833680b32f040dd81b50d9500d67f38059178206ec2bc84110e66128423c886d006a134c01740598a563c5c7818dfd0742358c00582650c7e3d5435c8bc9079a3da45e383b1127a29a44a2869909ee3e4c030841102921ccc1d7805880bf231c169405b9bfa2f046f485570782152202cc4a109d200ba01bc86d005f214c168402d90ba142200ecbc9003a2f1c520834317a2271c4a285e0803b2f245e7805b070e041c1c38e750a2e35dc3a48de90366185c2088733040200b41d88f69003a392c7c9805b1fd22f345e7834317a23c0c3c0802f003a2f0458587b100b62f3430d808703220ce45e7858b03920d0c011855b0776151c02c84ad01a6086401b81bd108201041d6402f9e2e29a435c83a10a5625144918d630a46133c7aa832909421c7423c886d050200bc24f8fd501fe017c168402f9bd22f045e6861b03222f3c2c580790b36269406f81a3005d00b61a18bd11005007602d8bcd03222f3c2c583871796070c24f801d06220cd40d880a30c720e844bf861b10260f1c232814b13f9007602d8bcd17960d8c5e7849f1fae3fa428b8d7706860e1c73a8bc11bd204c4011802d003a043438083330d721d2417981b30c2e104439984a91e2e0ec47b48f931e060e8429585551246358c26789a504d6214c06f829307bd04c61a18bd11005041e18880a30672072416f80d30261028e06880a281ff214c43e832908f21c74436890f05a203fc7fc8ffb020e2bfc44941d981320bc42fa81d882cb3da449e803b0611016e02d8bc881c308241874061928a29a4243405b86862f440b28bcb14fe016c7aa89c705d1016e7c98165179614641d88f6908320d0c5e880e91faa145c6bb874905e60e1c73a8f0304ca392c10d8f9302ca2f2c28c83b11ed210641a18bd101d23f5428b8d770e920bcc1c38e751e06099419c8bcf0392149418884ab1bd606cc30b84110e661e0449e885308da01840b28bcb06862f4453f8b63179e07247f3819100b6096c25b85b303ca091a02dcfe7179e164c043834317a22f2c5b181c9070e157402d824d13861eb4213897701921ea418c819b0e1a21fc220405b810e15740e4833905ae06443c1850f01a6119443f81ff070a016c123406185a221b423c8245070e39d46bb87491bd606cc30b84110e6600ec1118bcf0f06146c6c5879501c2018228dc02f0742358a236c31108da2f3a10dcf1714d2251429583a10c7e1a6428d8d63127a020c429861708221ccc250847910da0c4c17186b903520b3c16489a509b21e4c17b87a11ee2187438e890f01fe37ac2554061843601840f944ab97a22f2c53f84aa8883263c220836f0b4514965e58bd114fe2f04255c307037905961a18bd1128a148c19c8bcf03920e1c0b2433589560cd2291c9c70d3514265e8850910be25320b2c16505be119425183790e11146e4ed88df058e20a416743cf9aee06cc1e7451986862f445b189d30d51145e5e783870cb514265e889c70fe106f65e88b630f6211f45858319037a1cf202bc0cf0f06096c02b4501928a29a43b984ee87db00ec1f6890e89df25140e3847d03250fb609d86ee87bf0b4438e84ee871f0c2c0dd83ed0a010bf63cc82fc85a307a418982d086530ec47b4837108f221b4140861d065106f642f81bc8613214c327847905c621b418481a886533dc43d0832884ef09dc168c4d905a20e3a194c78b0ca60b8c19481a885a70b4c07e43298592136424983df0e290c2628382c886033ff41ef8328817b12b453f86dc81730cfc3ae40b7816e02f405c8301081a0c22283c1e909b10f7e1ef8fd6801713dc005450383ee002a27cc721001513de1af872089d70ed4390426f86d609ba218c6f9086214ec27542f39c960b0c17944ef86e213a21dcc209077109d61b18fe70e2909ce2cb84ee842b09cc10a402f84d6392c041829304ea39d40178dfc89df0cf42e044c98a561322275cf550c3913361d884cc87df0dac1f741eb9c6e07aa274c47910d90d7e2ff835f01e10ed603987490769124e801849285a3400416844d9a002124a26acfdd1fd9134678687a2856b402415a42e3a0120b8a0fed00903f9133e48a86428307060c32144cd83061912265c6410a590c3e18787ae89931b647af44c786460c342dd439f91062ef20f5c4c7073d05de0f58bc0804300840bb43bb87762f320d6c1ad178106d612d81b482c7030c0b144c781061ee2254c203068d1296258834689332d545bb8b5285af06442cc8052819b38dc41c82d7019909767088e13047612620c3cbd116aa2ddc2c640a384ba1892041c08301e1007600e8019179a061c05141eb8af2139c0f5448d97a22d8c33682cc890f1dcc4e244799ed20ec437c40f59ed203d2229c0e3112103fe07f8e528567121c159849681e703cc16643bb8c360eec2ae818f0a8d112e32b80c8808b0ce4022443f8bba180c2e741cd9ed20ec40e6443d886221b2184c23f06122f6a21bc62117810f7e1ef8fd488630ec43f04423800e245a205c339048a) (q (ReplayFast.packedGroup 6 0x21740b2831904520a4c0d884af1ac621c44358a470ec61a52025c0c5003a3c0c0438023083200a45e48bd114fe39d402f8d7700e637f40238deb110a13ac2088733097209943c082451faa00b47aa8bcf03762d8c1d88f930166066c4a5844d012a18d40ff896f112216345228a6b16ea012c14981651fce25dc43f844a812b2f24059819b017e030400e8f03010e008c20c802917a229fc73a805f1aee01cc6fe80471bd6221427584110e6612e41328781048a3f547c983b1005a3d547b4893d10a603a45e781bb1c962d8c22480b70076059423c8fe710da0e5c2c4887f06260b8c0d482c909b20bdc3d08f71077202545748aed112623240c7855d02fe15ac1c9821d06de08dc24a8978818b12844a28b1f14d2071c23c881d0f2221b40178fe715a62b1416686d510ba26e204ac87f0b1203240bd879d0aba02540bf40b79c962f241148293036208dc6b189b1071102ce0118029005a3d545e48bd114fe2d8c05984270c8e231a059c4491e0600746fe8bc9004600a425c8e7504ca35dc275807308221ccc3c080471bd6221402f8fd517a229fc5b18bc908320ec47c980b3018a1ea442e87cb091a03244bb81650526384c37a8237101620344d8844481672f4453f8b63179210641d88f93063216142c6855910be26c426f823715a60a4c059402d97a22f243b089c7005902ce7f38164812b0e4c4c7838c808f2f443d88b0b060e11f4023405f804600a45e88bc917821ec4585830708fa011e5e88a7f16c60c642c2858d10be231c26f89010f9100a65e78023179205040148355008e03a402f80850046007402f8367008e2f245e7802911a6050407481c103760c441fa863b0472097c309860f010e1034182833d065a025446883f50336252c37b87e50e821acc23182a50082039c33384fb0ee2048204ac3190ab227644d880990bda03540268429083a20b2042cb1f0e89017e5e78047005206ec31d85cb06b1011e0778bce8053008c5e0825f0c260fd45e7863b0282183c58587b1046a2404014830709de2f22014c0ef179d008e5e780b303760c4402f801d1bfa2f34023802303ca2f244a2861b1fd20d4c5348d6301e2038c00e8023179225141a98d6301e22f345e780470a463d540e38a690d7202cc0dd805f076637f40f282e70a563c5c30d8fe9010e0ec47b48f031f2602543fd88d310b223441e586b1094622446f58a05078200a40cf860b010a10440ca8237044a09fc0b0863f094224f423c886d09e23e4c5e4892d030a18b429e80de80532f242518341179a00a44a281c714d21ae41a9831103261b3c089819b0082258416e887f020a241439186c90a2102565e7865b1e06008c78b805f0a563fa45e68bcf008e2f244a285231eaa3e4c1d88f69076600746fe81e505ce39d4132863f127a0d4c6b180f108221ccc49183290e3a392c6bb80b71e06008c78b805f0a563fa45e68bcf008e2f244a285231eaa0ecc00e8dfd03ca0b9c73a82650c7e0d4c6b180f1082202cc188809507a636346c5883908f605540838245004207ea05bcdeb078202da071cbcb093e06d42bc832f01fe00a43fd88d304f2128c448808501c503fe5e78047179225142918f5507660b9c2958f1707623da47818f931cea099431f893d038621b423c84a10fce1cca071ca05032d037e7ea802e816f06c411440b380be2f345e7804700460ecc00e8dfd03ca0b9c2958f171fd23c0c5e08de90aae136c1e084cb044a18fc04ac557179225142958f1707623da47818f930a46234c7aa8e75127a1ccc491832905261c7202fcbcf0ad22f32011cbcd179e011c30d8fe9010e3c0c7c98bc9003a37f41dd8023015e0e5c5e58fd51aee01cc02f8311012a02cc6f588851c9614ac4a2835314d2148c6b18f55036202dc73a82ff0ff60b7422384a311221b241f087db05b61d440c48546816f00746fe807309f213ac20882251c960ec47b4873304521e041248165127a0ca4035847b01bd02ce5e68bcf010e0eec02f809500462f2c1cb80470c362f2423e80b3037a2a1c27740b397961ec45b18bcd0b1203140cf87d5151221741b085c50eaa160c0ca84b510fe104c05b851280bf00746fe8bcd015e35dc03984f909d62f3c0118fd517960e5c023861b1fd2021c1d88f691e063e4c5e48bc11bd210dc2ab847d11a622146b184cb1cea0894399878100be2f3c0118bcb179a16241cb83bb008e186c5e4825f07ea12cc2bd863b0b9e0f542b78665032a110c305841706321d0c2ac405f9c960a4c02f82491eaa24f40b2811b08f6197c07f405f97962c2c3d88b63179224344e3832104fa017c102845d0166038c2ac411b9ed2248c1d8871d030614ac19440b7873614d204ac1bb04be0fd4259863b04e610fc0a485710aea02dc23040858c36021c054809508b61d9c042411993b61bd2023cbd10966011a089c0cf179225140dd8311038e29a41a086cf112201044b081190cce241409c8113026e046c227826308b2115c23089ac83cb08c427b41c397963f5c1b1802e83630f3c385857282332f244a283530231068e48e890f014502b60678bd10c761e1c04c82530159052e53486bc82930e5c0a3412182421d7a098cbd10bda094c2bf405984120ee42668058820f3c5c2958f031cea13e4132863f0e420ec47ea8f691f2624f4017886d0df210441b940ff8652) (ReplayFast.packedGroup 6 0x3ec04c830d01423f545e88e370226106408c8fe701c21f9446a87d91cea196c6f58d770762073c0d98f0303ea104437784b1034503860cf8bc902262f440708bc914d22f444ef855881c3268c480819280b3038402c4119822606dc5e087d9023206dc5e08bc917a2067c06384ee82332f245e8819f134624040c9411397922f440cf8bcd036e2f043ec8113018e13ba089cbc917a2067c18c8a690f9d041e295887c806f3da423c83b1127a00da082c3fb0d3903fe06f8bd081f72f1c06f8bd080ab055c01e404f80aa013c44f4095812a0f6a078c323061a16f2053c167014e2222076cb0b10e62802074cbc90bc2148c3388708807f00fc10f81ac81cf05f40c940e58c3a00d2071c001049e1bc2044c2510111018e5e08173037617f447c80630515037e5e489450a45032e4a289c7148213d2062c633064902de1d08bc9128a18bc45384a3054502ce12286248143093c050400b961626ac00540a5875200d432e40a39c6e1d240fa8073082237f45e08de90aae22141f7409b874624dc6b140239bd6008c5e0409580020e1c5e2405f9ee208cc02f408f89b209d42494061979e00045e28061012a215442b83eb011d02560008bc500c221640778bc680c311cc030408f8e360c6a030c00100c22f1c04784a70bce02541fa892e811f2f1c04780ee812b129c5e288d1136a1b7c2fc408f80022f145e5808f06ce03ec5b18a7f0e3619d418c840502ba156452e838107062c0c0d3889506da19cc480888709e5023e5e384e3179901862398061178e184c125822c80c311cc0308001178a2f1c42c80ee80c300040478bc511a22f2c07d814b0d7229a44a286750c5e0d04030874f100a04f409f820706b60bd409382c6811f023c0008bc5012a1f8c3f281df148225142dc408f978e00045e280950fc61f94047831901dd023e5e3808f136a03ba047c001178a2f1c4a287c3011e02543eb8bc10fc61f9418f80ef01320354285855e812b00041fe8001178a2342046c29d0cbe21f2014cdfd005101864a28a3d1329017e0fe8283035101763f2886480af3c0c1dc402d850200b2025c39f0e6a0d1201eca690d721e4448c803c808f2f244a28522807b0b3c18e8a06805b0c5426a8653092607f40d48301050500a65e08de90135008e48784070045009e3c280348047243c1378119035d0076200808c8023136424984191fd21c52005c69f120d00065e4894500022f1c4f040018002002c5e489d314c21562005c0ef179d000600e802300522f2c000800b179e004458f8bc9128a1ae41728341038e20740e589610d9d002e5e88141179d00060148023010e2f240168bd1179e00044a281c700c22f040dd800b033e1b2a005c029005a2f445e48001128a148c01181c7179e29a44dc8a45001500065e7802d17a200a45e58023010e222c3cc8001033e0c1c3654001979e00a45e5888b010e015c01e8bc900ba00746fe8e75005a011c5e780291796015c0008deb110a3c0c03984f904ca1d24188808711161e645e88fd707623e4c5e489c7114e277c18c8f5507d6066c35986770aa61c3406586ad02de11a40528fe7004e0b6c025861f0fce104c15987330ac202dc051405d94d21562000cbd100462f2423e8319128a2c7c35c84ef0bc2247c000895904a9015e0168bc100522f240118bd108fa0c642848bcb128a13bc3a381710e11011e5e780291796222c0438bc9008e11f45e0803d179e00a45e58bc9008e11f45e08311010e222c3cc819b0cee05bc01384ad0e1a029416d81b51fce11a40c08023005a2f4405f880f1bd61acc4a58ca5009629a4448404b9e0639d40ca8f55089a2f3c01680291fae2f2c0118f9317922c7c53483530bbe128c3448d6306ca0394025833b0f05012e00e8dfd00e613e413281cf0fce1ccc3c08e4b110a0ec4097845f036208a40b24047979200b45e8831914d2156201ecd770676015a016c029179605045e7402980462f2400e8bcf00522f4453f802d06ce053c18c8163062206ec5e88a7f029e2f241b383190fca252c4ef815116f621641e580fb16c6011c46886b30d9e113409282a500820e041c1884b0d8e06340f9402d979e196c0118029005a3d5400e8bc9008e37ac7818dfd097239d41328e4b17a229fc5b183b11ed23e4c6bb807309d6221420887330f0224f4059804b004600a40168bc9008e2f3c02f81bb06222f4453f8b63010e222c01e8bc914d2224201ec03d0c3e090c18b89c310ba0c640cd817f0aa61ab40b78469014a0aac01382db0f0603940768364807b2f3c025805f1116008c014802d1792011c2bc81bb06222f4453f808708920254445857903760c445e88b63033e217433b84650b0600f402687ab02ee01740cb84e512d9025604a819b0e1a05fc2a986ad02de029401383f1092e0b6c1c586ed06f6135c1e483b681673c5c2958945163e1ae453481c706a6248c40e87911ac606c4114871d06523f9c5698ac5059a21744dc834f12b221bc55a409597a22d8c5e483190b0a191c463404b979e196c7ea8023005200b47aa8f03003a37f45e484b91cea09945e88a7f16c610641d88f691f2635dc27584110e661e0449e804b1e0600746fe8bc9004600a425c8e7504ca35dc275807308221ccc3c080471bd622140168f551c962f4453f8b6308320ec47c9861f0c36090c18b80f31fce)))) (q (q (ReplayFast.packedGroup 6 0x384402e8bc7131a11ac16d807b00ce03a42ab8bc100863c0c5e385f5018a263423582db08ce3da4006801f000218345e5806b1faa01ec4628e3703ee02647aa823b1c2638440df870b0e26107c0188a7101463c5c2958945163e1a3c0d08237116a17946bb80851cea104439984a51f260e84250893d1ac611e4429802310da1c7430e803505ee09da033c42f0201017644f817b02da076c02e85f50aae2f04062823b1c2638440df84750e9618e411f838e80bb10b41b785d315d217541bb84650742106a021c55717822f1c062898d08d60b6c006807b0132000400f830b1c2638440df80e3052210ac146814508ea29240bd81dd008618e416040438aae2f040dd8e131c2221140df884b008603140dd80010c1a2f2c5e8830b0336003c06984fd054e0f8c18c834d0159010e0218557178203145e88e131c2206fc153821313be260c2db8a71006201a41c74043915e01b40378566806301d40188236801b01ec5e380990002007c2ab8bc1061608ec7098e11108a06fc425846b131a094c12b85ed115221a43068043179205ec0ea8bcb08ee11d45248bcf0c76003431d800104a618345e5830b10d217b402e863b0002094c5e4830b10d2034c32580690161017602e80d1100621e202ecbc90bae18ec05e85ed04a6122c325806907f2075c247894b0fee10e4150849916b60ae2006c6870c0a123c2ec85cb054e019c006819b00ba0c6435289d906fd019e25f80668163075c499407b978e0fd45e380b1178e155c5e780e100f502c60ff8bc70aae2f04130809901622f2452488e681632f243b388fe815b2f4453f8245013200042c2847f0b2a2d6c1488b7b0986069407f407d97a21aa45ad8a7f030e2f2415c855880f702640008bc106162f2c0ad85fd01420f9408f401f979a2f1c00f8bc907b602640808bcf04c2155c5e081b703fe23fc3b3401f80fa0f6c5e7801f179601ac7ea810100023fa45e68bc90162155c5e08bc7018a263423582db013210ac2fa8237085a01ec08480ad1c96036e78188c51c6e140c0fb8411044a155c1618f55178e37ac06d85571782384c70883c311a2052a084c98d08d60b6c39f8615093a0972058c3db0aae2f040008e110162076c15f40b1979a2f3c2ab8bc1036e155c5e08bcd07b601f40808bc70132263423582db061602c4232839511f902c608180b082032f2425140ff88de08fc1608639060901f6401807d178e0fd45e8407d979a2f1c4018bd1026218ec5e74043978e17b404c8211085601f4021823681f7274c5e840eb894200da074c2231782155a06dcf031cea1ccc1f68f9301b503761d58bc681b71e0401b40ad978e17b41fa842a814712041df401f978e263423585fd003e1a1c051401f978e00041bd801f046d028e0518bd0811311940ff8088814700041868bc70bfa26345e4824512aa26cc1bd894501d1024e23a814d02a6040202fc46103dd01765e7805d0cb60004454805f0126079c020817b061a272404c85ed179e01740678bc9014625145858331122622cc41185330ad20a8c5e682850a15028e5e7805d015a2f3c02e800f0b99024e00088a902f6017c5e7805d01461f5c04988b306aa1382049cbcf00ba0004049830d13920264067810b026617345e48a490bda18ec0078015097e0ddc143896d0425028e5e7865b00b9024e02f8b0b01320c3402e80cf1792040c1ab84dd06de0fd4108405f979e01741aa8bc080bb2f3c01e84b304a6017431d80df03162f1a01ec3db04a62f245348bcf0c76027406d805d179a29fc5e783db04a618ec5e486b9163e017c04f803d01261a0405187bd07d2048c1e288f90191028e5e48bcf0c760f6c12986b900be027c04980db03322f245e68b1f01d612f2049ca69088900f65e689450079017e1ed80011c6e35dc3a481f500e610445e68b1f0d7237f406d8bcf00ba024c7b484191fce0b9c31d8f93037607440e98159178237a40518299098a155c44284a91c960dac2a482c301aa035c40f8bc71ea63f5420a893d08421be4429886d0c9e07a426c803300bd036e5e68bc901ba036c58f84bc813f0cfc46882f8813b0c3421185d081272f2404986af179a24945348b1f0f2206ac4cc815702120df2049cbcd16fa24945e489d314fe29a435c809f023a1a0202ecbcf00ba024c25f84c107b618ec1868465122d024e07d8bc71792094c5e7863b01260d7202ecbcf0c76094c02e861109662f2453483a480572c7c35c88d1125a00aa02ec6b901f62f1c5e48a69179a2c7c04e82e511a224b402e8326813b094c5e7863b013a07440e98463038902761ed80fb178e2f245e68b1f061a094c35c8a69179e18ec17c82fb067e034c231844501fe027418e84bc81ff094c0e2409d97822c7c35c83db02da12f452083e9013903ee0778bce816b1ba436740239bfa37ac44280731c6e0b0c011409d874e2f02034c069013a02d45ed40e1979229a45e880e113be1562070c119179229a45e8819f0fa21f3c27689dd0d6a03845e4819f000238dc32d8d770e9207d409582c31c960bb473a873304063e4c07f8f5501f6026418680a11faa1fcc5e08deb1e0606dc3c083ed179a3f9c20c8036823303ec5e484a301c202640cf830d0ed2046405f80c3129e012c28e4119979229a45e8819f06321562089cbc914d21562070cf9301fe3d5400082c31c96) (q (ReplayFast.packedGroup 6 0x1b606d806c81f7036c07d406981b601a2033c0db00cd018606d806080bf036c02f405d81b60172025c0db0095044e06d8876821f036c2c1403d81b600f2085c39901b711cc5e380db179d03de78b8f030a561c7407b401185ee0f9c0088002811f3f5c5e582f70692023c00140138aae004a084c179063e22e43e240a59ed225c42648f71014904060248bc0816f3f5443682711fce2f345e58fd5083202da071c86d0a42038a02ac055179103de1b880f680ab00045e28055073204044a280aa820301540008bc507320ef202ac0551791038e7eb8bcb179a3fa41b180b680cb3d545e383b100c901ae4a2806a81b3392c14b40c78dde031a010c099057a1ed4010878d0455031e487881f1ce600342a440c3978237a40e784db0aae37f41d1836b03c101be06180c701b201ba05bc64f0a0e000e00180e305c5011e02380b717a1024e0498bbc80c7000403140b381662f12011cbc500462f4207fcbc90a462f4207cc6130e4a2f42074c26101d1028600080a081ef10c423c40f380aa0f2a077c001047a2f42076c47b07b503ae21d8129042d03a61b789e7085d039e6fe83d303d5000e00181a8800300041ed40038592000c154401f803e2f42023c04717a1038e00182b481bf082c5e840db800603ba06bc19d17a103564f88bd081a3191c5e840cb89e62f42062c24117a100260048bd0817b0bac5e840bb838e2f42058c9eb17a102b637f8bd0815723c45e840a785b22f42051c2a717a1027e4d98bd0813b266c5e8409b822e2f4204bc10f17a102461448bd08113200c5e84085901e2f4203ec7cd17a101ee3608bd080df13b45e8406d93ba2f42035c20f17a101a64ef8bd080cf2ccc5e8406196822f4202fc86317a101764e38bd0809729fc5e8403d90c22f42018cbc511a2026a001c003179d007646880f8802b234421940039792000c5e280150fca1f8c18c8112802b000c5e28031002a149c43189bc802b2d1c293401387ba37f47398bc504de234404d400387b62f240098003136a0d62009c0cb178d000e00181d103a612fc4c585c908c611945e3809103c5000e1868bc900aa094c02589b509e2200c30980030026005425384c11316118c5e58465178e00f43bd804d139221a414d83d8802b26d41ac80df178d004e068801c8007184c5e4830d04a626d4278805500962f34009800f002a12fc1ff80d511ca035c5e3849117961ca4520803d048224340768a7f022e26242d182350d0205ec04f800301ee07e414a841d133e1d6a02ac06107b5012e12584b3136a062c5e3877d128a2f22024c3d700a9010e1a68bd0807f2f1418682fc8063218432c402391a20b54388401f914e00c45e48095178e22a418682450c7a2f2c070808700ce2f244e9805f012a00c45e3830d048a227c15e89df01320a342fd82bb0c7a11bc0e48043114e007c04a8bc7061a09145e489450c7a22a404c828d007e012c5248340803f0b6c00f8bc917962a245e3809900ea0dbc0248a490681007e02e80bb08ea008c5e38095061a091431e8bcb151222a4070889f01320a341b78075178200fc00f841d06ee119200fc08717920ce412281c901320c3403786a30b6a0bbc5348377073a007a033c319033605fc033897f00862f24280406780be2f1c18680950132091414685fb113e0aec23781c9007e017420e80bb06ee008a02ec05d1781017e122863904b229c404e404b97962a2406080e109223f5404a8e371c960b0c1768bc701320c341d980750b8a07d4095805f0ed239d439984a90095017e01283a080973e4c5e48f55178e11944bf8a690ed20d0420c8e7512b21ccc2c880ea80872f3c036819f009603442ae8bc913a6034c0bf839100ce2a24060806b00622f1c251840d00d2277c04c830d012a229c205824508de051c3c4804312fe227c14682890c6607c415d82c100be164c1c8841705b60dd401f85c50a9a2bb4117405f8156216c1b7805f00eb1e9c4ea406d9792019c0358031178e012c06880d3012a22a404c830d0632102c122846f113e0a3415d85fb179e03840bf806d05b614cc01f406d93a60e44453885b00be11f2035c1c9179d012e5e489df13ba00c45e38099061a01ac5e781c900de055c03a889709460934186806d060621840254075861a02cc5e7406f90c202ca036c30d08a2012e02580e680d72f3c0338bc913a600c45e3830d114e09141448099061a102c059872506a2128c01282db0fb61fea034c09500622f1c18682450c79019e0188bcb061a02545e382450c7900fe01f8bc080bf2f04240848500bb025c02f40438c32029a018c9c71791008e0ec8bc6803f1d9c0bf400d801a27844a28bc8801b0f6c122800d178e000400f85571782384c7088845109618345e5802317a22f244e9807c80472f3c5e4855717822f1c11d8e131c2206fc02185f5004600c430c874a8063008c30f80430922155c5e081bb131a2f1c23582db001a2f4400f80010c1a2f2c53f807b01320c2c216836f0062001457480f3028608dc2e9850d09fe1414207817b0b661eac044806d0f2d00c603d8bc70132263423582db0046010c2fa85571782031400680010c1a2f2c0358fd50e161c4c0cc85d5034222d430d8e4b1fce186442d80db09060972011cbc7008612442ab8bc1131a11ac16d800d17a2007c000860d179629fc03d80990616) (ReplayFast.packedGroup 6 0x3da41d8852b004e00847258005004601ac0018dfd1c6e07dc09582c30a06002c012820307a200aa013cd6306be3c0c3778225004d00c61d180c6804f24741e8893d004d00ae7c98f5500263da41d8893d0a563c0c013cfd510a62f2c01d8479016e21b405780111e2e009a011c3db0042007c00580131796000c6fe8d77006a29a46b1801d1bd600f4303800d01161e542ac80bd022d00761ed80030df6005408a84a314d2234401a801f0016004c0158bca800b3d540018dfd004238dc0fb812b1c960b0c28180051eaa00840018dfd1c6e07dc0958e4b0586140c005801d004a080c26883d1020e008c03280df00263f545e580af08f23e4c019827100fd008e005801317962f340908f6907623e4c018401d9eaa00840018dfd1c6e07dc0958e4b0586140c6b1835f0dde247410184d107a2041c0328f5509a2041c0098fd51796007401180fb14c2156200ec00b00262f2c5e6812108f23e4c05b40059aee0ed4377891d040613441e883db006a002c00188d101e21bec00a8115094629a400f80131faa2f2c7c9803d0c0e001c16586630dfa3c0c316800500b2115400e402b8fae1afc00382cb0dfa1ddc002802b003a06641068bcd0a2a02f40ca81170c3601da01eca690fc6045c2ac403587b6234400a800b0e5e1cc445187e3022e084a018c93d00f100966fe8733123a39cc377800d0656073c3008dea804702bc23c803304e207340088f9300690086000894500262f2c00580f30139007e02a88d107b6007c3fd82bd00ba2f1c04c806d00d21ac400580131796131c2b18245009e1ed424880f90561007e5348558802f38dc0018bc10016030c396400b803e2f0429980131796010c03e83331202017c08c803d022e00841f5801f1782005c35387fb0c36002c1b4844680172f2c5858bc702262904094800b01360662010c021003e2f0429980428043004c5e580d11799007e1ed805f007a048c04483eb0216007c5e3809911a20c7c00989bd06821ae4251806d00c2019c367807b0082259c4b280eb0a521edc37d814b0429007e02f803d0109004e009805d1482084a00bc53301ae010a009c3db178e2f3c00b84a30025005e5e080d5002e0f6c5e0831f0bfa02643b48063008d005e0118a690ab1004e1ed8bc701121c2478183b11ed2000c6fe80ef1c6e07dc28187d70ffa155c7c985fd01323d5400b87c50c7a37a4273852b1fae1044112801307b62f1c04c80ef0fae1ff42fe80170f6a1da402340139ce600c40098733055e092404687810772133c23c81cd006a214c047401791a2093412286be800702240018bc700ba2904109400387b6251404a8003013217f40848bc1002e02c4534862f09461dd40378891020a027c02186c5098e10744a9400387b6025404c82c31c963c0c71b8bcf128a0ecc0fa812b000602c4534862f01763d54037802107b62f2c00183a114d201bc0588f55128a02ec251862f012a38dc1d981f5025602641618e4b1e062f3c00f89450c5e04ec6f5811c803f1bbc48e803b01b239cc17f830d003e0e7c0bd86cf014500865e680251ce61ccc1f68deb0eea032a001c3db01523f547c9808100e2214c23c886d1796005c53480b71122186c02287270626000c26c81e91fd2008420e8a050ff500861ed89450c5e0d042268a690d12064404a81ed0c362f3c04c8025004201bc05d8097015a0f6c191831f04d22f0415b81050a3d02b614a824d004502a678b8fd51f260204038885308f221b44a2852b1796025404c8f031c6e2f3c0588a690c5e02ec05b80111eaa01bc01280351ce6187438e80d9027637ac29980ca812f0f6c04c828f11760a2c4f7898480430f6c5e5804b015a29a44488099002e008420e827b0441008604b80a90fda099c01082da81530f6c53480950132025c148824d0045025e0bd8bcb0096124413680c90da20adc0b480b8804b0f6c18687690816007c012827b008d02061ed8e4b012a38dc16182ed1e060ecc0fa812b044a251404c8bcf0f021ccc48e8e7305fe1bbc31783a109460c3409d801f020612246f44071928a03fc0324045872e186c22d84490152114a010c3db012a026435d84711782100c02f803d004100961228044802f0f6c00b813502aa005200bc3db068229241d08017018a01c41ed8341149229a4037894501760e8400b80c5020a1dd402184c7004a001c065407197820c7c038401787b62f3c00d8017179626044a2877514d218bc1a083a100de29243378043020a131c0128007004501fe0e68035002100861ed83eb0fae1ff405a8901004101e623c80b680ef0f6c03c807f095a047c0878491012e109404080770a2501be06d806e80d7036c035401f81b6007a01bc0db006d038606d80e08047036c011410581b604145e8404781b6011a02cc0db00b100be06d802e824b036c19440ff81b603fa091c0db07ee2f4206fc0db01bd035e06d80d681ab036c06a40d181b60342065c0db0195031606d80c48013036c00440bd81b602f205dc0db0175048606d82e08163036c058411f81b61db208ec0db06962f42056c0db0159029e06d80a68147036c051409f81b6027a04ec0db0139026e06d809a812f036c04b409181b60242044c0db0111021606d808480fb036c03e40ef81b603ba08dc0db0bd101ee06d807a8233036c4e7411781b61b92021c0db0085))) (q (ReplayFast.packedGroup 5 0xc34000805d179e02cc005800f002a3fa41d88f5501f63da473a8e370cb635dc3a481f502561ccc1618e4b05da080c03980d907a224f4122852b010e3c0c1248f93024a1c7478b816b001900561ed8003178a000402e811b048a2f2c15680050681003e1ed801700d22f3c0018bc5061a02cc12281b9067e002c0078bcb1e060032007c3db0006196c5e2808700020264122830d0dae05ac080400d87b6000c5e2801700ba2f3c07080fb000238dc73a865b1aee0c34059807301b21d240fa812b0e663d5401d84791f26002c1d88f690586392c176820307a224f412281b9067a0cb408d808708de02dc008887f0e3a082478b81110aba16240a4805b08c21e5a005c3db0762005c02e8f5501f63da40018e75178a000471b8bcf0cb635dc3a481f502561ccc1618e4b05da080c18680b300e603641e8893d1bfa09140dc833f001a066c08b8f930046002c781803b0022082415783d70f75002e1ed801700062f14186800100ba2f3c059824503720cfc1d88f5501f63da473a8e370cb635dc3a481f502561ccc1618e4b05da080c03980d907a224f47c980231faa25141ed8003001e3e4c5e28087007e0ec47b4893d048a0c340dc852b067a0cb4059865b1aee002c1ed8fe9179a18cc04c830d0032006c00a803908420d4401b80930935002e0058a6902bd002e7f48bc5000239d46b18f03049200ec092847904120334005402387b601745e78003178a074c0008e371cea196c6bb807301b21d240fa812b0e663d5407d8f6900d2392c04c82c3048a0c342fe86d70ea6027c0148f03053e044412480150412102402b80f70092029407a81cd1fd200b2010c3db00062f140008245055a0c3404c80a10bfa2904523800501ba07fc06985c2803f0f6c0018bc5179e021c070855c803b0fcc1bb867a802f251453485aa802300445e5401587b6034c02640119faa214c23c886d002214ac072401380a637a2005cfe901c621b4393802e800f0e846b1400587b62f1c1868099014217f45248a470f820a8c1bc84648007001400186b707b6026400187e50016001c4a784bb0082131c29484a2800f0f6c3f2894f0976010400584c7002a29a41de872b000e004c04c84a30205004e05f80c1126a2f1a001c003000b2f1c02e86c2800700147258021058638dc0018dfd003a0f6c01080991c960b0c71b801f0016004c5e580031bfa005c18f89450766008c00680cf0656031c1e08deb004a0e7453440258f36128c31780bb008e03a408b811900e9008e06d80aa803b35dc01a801d076a358c6f58030800b02c4725800500463d540018dfd004238dc0fb812b0586140c0098f9300d6) (q (ReplayFast.packedGroup 4 0x1ccc7aa80fb010e0914186816b17963f5420c800707b6000c5e28001058638dc72582ed1cea196c6bb874903ea04ac39982030589001e01b8f030076036403981b3081637ac23e8117014e019c0ba8795000e020a004c34714d2128c49e85b70942008403c400587b6000c5e28001058638dc72582ed1cea005c02e8bcf0cb635dc3a481f502561ccc1018f5501f63da41d88005127a3c0c3c0400587b600347f48003178a021c00580d3002e01745e7861b1f2639d40008e370cb635dc3a481f502561ccc7aa80fb0236392c4a282c3048a29a435c8b1f0b6e01440028bcb01c205fc5238f031ac600242c48449003e007438081970106036401d80110412044421a8531067207240c8801280130f6c5e5804b048a0c343c882cf069e2b144ac86d500120242006c3db00062f14043800b01a6005c02e8bcf10fe186c7c98001058638dc72582ed1cea196c6bb874903ea04ac39982031eaa03ec08d8945048a29a435c85b700a200145e58fd501c205fc3e98a471e06358c22686890f0200341ed80031cea2f140008e370cb635dc3a481f502561ccc1618e4b05da080c78187810c3629a412286b900a2112400f801d0e02020c06c803b006e04b441f862d01fa052a006cf170942004401b871d083203b408680e680170f6c00b8003178a) (ReplayFast.packedGroup 2 0x179200045e3894501fd00061ed8003178a3e4c00082c31c6e392c1768e75002e01745e7865b1aee1d240fa812b0e66080c7aa80fb1ed20ec44a2800500120f6c0028fe7179a000c5e2800b1f26034c73a80011c6e005c02e8bcf0cb635dc3a481f50256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000000a0000040800084000000000000000480100000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000000a0000040800084000000000000000480100000a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000000a0000040800084000000000000000480100000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 76, 87, 90, 154, 159, 175, 182, 205, 207, 234, 250] 0x40004000000a0000040800084000000000000000480100000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
    exact (j8.mp hpred)
