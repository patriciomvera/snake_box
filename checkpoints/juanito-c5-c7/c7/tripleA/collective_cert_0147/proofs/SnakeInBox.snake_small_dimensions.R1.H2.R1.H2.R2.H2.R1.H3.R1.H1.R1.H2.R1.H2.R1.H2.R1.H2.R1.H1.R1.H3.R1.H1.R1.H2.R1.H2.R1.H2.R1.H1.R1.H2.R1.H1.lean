import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10a20c02803)) (.fork (leaf 0x340580a012223044010) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x107145) (leaf 0xf55e33c4)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xcb58f240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11fe38270)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11a804)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x109e0c264)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdf5b724c)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x136e6627e)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ae27c4c897) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xfedf625e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd65a5246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x12be50278)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x11d80a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xda19431825) (leaf 0x113e2043e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x15222443885) (leaf 0x14ce9228a)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 19 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 7 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 38 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x420740c815)) (.fork (leaf 0x13a2644a885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba13425845) (leaf 0x12e82c)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd1d9c336)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x126645274)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xb8d6a2d2)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x10de14426)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x141e7c284)) (leaf 0x1141f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x2023fc608bf)) (.fork (leaf 0x1422644a819) (leaf 0x2b7))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x105603404)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xdadae24a)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x130e5a27a)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc3d802fe)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x119e2c26e)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xf0dda256)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x19626c4788b) (leaf 0x1576a7290)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 2 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 41 5 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 12 2 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 36 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 30 2 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 69 [71, 77, 101] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1322240c809)) (.fork (leaf 0x1a626c49883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf7de825a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xced96242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12363f272)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xb65652c8)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10be10266)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12781e)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1fe1fc3d86f) (leaf 0x13b66f280)) (leaf 0x2023c476871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1d232454889)) (.fork (leaf 0x1422644b895) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1025fd260)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd8daa248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12de544a6)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc157b2f4)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11662526c)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xeddd4254)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x1478de)) (leaf 0x2023c4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 1 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 63 [61, 55, 127] (by decide)),(inc h 39 6 (by decide))⟩,(up h 120 [118, 128, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1c628c31823)) (.fork (leaf 0x1aa2d44e895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xfbdf03de)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xd45a1246)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12964b276)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbb56f2dc)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11161b268)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe75c738c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x144858)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x119882)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc216424819) (leaf 0x10760740c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x133e6027c)) (leaf 0x3d83f0780ed1d43906606c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc7d8830e)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11d633270)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xf35df258)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x15e6b5294)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 21 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 3 2 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩,(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 31 2 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x9a11406805)) (.fork (leaf 0x1a62cc4a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12d8aa)) (leaf 0x1b2324638c5))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xccd92242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12163b272)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xb45612c0)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10ae0e264)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x140850)) (leaf 0x1fe3bc5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e2644b817) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x130830)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xd7da8248)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x12ce524a2)) (leaf 0x3d03e0780e91cc39064068)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xbf57723a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x114e22442)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xec5d1254)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x19226444885) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 1 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 35 5 (by decide))⟩,(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x16e25c1b817)) (.fork (leaf 0x1aa2d44c895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfadee3da)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x128649276)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x11c808)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x10f617268)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe5dc4386)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1438d6)) (leaf 0x1fe3dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x2023c4708d1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x106605408)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdbdb035e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13e84c)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xc5d84306)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x11be3026e)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf1ddc256)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x15aeae55a)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 5 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 30 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a2644a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf8dea25a)) (leaf 0x1a232444849))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd0599244)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x124e42274)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb7567236)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10ce12422)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x13ee764ea)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1c23745089d)) (.fork (leaf 0x1422644b819) (leaf 0x158880))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x131832)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xd9dac248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12fe5827a)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xc257d23c)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11862926c)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b8a6)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x1546a128e)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 9 2 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(prev h 40 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 5 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xf21a42c849)) (.fork (leaf 0x13e2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12f82e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xd55a3246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12a64d276)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x112e1e26a)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1298a2)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x149e8c288)) (leaf 0x2023fc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb1d5c2b6)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x108e0a264)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12689c)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x134e6227c)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xc958b240)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x11e635468)) (leaf 0x2023846e861))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xf45e13c0)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x161ebc296)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 34 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 37 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 7 2 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 31 4 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 19 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x9211404805)) (.fork (leaf 0x1a626c4a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf5de43c6)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x121812)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x139842)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb3d60234)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x10a60d264)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdfdb824c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x137e6827e)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ae2644b887) (leaf 0x1558fa))) (.fork (.fork (leaf 0x104151) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x124898)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12c6514a0)) (leaf 0x1d2394648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xbe57523a)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x114621440)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x14685c)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 19 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 1 1 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 38 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 35 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 4 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2744c895) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfa5ed25c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd259d338)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x13b846)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb9d6c2d6)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10e615428)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe55c3250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x142e7e284)) (leaf 0x1fe3dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1c2364688c9)) (.fork (leaf 0x14226444819) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x105e04406)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdb5af35c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13165b27a)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc4581300)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf15db256)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x157ea8290)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 21 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 2 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 12 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 36 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12223c0880f)) (.fork (leaf 0x1a62cc49883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf85e925a)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x122814)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x13a8c4)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x11b806)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x10c611420)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xe1dbc24e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x13be704de)) (leaf 0x2023c4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1da3345688d)) (.fork (leaf 0x1b22644b895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1035ff260)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xd95ab248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d8ca)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11e88c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11762726c)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xeedd63aa)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x15226444809) (leaf 0x153ea028e)) (leaf 0x112201))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 26 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(prev h 39 7 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩,(bitC h 63 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xe21a418829)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfc5f13e0)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd4da2246)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x129e4c276)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xbbd702de)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13583a)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe7dc838e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x148e8a288)) (leaf 0x2023fc7d87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb0d5a2b2)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xf216424819) (leaf 0x1328b4)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdd5b3364)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x10317b) (leaf 0x13466127c)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x120810)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x11de34466)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xf3de03be)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x14b866)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 31 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 19 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x11e21c07807)) (.fork (leaf 0x1a625c49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf75e725a)) (leaf 0x1d2344648c7))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xcdd94242)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x12263d272)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb55632c4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x133836)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x13a66d280)) (leaf 0x1e23bc76871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d638c35863)) (.fork (leaf 0x16e27c4b817) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1015fb260)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xd85a9248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x104177) (leaf 0x12d6534a4)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xc057923a)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x115623444)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xecdd23a2)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15222442809) (leaf 0x150e9a28c)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 32 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 1 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 39 4 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 23 2 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(prev h 35 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 4 5 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 17 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2744a885) (leaf 0x152874))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfb5ef3dc)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x128e4a276)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xbad6e238)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x110619268)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe6dc6250)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x113183) (leaf 0x145e84286)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x2023fc708df)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x106e0640a)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13365f27c)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc6d8630a)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x138840)) (leaf 0x2023846f8dd))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf25dd3b8)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14a864)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 3 1 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(bitC h 0 1 3 (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 37 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x3205c0a813)) (.fork (leaf 0x13a25449885) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf95eb25a)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd159b244)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x125643274)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb8569236)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10d613424)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x142854)) (leaf 0x3e83f07c0f51e43906a074))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1422644a889) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x104e02262)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x12581a)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13065927a)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xc357f2fc)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13783e)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xf05d9256)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x148860)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 20 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xe21b42884d)) (.fork (leaf 0x16e2644b893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfddf425e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd5da4246)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13c848)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xbd5732e4)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11361f43c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe95cb252)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1458da)) (leaf 0x1fe3ec7b87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb2d5e2ba)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10960b264)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xdedb624c)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x13f84e)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xca58d240)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11f637270)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xf4de23c2)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14c868)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 22 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 7 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 19 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3205404805)) (.fork (leaf 0x1a625c4a893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf5de4258)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xcbd90240)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x11fe3846e)) (leaf 0x20238450861)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x11a884)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x109e0c416)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x13766727e)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16e2644b887) (leaf 0x15587a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xd65a5348)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12c651278)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x11d88a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11462126a)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x15226444887) (leaf 0x14d69328a)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 31 7 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 38 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1322540c815)) (.fork (leaf 0x16a2744c895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12e8ac)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd259d244)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x126e46274)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb956b2d4)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x10e615266)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14267d284)) (leaf 0x1181f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1a2334648c5)) (.fork (leaf 0x1b22644a889) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x105e04262)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xdb5af24a)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x130e5a4b2)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc458123c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11a62d26e)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf0dda3b2)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x1576a754c)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 9 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 2 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 36 6 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11e22c0780b)) (.fork (leaf 0x1a62cc4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf7de83ce)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xcf597242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x13a844)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb6d662ca)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10c611266)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12789e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x13be70280)) (leaf 0x1e23b468871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13225c4a889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x102dfe260)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xd8daa352)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13d84a)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11e80c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x116e2626c)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xee5d5254)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x15369f28e)) (leaf 0x4004047f0fc1f03c060080))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 20 4 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 1 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 39 7 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 46 5 (by decide))⟩,(low h 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x15229c14827)) (.fork (leaf 0x1aa2d44a885) (leaf 0x153876))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xfc5f125c)) (leaf 0x1151cb))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd45a1340)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12964b494)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xbbd70238)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x111e1c268)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe7dc8250)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1448d8)) (leaf 0x2023fc7d8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb0559232)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x132834)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xdd5b324a)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x133e604be)) (leaf 0x1161ed)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc8589310)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x11de34270)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xf3de0258)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x15eeb6294)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 21 6 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 10 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 34 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 3 3 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 37 5 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 19 3 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x6a0940a805)) (.fork (leaf 0x1a626c4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb214424845) (leaf 0xf6de625a)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xcd593242)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x121e3c272)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xb4d622c2)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe05b9370)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x1408d0)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e25c49817) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1308b0)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xd7da834e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12d653278)) (leaf 0x1131e9)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xbfd7823a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11562326a)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xecdd2254)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x15069928c)) (leaf 0x2023fc788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(inc h 20 2 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 1 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 39 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 4 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14226410819)) (.fork (leaf 0x16a2744a885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfb5ef25c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x123816)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x128649490)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x11c888)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x10fe18268)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe65c5250)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3043085109211421842083) (leaf 0x145683286)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c237c6e8db)) (.fork (leaf 0x17627c4e89b) (leaf 0x63e))) (.fork (.fork (leaf 0xb215424819) (leaf 0x106e06262)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdc5b124a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13e8cc)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xc6585308)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x11c63126e)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf1ddc3b6)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x15b6af55c)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(prev h 34 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 42 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x19e23c2780f)) (.fork (leaf 0x16a2644a893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd0d9a244)) (leaf 0x1161ab)) (.fork (.fork (leaf 0x108a0f) (leaf 0x124e42482)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xb7d68236)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x13f6774ec)) (leaf 0x3e83f07a8f21c83505a074))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x202384608a1)) (.fork (leaf 0x13225c44819) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1318b2)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd9dac356)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12fe584ae)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xc2d7e23c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x118e2a26c)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xefdd8256)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1546a1540)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 33 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(prev h 40 7 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 11 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 36 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 18 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a32c2684b)) (.fork (leaf 0x13225c49887) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd55a3344)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12a64d498)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbcd722e2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11361f26a)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe8dca252)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x14585a)) (leaf 0x2023fc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb255d2b8)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x108e0a412)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xde5b524c)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x134e624c2)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11ee36270)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xf4de2258)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1626bd296)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 25 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 50 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x11221404805)) (.fork (leaf 0x1a625449883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb212423845) (leaf 0x12d82a)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x121892)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x120e3a272)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb4561234)) (leaf 0x11519b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x13866927e)) (leaf 0x1fe3bc6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1005f925e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xd75a7248)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12ce52278)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbed7623a)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x114e2226a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1468dc)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 32 2 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 38 7 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 4 2 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x13225c0c817)) (.fork (leaf 0x16a2644a885) (leaf 0x151872))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfadee25c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd2d9e244)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xba56d2d8)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x134838)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x143856)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c2374688cd)) (.fork (leaf 0x1b22844c819) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x106605262)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b4b4)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xc4d82302)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x11b62f26e)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xf15db3b4)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x157ea854e)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 2 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 36 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 47 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x13e23c0f80f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf85e93d0)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x122894)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x124641274)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x11b886)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10ce12266)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xe25bd24e)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x13e6754e8)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1422744c895)) (.fork (leaf 0x1422644b889) (leaf 0x18c711620))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd95ab354)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12f65727a)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc1d7c23c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x117e2826c)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12b826)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x153ea053e)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 20 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 33 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(prev h 40 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 36 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x19231c24847)) (.fork (leaf 0x117195) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfcdf225c)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xd4da2342)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x129e4c496)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xbc571238)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1358ba)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x129822)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x14968b288)) (leaf 0x2023fc7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb155b2b4)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x108609264)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12681c)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x104a07) (leaf 0x1346614c0)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x120890)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e635270)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xf45e1258)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x14b8e6)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 10 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 34 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 3 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xb21240c809)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf75e73cc)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xce595242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x122e3e272)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb5d642c6)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1338b6)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe0dba372)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x13ae6e280)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13a25446885)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x101dfc260)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd85a9350)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x12de54278)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc0d7a2f2)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13683c)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xed5d3254)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x15226448889) (leaf 0x14785e)) (leaf 0x2023fc708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 20 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 32 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 1 5 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 39 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1422741081d)) (.fork (leaf 0x13a25442815) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfbdf025c)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd3da0246)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x128e4a492)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbb56f238)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x110e1a268)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe75c7250)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x146685286)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x119802)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x107607262)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdcdb224a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13365f4bc)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc758730c)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1388c0)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x12c828)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14a8e4)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 10 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(prev h 34 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 3 2 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1a624c29813)) (.fork (leaf 0x16a2744a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xf95eb3d4)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd1d9c244)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x125e44274)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb85692d0)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10de14266)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1428d4)) (leaf 0x1111f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1b22844c895) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x105603262)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x12589a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1306594b0)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc3d8023c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1378be)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xf05d93b0)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x156ea6290)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 2 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩,(bitC h 57 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 36 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16e27c4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe218428849) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xd5da4346)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13c8c8)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xbdd742e6)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xd219431825) (leaf 0x113e2026a)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x14c69128a)) (leaf 0x1fe3dc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb355f2bc)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10960b414)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xdedb636a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x13f8ce)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xcad8e240)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x11f63746c)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xf55e3258)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x1622844888f) (leaf 0x14c8e8)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 13 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 31 6 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 72 [71, 80, 88] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x268c4d088d311aa038c24587d89c0b3824702899e9c1326446e689929c0b38146ff8e03131a263c4bb89791c12247c49f8c6f12de382e4ae882d12bd31be63789549c1325e44bb8915104a245a701cdff1c0624926ffcdff1bea243a6ffcdff18e223fa6ffcdfb1bfe23ba702cdf71c0937ee6fb8dfb11b937de6fb8df9119137de6fb8e071be622cc45a88a91156226c4438881100e220a702ce051bf637fc7018df518e225d4637895512e6257c4ae88dd11de23fc4878925127e247c4908915122e243447e88ed11b6234c46a80e5091a1f62637ce031bee37e46fd8dff18e237d46fe8c6f1c02248c459893d1192255c46e893911de247c47f890e9c07380c6fa89109c07380c63889009c0737fc70188f09bff37ec6ff88e09bf737ec6fc88ca9bf737dc6fd88b89bef381c6fb889c9c0f22546e388969c0338044a24e059c0a37d46388e031bfe37e46fd895912b625146fe893d18de248c488890111e2238446588b71c0322a440888aa98df251448a8823122d37f64a2892b104e24b2702ce051bfe380c6fa8c711bf237dc4a08943125624b46fe88cb11c223c448089111246249448a890f11fe23bc46e88c918de227445980af115131be44a8c6f112d37f66fd8df7116e22e4455889d19e2225a702ce051bea31c47018dff1bf237ec6fb8df3124e24a448a8911120223c446f88e111a6232c45b88b91152227c0118881110d37fe6fc8dff119937e64608dc9118538166fa8e05122537d64828dd3120d38166388e05120531c647a8dcb11ed38167018e0511e5380e7018dff11c6239446988cd118231c44614e059c0a380c4734e059c0a37d44684e059c0a37e445f4e059c0a37f44534e059c0a38044494e0598d2319c43f4e039bea37fc4674df59bf237d445e4df99bfa37e44524dfd9c0237f44484e0198ce319443e4dff9bea37ec45d4df59bf237d44514df99bfa37e44474dfd98ca318c43d4dfb9bea37dc4504df59bf237d44464df998c6318443c4df79bea37cc4454df598c2317c43b4df398be317443a4def9bde30aa6f8cc291bdf1fb46134de39bc62c426f6cde3161d37ae6f18b0c9bd3378c5854de79bc62c226f2cb071bc71f945824de1801221340054ddf8012212c0054ddd801221240054ddb800a21140034dd9800a210c0034dd7800a21040034dd5801220c40054dd3800a207c0034dd18002206c0014dcf800220640014dcd8002205c0014dcb800220540014dc98002204c0014dc7800220340014dc58fde1f9c3ff4dc38fda1f943fe4dc18fce1fbc3fd4dbf8fca1fb43fc4dbd8eba002a6ddc75b001536e63ac800a9b6f1d5c0054db58eaa002a6d9c753001536c63a8800a9b5f1d3c0054dad8e9a002a6d5c737001536a639a800a9b4f1ccc0054da58e62002a6d1c72f00153686396800a9b3f1cac0054d9d8e52002a6cdc72500153666391800a9b2f1c840054d958e3e002a6c9c71d00153646005871b0011363e00587190011363600587170011362e00587150011362600587130011361e00587110011361635c80069b071adc0034d818d6a001a6bfc6b3000d35f635880069af71abc0034d798d5a001a6bbc6ab000d35d634c80069ae71a5c0034d718d2a001a6b7c693000d35b634880069ad71a3c0034d698d1a001a6b3c68b000d359634480069ac71a140034d618d06001a6afc681000d357633f80069ab719f40034d59800e19ec0024d57800e19e40024d55800e19dc0024d53800e19d40024d51800e19cc0024d4f800e19c40024d4d8caa000a6a5c6530005352632880029a8f193c0014d458c9a000a6a1c64b0005350632480029a7f14dc0014d3d8a6a000a69dc533000534e629880029a6f14bc0014d3589ae002a699c4d5001534c6269800a9a5f12dc0014d2d896a000a695c4b3000534a625880029a4f12bc0014d25895a000a691c4ab0005348620a80069a3f104c0034d1d8822001a68dc40f000d346620680069a2f102c0034d158812001a689c407000d344620280069a1f100c0034d0d87fe000a685c3fd000534261f180029a0f0f840014d0587be000a681c3dd000534061ed800299ff0f640014cfd877e000a67dc3bd000533e61dd800299ef0ee40014cf5876e000a679c3b5000533c61d9800299df0bd40044ced85e60022675c2f1001133a6177800899cf0bb40044ce585a20022671c2cf00113386166800899bf0b2c0044cdd8592002266dc2c700113366162800899af0b040044cd5857e0022669c2bd0011334600482bb0015333e00482b90015333600482b70015332e00482b50015332600482b30015331e1458004998b0a240024cc3850e0012660c285000932fe1418004997b0a040024cbb84fe001265cc27d000932de12d8004996b09640024cb384ae0012658c255000932be1298004995b09440024cab849a0012654c0050496001a653c0050492001a652c005048e001a651c235000132861198000993f08c40004c9d82b6000264dc1590001326608d8008992f04640044c95822e0022649c115001132460898008991f04440044c8d821e0022645c10d001132260858008990f03e40004c8580de0012641c06d00093206035800498ff01a40024c7d80ce001263dc065000931e6031800498ef01840024c7580be0002639c05d000131c6027800098df00d40004c6d8066) (ReplayFast.packedGroup 6 0x1fca7dcc7b106da1f827dbc3490fe13ed607a87d89f6707bc3f44fb1898e1f627d7c0c31006031a7d6c1a30fbd3eae1a987f09f531f7c63c8c7703453e9e29187da9f4b06f43f04fa39c1e01647a287ea9f4319843f54f9f878e13ea7cec29906f53e6e0f782289f331fcc0e783411d1d3e5e350869d1b813e563ec84a5109e128a7c9c0ed0fb13e4604180731b7d3e3e6c78d87062a3dec3f94f8d8fbe152c2e085889f171f8c05981e89f131f8c0ae81ea9f0f083c3f44f858fb2129442984a89f071f6c3ec8f6f0fee128468285249f031ddc3ba8dc49eff1c1438386c30daa37027bec1a10fbd3dee3c087851b893de6147836b1dd53dde2dd84e10b193dd623584730fed3dce0e481ea9ee31f6477c8dc108de129275cc4dd1d713dbe1f283eb0fed3db6333866b06613dae3f187d10a8617627b4c4cb098e07a27b3c70510da1c327b2ce19010e15ba7b1c1630a76078a7b0c7d707e63d7e2f383ae9ebb0d8c7adc381107e0dfa7acc1c903d13d5e11c83309eab1f7c0ed8f369ea71f7c3f0854b1d7614442cf4f518fe616942da87e106c632b41c18cab1b7d3d3e181828f1e753d360eb81c91df63d2e2a587e09e9310ac2b34f479dfa0cda7a2c7db0ece150c2914f438cb21b4c3864ebb8fbe3aec2c44f418fb61d8428885249e7f0a3c7844f3d885615ba79dc36107053ce613c87e89e6f067c3ef4f3589c214e42804f338fae202401687d69c7b1fac3f485e91c793ca67948baa9e4f3c9c5fc4f319e522eb2797cf29175d3cb67938bfa9e571f6435f847709453ca65d38dd917513c9e5fa8ddf17ed3c963ef81cf033d3c8e1b5837e9e433be46e0854f0add3c7e3ed82ff060a370c2928ddf1d9714447654f118fbe073c7884f1d839e1f7c0e781c903ae1f842a585869db73b6c5df4f1b9db62f0278ccedb17853c5e5e782a717a13c5660a8315182d3c4e2d285ab0b5a1f7c3f98f118682067a787c295049d3c360c087dc9e171f6424f84a31ac634446e04f0986c20df2783c28d06c20e0a782c7d91df2370423784a09e0737741614f018fb211ec36084a29dff331c6df4efd861e0c2c6e14efb8b3a1f8277cc41f0862370277bc1a70fbd3bd636482a10fd53bce6eb824e9de31f6c291852b1b663b2a777c1810fb93bb610887e89dd70c0c1be4ee988f2037c3f04ee7867220d419a4ee58fb6148c2958db30ed63712771c26b04c236fa770c5a50bb93b7e133825d1b7d32b63f98cad195e0e8271dc7e10fbe156c71d4edd89d604ec3ef4edb9776376c5de4ed9899e176276bc2e105853b563f1810703c53b4e18182289da31b646e04ecf8d821b1c6e04ecd8f8a1fca765c5091b893b262a5856c9d8f015c02987f49d8b338c6e14ec3808a0f343eb4ec1866e20f41994ebf9ade343e6878dc09d7b1b346e04ebb9d1a3ae62748dc49d6f02043ec4eb58896161a759c1c30fbd3ac628585151b893abe3f1815f020e078a756c6cd0d7e1c2a755c2a3053e1c14754c65f0fd53a9e04081809d4b0b9c1748ea387a613ea750c2a106f53a7e14c82970fb23a761fc87ea9d3709cc13d87069d330d943d887f29d2f0e8c3f94e959bbe370a749c7db0a2614a2748c1850fb93a3e1d087f29d1b1f7c26e854d0b113a2e3b487da9d131f8c07f85d89d0f04040818e858bb21f8a741c7e302be07aa740cc5b18d531be6378b869cff31bc5c24e7d98de2e0a73dcc6f1701373e6e78a469cf3373c5224e779b9e290a73acdcf148139ce6e78a3e9ce3373c51e4e059c0a2752706ce0d138539be70689c09cdb38344df4e6b9c1a26f2734ce0d13753826704899c9ccf38244cd4e659c122662731ce09132d398670489949c07380c4c54e5f9c0626226ffcdff12d939766ff896a9bf737ec49b4e5b9bf624d270dce1b1235396670d89189beb37d44854e579bea2422638cc7111f5395663888f89bef37dc4754e159c2a2362729ce1511ad37e66fc88c69ca337e44624e079c0e226a727ce07113137ce6f988889c9b37cc4434e4b98ba21ca724c7ef0f39391e3f7879a9c8b1f9c3184e438fce0eaa720c7ed06e538fe3f6834a9c7b1f940ff4e3b8fda05f26aecd5d0d7a370271cc7050e0e35744358dc09c6f06243ee4e358bba1f8a719c0310fad38be2a58e2f1c630d043ef4e2f8a96155c716c1a50fbd38ae2b387dc9c53136c2718dc49c4f07a43f14e258fce1f5c3f581fd0be5388e26f84f11b8938863f486610cde1fac70fc1ef041d387618683111b8531be5be8dd116fd373e51c8dcf1475380e6ff89711c0631ba70bc0a5014e1f7c6df844f1bae37026ffcdfb1bfe385a701cdff1c0624fa6fdce1b1bf624726ffcdfb1bfe248270dc915122e386604287d9085e022c3eb4e17927625444a98dfd126937ee6fd8df5121937ee6fd8c7111f937ee6fb8dfb11d937de70a8df711b5385646988d51c1f383c3ec83fb0fb5383e02d87d707ee1f6a702ce0d1c0a2712706c9b71baa26e2702ce051c0637fc4d989a11c2638344aa893d127e24ac48f80ad122938367048e051bee37ec6388dff1bea26cc70989b5133a38444c4896f1c1a236c4768e0f11fa24344904e139346268441589449c23268c4d08977105e25e2707cdf71bf631c46fa89a3134225bc4b8895d12be254449d8e0d11b623b447e890d123a245448b80e109121f62706c95f12ba)) (q (ReplayFast.packedGroup 6 0x456630f87e8a2af0e7c3f95155874a1fca8a9c6450fd5454631287e8a29f3774393514d83061f728a5c1e50fc545260f587e2a28f0d6c3f8514586aa1fc28a1c3590fe145060f187e2a27f07a43f1513d8a561f6a89dc4a30fb144e624f87d8a26f129c3ec513587621f5a899c0f10fb144c62b487dca25f159c3ee512d81e61f62895c22b0fd544a66eb824ea24f00bc3eb512580521f5a6e5cdcb0801448e31187e8a24318743f4511f8c421fa287dc61b0fd136de6db90faa23b05ac2ad87dea2371f846988d330b3d446666a8dc2a22f0a5c1c24fcd8fb20a7c7e6511584760cc2889c63b0fd54446043910f8086030274cc6670f2d3ee67dc8e990fc144363a2873f1b89442e76183cb1fa61f5a884c7e90f32366c6e085f70c3d441e04c80a31b7d44166eb8686a2071fa413a82390086387a660ccb919823fda880c7f10fe60d0474b832306b143fe3bc877b0fed43f63f88341213543ee6d390849f6f3ae428050a9a1523eda87cc7dd084638aa703ce07116143de70388aea0d341a452650f5a0d2293a879d06914a143c65538aaaa1df2a9c55650ed954e2aa2875cacf15a543a65678ad4a1cf2b3c5685067a0ce2b8a872d06715c9438e8338ae0a0cb41945d05063a0c62f22830d06117e1417e82f8c00a0bb417460450e1985a30ba81cd039186d416e82d8c46a1bf41a452950dda0d2295286dcaa7155d43665538ab0a1af2a9c55950d5959e2b5a869cacf15b143465678adaa19f419c57350cda0ce2ba2865d065174543268328ba4a18f418c5e550c5a0c62f32861d06117e5430682f8c02a17f417460550bda0d2295a85dd06715d542e682d8c489c1b38344e950b7985a30c285ad0391871381670289eca167150c2a28330a163145c2868dc4a15f04740928dc2a15b0cc419b8237193a1fd2855ccb7195e031a854c3430fe1429e14e836306fd42967f181bca1471f6414880d301e54286353901d2129427e70c842b018201043eb509d8fba024c748509b86ae1fc284cc3cb07ae1f5c84bc07f018142561a887f0a127152427d50918fba15b468a85669fab1f6470783f51fa9423e6d38dc4a11b02346df508b8e12422624f84a31afe3be2843c1c303d542166988dc49bf304846fc8dbea1073b943f550818a9a3dea83fceb90a0541f66db8dc4a0f71fcc1b187e0a0f30e2c3f98e032029346e68b8d1b1df541de3ef8559087a161a83ac081018141ce7778c8d1d2141c603d8dbea0df152c2b7506d98fa36fa835c46f08ee370272fc5bf0fbd380e0e885cb0fbd39363f882eb06a137ce10982170fe9384e29187da9c131f6c28485289bf305cc0c54e15898e132c0f14e1181ae36fa700ce01129938167028e0d9c1a38446fd8e1b1bea31c46fb8e151bf2381c45788a91c1226bc4d08e5b016224aa708ce111bfe38244d78e131299384670489b11cce26bc70889849c0338046fe8e5b129d38067008e07115e37e470a8df718e237d470d8dfd1261381e7038df31c9621c44378e4d110220044414e099c12380c72e895f12ba397c4bb882d12f141a63ed8a4b0a822922833d0670fc241a43f18adf03962b72833d0670fe62b7c2e38adca0d32b7c6bd8adca0cf2b7c7eb8adca0cb2e746eb8b9ea0c7418c3ec8bc505462f1a831cbc71dea2f12830cbed1bba2fba82fcbff203a2ff282ecc051bc2301a82dd05b0fc2311474c8c42a0b731147dc8c42a07330cc61a90391f6f3edc3f95039a0721fc282cc165030933de77e8e969a03340467b87f6a0af0f2c27d5055962617a458a5053964a2c9c30385fb0fed4146017904f8026413600687f49ec73d8c29d87e2a097161c3ef5041a0821f6a824c7eb0bce0fd432050478a4614ec2a081e70fc541163ec8e0f07ea3e4c821c07f0fad410629d8522a07f0a540448ef2a0631f842d29030a07b376c6e0503b8aa205e43ef503998660d0c61a50378ade1f7281acc5318a940ce1a08358a063152c77d502f837e1f82816cc831b7d40ae097812b0fe940a609881371b85409e6e387f6a04b374c6e05023812a093a810c9d709d6276280fc4e70fed407617487f0a0371fac31f88630c7940663fb84e70786140a80bc3af0fad40563f98fb72021404e6fc8e14a0231f1c3f9500f962617c458a500d964a2c9c10182050fe9402e2f387d6a01310f42238dc0a00f1fcc3e1885d0f91401631f87eaa00707240e590018f861fca7eacf93011e1f5a6bdcd7b1fa93ffe146837a9ffb0f2c27d4cd9866a0cc46748cd91b853fee3e88ff98cce1c127fbc7eb045620241174ff58b5616cc3f081650fbd3fce18183051d3a148a7f8c5470a8607aa7f7c5890fbd3fb60c387dc9fd73f4c76f8fe99f76028c0614fe78cb61b6c3844fe58fba01dc7484ea585ca3a943f44fe3819e034c6df4fe18fc206ec64181be9fbf04cc0968dc29f773ebc060881d1f753f760b281790add3f6e3ee8165030d3f66313862b0fed35ee0ec85ad0fc135de3f58d771af619127ebc1d703b61f8c7eac5b50fbd3f4e04c807501913f462fb85ff1ee93f3e06d8ee91b7d35963848d650e093f363ec80ef104203c27dbcfb70f521f7a7e5c75f1b893f2611487ea9f8f09cc3f84fc58282370a7e1c4a90fb13f061368dbe9f7f1fc405180991b7e09b41ab4ed783ea3b5a7a5cf4b0fbd3ef603a8fbb811236fa7dccfb906e2) (ReplayFast.packedGroup 6 0x42dc7344e619cc239a2873d0e71caa433c798cf311e333c64831d063218f431c796cf2d20bf417c860d0c11cd739ac82e508b9aca422a735ce6b217f42fc85bce01216d421e84387e29c0f381c8e450f7a1ee37da8e3d0f7238d37ee87b8dfaa3bb43dc8e450e7a1ee439a72ad0f71ca9433e87b90ce9e6343dc7984f19a1ee3c62831d0f720c5431e87b90c69e5b43dc796505fa1ee417a860d0f72181417687b905c9cd743dc73550bfa1ee42fa85bd0f7216d404e87b9012a07343dc81c4e01a1ee38028e5d0f72395396e87b8e5aa3b717343d151d98dd218ca8ebc6e9090d47563c5874aa3a71e2c2fa51d18f160eb28e7c7ab0f3d473618d82009bff0ddc1ba4dfb9bf637fa8e4cdfb12cd472e6fd91ca9cb7396c8e451c79cb6471a809d01312c540e681c89629bef37dc4b151cba02625a28e4d03912d1471e6fb89689c0337dc70050b9a172313a72cce59189d37be60e8deea38b306c6f74e1b983a386a638cc1b1c35430e8618c129ce339c460950c9a19231c287ad0f518e1470e8648bd8a38343d45ec4c6f96ce31ba879cb6721e546fe5b290f2a37b2cec5a751bb96722d3a868cb3b16a1378e6f18b22a0cf419c59150d7a1ae4342797cf2f21a1433686b90cca3733cbc86651b794e22a22725ca6f151139465378a8a9b9f28746e750e1943e373a702ce051409399e7028a029cbb39747334dff9bfe4382729ce5d21c1404e80989489bef37dc4a450399bee40e26facc5118a9393e4418e4ea16b220c85a5061a0c23042865d0cb1be931c68658bda9caf432c5ea5065a0ca2f4a6fad06517ad37de6fb89309bf737dc6fd50139bee404a85ccc412171396661f90b8a0b730f482d4def984a37ba70dcc231bdd37c66108df0a1872f9c8614e7197ca430a864cb95219143d65c990c898df2dec63750f396f231ba73fcb771cfd437e5ba8e7e9cfb2dcc73e50dd96e239f273dcb6f1cf542f65b68e7aa1cf439c5954e559caa2c6a873ce55162d378e5818de2a0cf2c046f14ded95fe37b2872cafd1bd937ae57d8dea9bd32be46f44de795ee37a2867d0cf1bcd37965798de69cab39546f250cf9caa2bd2868cacd21a1433656590d0a1a72b2486950bb958e434a86acac521a93ca656190d4a1d32b0487450eb957e43a2798cf3121d5438e55d90ea9cab39548714f319caa2af286bcaa521ad3cbe55190d6a1b32a8486c4edb953e436286dca9d21b53c6e54d90daa1df2a6487750f1952e43ba78ccf1921e143b654990f09cab39548764f19952a395672a8a76a0c729ec72ace5514b9431e72a8a609b9f28dc6e74e79946a39e2862ca331cf139de5188e769e4f28bc73b4e75945a39d2739ca2b1ce93cb67968e72a0d3289c7394e559caa41a2796ca291cab3954505505f941e395672a89f0a18327d472ace5513b541764ef8e559caa2722735ce55139939be4d68e6e9cdb26ac73650bfa17e39aa734c9a71cd5395672a8e68a17f39544d44e67930e399a870c9851ccd39964c18e649cc7260473250b7a16e398a730c97d1cc5395672a8e60a16f25fc72ace5512c1380672a89649bf737ec7004e5b9cb6380272ace55128d40e64a58e559caa24ba809ce551265381e7039012a1ef43dc8094e8198b23a02727c86f1c9d42d64388e4e9bdf37bc85a4df19be240e26f7cdef216d37c66f890e0a187430c85f5061a0c24172861d0c321814186830905ea187430c7965061a0c23c9a861cbeb218541865f49060a193432486250cba196431a832d06520c543268648f18a197432c78d5065a0ca3b6a864d0c91771432e8658bb6a0cb41945da50c9a1923cba865d0cb1e6141968328f28a1932e6c86450cb9732432a832cb9720c937965788de4a1a3434485d50d3a1a6433286ad0d5219d43a687490e4a1d743ac83350e3a1c62ae487350ed952243b26e7cdcf217939e673c90dc9cef39dc86f4e759cea43ca739ce7321e941a68348a251ce139a64d28e689cc325ec7304df79bee386a72ace551cb137de6fb8df49cab395472b4df79bee31c272ace5511d2394c4568e509c9f393c7258884a36b1a9c3f451b384da1f7c88382631b7e05a41a78faca3630f4c1eb8e19018146be62b8c591d01422e84587d8a08f411c3ed4f518b663d4278fc2f91e3d44266ca91089e433c843ee4f7f9d5a3dfa755c2991d55445e1819116a2170f4c885504587f24112811cdd720453f561fc8fd4a07f099481f509f8846427a84cc3d321313b5e6ee8ed69e933d243ee4fa782c63e9a79ecf3d0fb93b8677087e29db33b643f14f0f9bae3c3a764cec90fb938863338e20a35b386421a51aba03a1d22680cd391a0146a61a887f0a34f06143ee51a59eb21f8a799cf331c65468e6e98070a343371c01b4dc99b9201428cfcde105ed46760e087e0a33706ec3f0519983721f828cbc39d0fe546562d087e0a327176c3f151918a521f6a8c7c5270fb5463629287daa317177c3f151899b9a12e28c3c5990fc146162cd87e0a30708b43f5518186a21fc28bfc7c10fe545f625287d8a2f700ac3eb51798b061f7a8bbc59f0fc145d62b587dca2e7162c3ef51718b121f7a8b7c5850fbd45b62b687dca2d712843ec4e3fa15238fa8b4cdd10cad459e32187eaa2cb376c35d51638c7a1faa8b0cdd509b1457e6e984169c2f026c70b515d9bbe1ce28adcdd90d35))) (q (q (ReplayFast.packedGroup 6 0xcc27bdc6a90d4a4604690c2e50fd1347668e8d211df54c6e18287db26361fc43ed81ed1c060c147bd808105ce0cdc8a18ce1072a1fcc1bd8381053e3ee467490790fd642bc6d687850ed63c340c581ab236d4c966ff82449d173a2c3f04eb38fe242ac1318faa9d173b2c8bb4f7ba28202043ed853b1ef63a2c98dc76726353dee3f881ed1c060c141c0837b1f720a7c148829d0fd61dac3b09323203a0cdc84a9143071e09d499087f30fd23dec95784dd1d66446a991c50109f63ae47619291a5221f7a96bc74725324b5a990cfb920f14c7e6e986cd1f2d4c762ae8e90a6370dec98cc29f0fd5380e7eb8e02a62f494c06487e91d86199c87d5315879643ea989c1f10fd14c46148829d220d4c3e0d8912ca61b3aac3f4530ba03a13ea8f5d1eb0e094c2632d86db0e1d4c1e28f8ecb0a1e141c27f84ed0fed4c1613a8e4ca6070fc470953019ada3c7295dc2e325754bfe8548ebaa5fb153c89850278e1221943854e37824238da957d2af0a01341e5aa92bd1a0e409a688d1391a2244ea97dd139227634446bf8f96a5f31f641f8842b2271496e3ef82ab0552496a97bc7df0b7e4bd62a58ebaa5e70b5c19e8faa9eaf0b947ab52f1a4c24af4977c0971b7d4bb680e9094a5a32f7496852eb971619ac5c451038fd20b9488152e99f1a4952973cb27106e2c92972cb1303fa2c52971d1df21dd491676183cb248a0302970c7e325bf073c89f52dd838644fa774d1dd12be257423d8ee8a5b7257c23c895ca49f43ac508924f21e14b665318a7ca503276494089d6a49f493c53e52d7a03a425296acbcf17a24b4e15582a91b7d4ab69569180a5a349c48fd52cf9256029449652cd8bca444a774c945238e3ba449552cb96aa20ec5a952c98dbe12ec38452c79d7a1c22774c945238e4774496895d1dd2385a962c7f31b8a3e043d29010a5871f740918f0ca50f1fac1fa9286a5832c4c2f68b14a57f3af47cb870ea57b2d545a9821d042a1fd295dc2d91b854a5602492949b4b369480051b7a36e1f826d2cda51d994ae61a38faca56f1cf43a18dc49c47276471189d6a56b1f8c0b19140a5673ae43ef52b19f6e3ae4957c8510a054ab680e84faa55743ac5c78de721ba2c745af92a9965a2d0a70bc44b1c2d4a9e0b59176a54b49bc70992a3893a3e4a950c50309f61d0c75c529f9b7e05bc748529d8dbe11348c4529b8dbe462294cc2750fd14a5e1e58ec30fd24a5613a80c0a527026c6df5291a20e0322947cb5504362d4a946d107018d4a2e6ed8dbea51324ac225892c9e4b441c792527b88f649ea943c7eb0cbe4972942cca123054a0e0b48fe4a503388c6f0921ca4ff441c3ef527d8fc6057c8a4527b9f9e11c493ccdd91b8149de6ef90aea4eb17ac882527380923b8c0605271979e1b845e8526f9c1e384a936c0a71b7d49a6934913aa4d71f6470c808722720fc43eb52698a42461a933cfcf1f4949963f180fd1c4d380e70187f2a07b113c81e8dbea4c702047c9526196aa08645a9525f883a10b46e0525d8bce444a92dcdbf220e05a47d6525982d6059477d4df3813e02746f99106a4af1f646e0906b083a3f0a92ac1c90fc1494e063880f019144de1f99136a4a311ec2388dc0a49f39cc531524d98e23962925c46d08ea1fda924cb1303e22c52923c7dd0a9a45b2922c0870fad490e6bf8dc0a03f138480f4d6f9ade412a920c4e109ce3dd291fc5450fb548f675e9214a4771f641f88421227148e675e870aa46f360c80d52358fe63f5c8cb52339fae1fca918ca092162281a917c7e904723e1a916cc77196e36fa915c7d920d63e12914c0b71e1947be33091eea44f296481d8a5aa44b10e42208dc0a447305c70e8c14a0f716a42dc907aa443276409a89d69d7b1b5475e521f815602a46df521d9dba3f1290dcce11b85480e8c88e09240548661f786631b95485e1f48eb1231d45864af80d512b934566b18dc11a2634548b04ce59f5a339477b52158e16219c3834f9b9f361faa909cd450fed3b166498ec4a4230b4c6e1520f9faa384a8e1c2d305b6370a900cbcf24022f426fbcc171ef63052863d10d1d453d7e7af87d6a36f37142a9850922ed3d7e1e48f5e9ca70fd47a252018dce480285fcc170efa3052703ce6b1c0e398c73689cf217e39a44fb90cf1ce6394c73789d113ca27f47068e6713d627fc8708a19218a46dc8638a151e4e29b45348df7150a2a0453e90cd21b2436c8f0906721763ca487591bb21ca37ac6f38b21163e2c7459a8b31165a2d2c5a38b4321e62d8c5af91c2a41b0c24905c1fb1e0548260fa8f02a40f0be46748338a40b180c2fc87f6a40714446e252018dca37028ffc43b1b8147f65aa862916a547ee59b8b33237e2d2c5a38b6116ba470e86f90dd17222e3c8e18e5717c239c28fcc5a50b6641ea8fbc35f06d247d63f985ab0fc1338e2db85a720f532466488dc305aa338c19b51f380f202446df51f1868e426a8a2c263228947be3838d6d1c7147b613b87f0a3d73db48f4c2410fd1479e1f687f6a3cb2d045ad51e396822d5a6f2cb19165137a658c8b2ea1c7438c6f44f319e623792877d0e31bc9418e83190eea3c329e487750eda0c643b28efca7921d93cb67968a5ea0d341a452f4df79e5a2992860d0c1141947264f98a0ca0bb430450950cf93e6284a72ac9cb13b939a64e589e2a16f) (ReplayFast.packedGroup 6 0x4f9e16d9142a7cb07f43eb531b85ca4c6a9f1ca090a26281a9e8cb912192395c9e853d7a7ae2c9a9f0d1030fad4f7e3ec84c324754f7664a8f32a7b710946e0515d9afe37046b68d6b22b94f667b387f2a7af181459251cb8fba048c8e553d581fa4c72924c7dd085644ba972d2e524921f5a9e9c07d1b7d4f465f08e70a79f131c8a553cda152412a84bc041212d4f2e3538faaa7933e3c8db53c79d7a1fca913ca5914b6489c2ab87e0a78b15348b653c39412281c9e0c51302ae1f82705c15f1c154efe3ef917310ba45ba880c7f3039e4402908d21106724ef690d9142a7770b4c800c345228541f66d2907d20014ee632f9396a76f0b9c8c053b597c2386c5ef9060a76713842738fd91d714ec660f8f1518e14ebe593860116494eb68db8db71b5245fa9d5c7df0a9645ca9d4cd7322b14e9e90e89d6a74b13ec8c887450e7e36ec84253a382c6057c27d4d098fd60fa42968d0920354e860e181eca73f4d7c8c6539d870e0e029cdce9f1fa948de91b913aa7333ae427e539786061faa9c7c5a50b564e3a9cac7df0b4a1f829c9ce1908463a429c8d2c30fad4e3e3f990fd0fbd4e363f0938b8b4a16ac3ef83410fe54e261fc87daa70f0c0416d8330a70b4e1416982db1b863bf417d8334a70b0ccc19883011df9345e89c8d171f854e0e1828330a4af3b3c89d525f9e561f6492f92570d8644e2737c3032229373e021910701954b460218fe899cf1fcc1af8e9719ce0e02959c35f05fa0e0a774ce19213e108c0608ec309f54b069608ee8a6934d2495992d0a3f74acc9a491fa9c0f271c9a492c12566381a865d3492195439e4e392c121cd3c664e392c11e31417e96089c720bd39ae4e392c11cd5399e7338dcea1c3399c87050f7a58243da8e3d2c1238d404e9609012a0734b0481c4e01a582380272dd2c11cb5417696089c720b939a64e38e68a16f4b0485b4dfb9bf639ba8eed2c123b943d69a490f4a0c7271c9609062a1934d2486450c3a566430a72ac9c71ca939c69598e70a0c34acc83051c1a692470272bd3491cad41969a49064a1834b044e390c0a1db271c96090ec9e634b044e38f309e5b4b044e38f2ca703271c4e7537f938e2742706ce0d13d5472e8e587dc9a2f345c6bc8dc0a6fb1f742a58f3ca6f709dc8da53798a761f6a9bbc2f923ee0e029bace1908563c3290dcce924354dce88e81ab1d1541463eb823704460894828537185ca42529b7c16323214db67dc837ea6d73af46e087af1d993ad675a87dea62b1fa42f39314a6d3380c7c691731df635d483553678b8e16ac8a553658fb241ac8be5363810244b29b0c65f0e194d7e28785070fed4c6670783f526323e4a9aed10701894d6e91c87f2a6b31dac8a75357a50e1f5a9aac30f05aa0cda9a9c1f70bd21fa29a8c7e301fa4502904c2dd24114d3e7019176a69b1fa4719917b009617a487d534b8bc6441272ed0bd1cf6478e96591e29c170b9c1985343853e3aa2726c7f11c9a09a49a14e0586060dea88ec171223a1f82733ce0d1cce27bc70289d7106627626fdd2c11bf625e44bb8e0b1cb94b2e5b492cb16d54d265d893490fd247b45d9534997621a9c5d952b3981e0c146064e0d938e3832960c8ab25821fa41eb88a8a58322ac02688a89c0b27a47024e5da3ba3972924d24925821fa295ac53b25694a8e70792a2a63709d47d5531d860a4c7498d4d9d84da43f298ec2a306f54c861e59016a40f16ac2f0531ba6360c143ed8767266e1faa953c83922854cd60b49334a43f24ac90f892ca6370c1498d93319f720e0298dd31b0fb60c1499d93472662057c0b187f11d4a4a9c90387df1d72140c1e387d70702023c990913f23f2133c2f053218fbe3ae48a18e0326424c746ce8dc4a40f0c1490393370fd5481e3f8931b02c6057c3ed93311d4a450c1a292a7230232bc182933b268e21541bd83811f3a0a4414e8dbf1ef601ec0b4818b240e368c6e28d312279481e95785030fd20f1c3eb933f0242370c1b492070fc209046908ef11c4e367499052a7a636057c3ed830526764d1c0b18501254e4aca99dc76b26894a9e98d815f2662058c27d83d30fd20f1c3eb8305254e1fac14f823926754a9e3f8931b02c6057c3ed93311d4a450c1a2918109f60f4c3f4826f04d209dc18283c70fae4cfc0478501195e4d1c3b5837b07020a446df92a702d244fc0c58d21024219949038dc2a54f1fc41729143230242a46579071254d4d1e3b09345a66e1faa99dd33b0fd5423e090818aa54f380c0e792a7211e40429a1c25f1b7d4d0658981f716294cfe0fa933d82523c0a675cceb1b85429685287e0a67701647cd5331a6620c1c99b533984ea460299bc29f06f54a9e6c78e0303861f848db8509254e3a4299ac0991f594cce2d285e0a663020498d87db02be058c3f5876f0ed61d8442a837b05220a749988dc526464a663f8901d0e7e4a648c0533186f60a7414880810fe24c8c80e918104ea1fa49578d3122794cbe06080c919624cb663f8dbe99ef33dc3f9532ba39241a28e5c08f1e19396e72d8dfd23954ca61ea83c70fae4c9e0f79124a0f318dc31a91349a2744d46899016a6374c6c18290789a43133c382507986f60a7c3f587670fb54c6e98d83050fe23e748a0837b099e3dec83c8eab1a4141e626791eaa63b1f7c8a190a91fde3a3498e51eba3d6)) (q (ReplayFast.packedGroup 6 0x4db441f9330a52b518477d848b1c255186a1f85cf2893380c89f54658a861f6aa33d01d05ce0b9427d87e904e6491265fccbf288a519c65580c0a6174604922930aa0170fd48054dbb8be21f5aa31d43f0aca158ca31933107020dec65e8dbb28ca512426387d9053e0a7404094610fb61fc442a900b05ce03246589143220e36fc85487df013647e48255449a87e513c3f154658ac6518c998838106f636ec65e87f1287e5194136826304ea36fc3f4807728921f8c8a0913f247e380c957923f0fb64a541fc913d1c2631dc6d98d97195d4a563ed923f0fb2483c707926f18ee365c9a38cafa5324c8aa24c5630fe2518c998837b070232f46dd946504ea1fa413682631b7e01dca1f84c70fb21f6ca2492b51b2e4d1c42a92af2646368c63b5465a87e460484d9465203a13ec7b187da9b771fc4a1f84cf228248fc6dd8caf1d4a46026ddc4cf0fc650fca274cafa87e133c8a0923f0fe232bc8a1901d10723a8c3f44caf89861f6414e84cf0fc650fc89f8e03197a42a46578dbf00f6483c0738dbb078e115c3eb904b0332063c8d18021031536ee7079141247e13ec2818da318ef44f46988ee4a8cb3b0ca00946518ee03029e9c09527a551967619401018232dc8465463860a1fc42b187db28c6089ca3094490fc604248a0913f1ec649bc9b78e031c260fe41fa87d90fae0a4414e8f651f6a51946dd9295280636fc3f08c830a12062c66b8121064e450ca358d951b8a377ca34546ba152380c08484fb28ce115c825834528d30be46e15467a88a31ea94ad141064e3c5aa32c30524de483c1938f16a4c70cfc84d520f9f6a1f64a018dbf01a23beaa24d4630fb6158c26784c7208214ec3ec8e0f07ea4644a24943f05220a747da87d718f6511480e8d9525323c5c76594030fc1518ea31920f098e1f64a1f9262a41f1f8c0849141247e483aa31c7db1c1e49bc709853b28c542ae8558263213551863f887db28c2519426784c70fb250fc040829105460a747da929518f61fa40209356a8cb1f8c084944ea8c349bca3094638fc604248a054619c1e4102805c04920161fa2a2fcdbd2035515ea2b87dea8bb51640468077220e3b7c06151f586c20dac8fa545b99be324c6e154598182032404c8edea0173b0c020900b202d515e227904aa8ab331489554538fc23b2c835919510be461aa28d27b0386467298cc3f12631513e0af9140a89b125c7c9520fa41e1f6aa25c3631d1551260408f650fb24c0c3eb4c7b819232c463d4ee39fa63b8aa23c0c1288b0104a21cec309f537be3ec8ef526c94a9615192a4a0c341846f74e1ba0c2386a706ce0d14014dfe70689fe9bf737ec9bf4e17925624b49678e170fbd510636986d70fed50fe07f87d9099204243f15051847a41429b5d36b0fe54c6698c87d8a5f71bac97d5203a4061f6a90bd2170fb550f683787dca84350843ec54178102505a753cea70fb94f9e9f387f09eb33d643f14e0585423812904c2ff24114d1e3b19346a6771db499d524587a64912935c08124d54a762e4929ca52f0f1c94b5303a6061f6a979d2f30fe14c1698287f0a8770fc43ed4e539ca61f6a8b9c08d22e54fb618093eca4df48fc937543986ce0e12a1bc3471b7d50d61b48380a867322466f8dc2a863197c95f541396862d14a098b3ea557312c72c54058fe20d047df8faea7030f1427384fc9cdb47747318e6d27021f7c54792cf1e3643dc7948e611bd639a4a028b1f14222cc47398b4714c62d8c53e90df21e24aac9e8542f96aa2d4c5938b250c5218046e0542d83323ebaa13c7df0b4a509a97ad2f50fbd50ae3eb842b07963d828cfc35f233d399e7338e4b1bf64dfc70689ff143243145358a85219a419c8ee8e631cda4e044f389fb142a3c9c5338a8121b242ec8728b21237a404c7308e6913ee28447398a6314fa436c7948deb163e47ec58e8de721d643c48f08a8f151a41a481092cf218150a61a08fbea84f152c6ba542586de370aa11cb31165a2d1c5a18b6325d53b463688ed0a0ab4b9482a87eaa84313042119138a45741ac915913b0d823be2a0fc4c70d8a1c12859c3312166507a91fd23f283f058c3f1541d8fb2130c89c541b8fe21f3c81987f29da71fac14d8ed2a833296488e8a5a9963030465880c8a2e709b48944d0f9aea343c8b954179c3244baa0ac5e71a253b9e18582fb1dcd504e59e92e71bc94bae5af8e7f281a4baaa08d15910c64482975d3b125d62e3c9e84e1181a23842a07ce7f27a22e3ca06d0dd1cfa4b2c5ac540b9a62464274ac1531d2934ce6998dc4a6f71fc49bd9180a8131fc41399180a76f4edc3f84c7b98f636fa98dd31b0fe1501e0b185d322814dc63f8827526e150164fb89f913de488472a4d75a2e235d48b94cf5a1f633d48a84f2385223c8aa01c7d91f263ed414e8fe2a8033b0c0614f17a30232bc8a153a587a64e9495753638fb203f49b150c9a37e2d8486f8b9116ba43745c790c916b242f45c690cb21862f845f18bdd1e2e41929ffc2650526408e0fc9022a7fb257c4ae92db1f9e1f829fdcdc305a60cf48a14e95a4624f0c74a532ba1d643a455b91df27c64caa9fccdf127ef2f7c9fad06118314fce3eb8e4f003242d29f8c92b013624b29f7ce6d27014fb616d933ca7d703f4084913aa7bb32249ee4f99997a32e47cc533d83f64cf29f4c0172345) (ReplayFast.packedGroup 6 0x3bd42138e19227e45247f8943f269a3a0c6bb52a9a75e4aa26bbc7db0ece198421387d71c32535c3f48e13232238249538cff07de1444283833d256e4a847db8d77008e377476494c326514d3633087df068243f48a192a70d5240743f494d7028e4d3495d8143193238b2970cef50cc24b843ef8d21287e3dec38252e19dea106c21486612a0a1fcc9708341287e426c3548704a54f4a9c84d4d21883610a477a86612a0a1fcc2118e19227e133c690950d0d52498a970d2e10fa244fa970cef50cc210a420d95050fe64b8469086a921f953764af916129b953b66be94ecaa1b500c7c987e11dea0a7414885a50a96542490755078cc2541c963550b9c1e4102a83cd5d0d3e48f2a58d4b11dea0dfaa58d4b1084e1f5c2118e192a0e542c08082991f463e4aa85d4b10fa219846908f7b0fe154263848d651afa3702a83d4b1099e3dac3ed5481899e5202952d23f2549541675e92c708be1c3aa58c7e301fa44fa6bbc429083613ec7db84630786366c3868d77288237028fdcc8b191a40ba963c7cb258d423603b908ca7a33ba459b8b33169a2d8486f8c6f27a247ec5c7930b2961540e173815f066d427684e8e909f971d947e5550197ba49c4a0754ff925620a449653a7a74e2762a7ecb2d1686503e774940e9cbb479472e54fba4621f6aa07cb5f281d403e3ed8ef110aa46429bfc847074d5066765860326bd43867068a2121c138366fd8e0d13ca50643ef937f25cb48844f754199bf6383481089e4a44f489ca0c87dca0ab41543f492e5201e1faaa7cc6a7213553de36a8e389bf737ec9a0c9a3287e268296ccee90fba489c5398a111cee299c5408f1b1e5237ac58f91fb163a379c87591c921e239d496c500fa01e4d043eb54f59bb241aaa79cc4d24e2416c83293f8a5d72d1c5968b63168631bc97554f18bca4d62a77d3b11cb153b66b68dc0a9d736e46da9010a9d315dc8bf54e7982e37dc3db87b91d1953963f0854b20d63bea9dfc54d277d5366a6c91aea9c7393c00d90b4a9c34ebc829862f1b81537e5e78ed117a1537624187e09b3f1f7c3f0854b22ee14447658f531d72367c27e5399a21a4e62973cb3716962d3459e92e716614fde72b906517c24fdaa6dc33f1d1d536682d8c4ca9af1d1c29f8ea2a8433a7ca1054c79c32531a838c09320e14f962f693e4a9ab0be417f8dc2a9a30fc47094cd199a233246fa8e59244631c2774cb8b23d22e22a35d4911f6d534e1e284faa99f041c3ed8f63299e1c04a69946b1dd23e741828e1329a20c0c3f54ee99dd21f72a35c271055a1fa49dc837a9dd31f64774946b1fe60deaa69d01d281153460838e0f07f20fd474f94ab0fad533ea6787f0a97f197c3f454cf8fb61bfc3808107299e07b48a08e03297d533e91f810728ce5022a66c1210fad532e18e8e96a99347a470554c788463c32a62c2fd1b85530e0908dc2a9830c1499854bf8a761782a5ed1170fd552ee02180caa973199c3f44f85a15240748a154978fb244e4a4b8f849e074aec78154b7a8c61782a5ad23f0a86450275bce0f07e23adc7c954b38fba021c96154b1965a43745a48b5ca95f0d8c1c054ada03a4602a55c7d900fe3e4a96ed2dd0fc53ce63538f38a5d3073c97454a98a861782916c0c1245a030aa53c2912259493e3f08ab527c6493aa42c7d90d8a52127a5c1cd038e3d2a6c2c7e11d96361474553298fae4ca489287eb03ee4d627cdc2391f3552967dc83631df5528e35f8ef8a8973ee4a25522b87f21f6aa13c7d9284e48aa9a5c7d922d64d2c83554a1839e462aa4fd21d293b1fcc668949b86be33daa4cc2712221525e363906aa43b1f7c7168fdf243a1402a4ac305060641049c4d3890fd5524e719880522f552467098db32279523e1488c7a9b0b36148ca54219dea0a64a104f6da7723db2a46c5e1232648fc0f6509784e6425a744c0fd1d11420e6c38d8b0fb63a7c14b9082a467077c91f8e8523162184919548b885601043eb5489a8221fa2a43c26722514d5e020804926ad52161fc9138a6af4d5c3f451e98cd647a2a41c7f105d63eaa84ed09d20e1479e1f391e6a9033dac3ed547f8fb61d948c84ef59dea0a8c3ec547da24621448a8547b823a51e60b6818aa8ef03f48a05475888610fc7b754739d9e44e2691ce0f1a4551c61c38336a8df1f6c1fc8f44a72b05b40b39394a8db1c149dc91eaa75b47e41c04d3f9a7e1fda691cef501d644e2a35cef524233a7c14c913899df46746778fa4a6172cfc9738b3ca8c7518c3f5930b0fb2510e18193369d634dc43f45295860a4cda985c7f12616460426182750fd24a5426387e31ed2070c2b19461228642a4825917104da3c5c3ef8e15247e50fc7ac87f3098a12eca3187eb02be138426e8eb10db63de46578dbf22fe01dc04d877f01924434a21530ba52a131c3f187f11c2a48fca1f84c328c61fac2b1901d064e057c9b882db065e0cb427d87e91d864c2c7fe826d0fae3d947bc8381265e0da484792109d6313a427387db203e3dbc709913d1b2e3ac294ad43f252a48fc2639140a52b4a5426387e2a52b158ca3092951b2e51ac8bb8efb1a0a36cc691848b1c2a13149d68f68a8d34b5c7db53ad8fc2057c9b887db1de21fa428392b1255e1f7c27681cf0fee1fcc36d93aca8d70c149985295a8c61fac2b18caf2529335e14b837a995f)))) (q (q (q (ReplayFast.packedGroup 6 0x3d34a57938b205d3e967d287e10b4a152c78b9331241d3e961b19403067e32b41ae4fef8d523eaa659c3412a5248fc75291429e9b52bc3f0553188463864a9395290fb60c149378fb51f4e0fbc1f4936f06f20c7c17c82ff02be48fc752829d1dea524c214841b1ef654c489f8e031e9a1fcc65987df1fde117422893a31f0a412c2a587e11e2e500a7f7c7df1ece450c78b865921523f8c3f085070a96406421f904a9967549ca498ef52a520c149b787db1f4e0fa41f7841b08520a7417f82f9063e0de4a98815f247e4b743f08e090a22431c9b887e89e9b44fc7bd815f0fb648fc214841b25be46943ef87e10a0e3d34a76c45d08a24e8c7c28f1c9e9b380c8048659203211f421f8f4d1e3a53b48c455319ef648fc75284cf03be48f43f995310fbe133c8ab8e9719ee3b4465990a9214a1c342d2854b0cb2412c7f7843f203d54a6a9380fd2a51413e1a38199031e36fc82791a2992f54449dace5720ca4ed28cdd19b192e3e9291ec7cf247954c61a09142aa5354a48a0552f871e0e02a96cb432a0154ae5048153140d54a63ed9493099e3bd4a8295270852106c7eb853b2a52380c2f087cf0fe63dec8a19009072a47a4199552983da549a817c7df0fc2152c7458d9f08a636a2a49d52708463864a49829902023e4c707902f1f4e0c147ce502f82024502a49ce1908460a64a9381011f26542c1828f9caa4f1f6c3f195271fae1fc2a8fc7bd1d15549e3f184cf2a4e547c74251fb9bce544c599951aaa4f1f8c26795270f9e547c8c587f123f64e2c8a151fb8fe61f841b18380a817392c8c855278fc6133c2138e19060a0bfc18182f92a161f6c29d8e85231646443e78d7b0fe2549ca0587e923f64e2c8a151fb8fe61f841b18cf723f6054ca498c99205d502e3f987db2322197c75192af0e8a1cfca059203216237143f08dbd06c633dc81791fb193245ec1bf85e91dea454aa93c7f12a4e1fc49c59142aa4f1fcc6bd87d71c321f841b18cf7023e054c8178c99008238caa92c6a526c1548ea8a8a211ce542963f08fe3214954863d68e8aaa3f14ec3ed53c5a78a3712a8ec7d7216a393c00880150fe9546e6f48b49282654665b19518a9c7538c3eb551998de503aa8bc861231542968528c9723354fe65f093f89c97215489e4e6785ca1fc29a0cddd1b854eae85e95109b53412c6d493aaa49f431c3f454efa9de40d296ccf29208f37ac99454fd8fd22cf482994fca5d71fa459e93af25d553f65a394fca32705548c954819ce65452a25cf2921d637ac6f393292895490e87b8e609d2b282474a8a0699ef33dc19e8dc2aa13379ca89519382a21fd27ebc53b1d49530e09494c2a897544c9e854dda9ba25726c2d1c920d1524ea4987d6a90713ec3a1873d240550462fe9410a54337a45a4941316ba50345ac934d217a395ca888be120ca2f7c97054659d721412970d0611e2a4fd2a82c4231c325414970810105323e4c3ed8e0f0ece541a970d2e10fc61f443f18d7b28ca38d2a82d2e10852106c33095050fa21f2c3f887e30fe6380c0e481cf0fc21f7c2a592a108be11742288f1d275642a46d487db290637046c292a71f0a1fa46aec5e521f5520e6b890a90fe24a9c7c29120a54354143e887e325c21f2c3f981cf0fbe07243f0854b1c061984214841b2542520c8048ef51aba111c6ba8f1d1b5235c43ed90a90fe23e14953837f22a21fa42f2944aa01340248f7870ca54354143e887e325c21f2c3f981cf0fbe07243f087f10fb61d9ca6b853f0fd2464428892a108a63c7485492a6a3df073c3ef8d7f23dd40266e090090d3e1c32a41c6a50d5211543f4948321523c72804c1cf0fbe37048049300aa0b541470787db0ece541ea8387daaa0b198497084230852106c70c95050fe63f5c8c981c9039e1f843ef854b2a1250fc22f84511f263ed48258ef50e1e35b46e0848323df35f47a6550983921f840e787df0a963f5c3308429083654246ae869f088e47baa84c1cf0fbe54243848d6524863d328c9c7e3099e464a8f7d1ef2095541e29f8522a5c34b84a83810129021f8aa83d5071c1e1f6c3b39046a0ab415496c5227a44e493a774cee920aa4d049138e66a8274154a0953efa6824fba736d227268241547748e6ca1933ba4864532ba44e4caa9a4cee92691381e9a090551dd2381a873d227268241548734f19a44e4d0478c505fa682417a735d3411cd541769a0905ca16f4d0485b4e61a68239826f1d0551bc5379682a8de4a1eb3ba487a4de9a0aa37a2831d2272682418a8e0cee9238143069a090c0a1db4d0491390ec9e63489c9a08f30a0cf41548334f2da682489c7965069a44e41a2870d0e1244e392a728d22721c23942a8ad22714c5544e82a8b1caa233ba45c64e0d9c1a28626fdcdfb13cd543e7068a1aaa1b489c5334d21a44e29aa994d055163d3fc682a8b20a69b3ba45c74d779dd22e42743cdfb13c9541e9708e1908460a647c981010fc61f4497095070fb61d9c74387db1c1e35dca5a8e851f4e07b2a83d2e10846386414c8f930fb63a1e08087e30a863a1a970d2e10fe154163308e192a0a541c77a943f1f254b86970934d0fb61d9c7078ff11c2535dea1f84cf227d4d36a4087e2a963047c0938dc2a5c3386421192e11f2603f4a1f8f6b0fb54b8697087cb0fe61f443f187db29620d8c3f0829f06be) (ReplayFast.packedGroup 6 0xe0499d835f24ee3b2aa09d1e904763d9a6f4cde92825496e1c9839924b55066a0c85f91d9553bea7787f2aa8b0cbc8a15543a446370c72e8c70aa8309d41729180a7df32fc88687e8aa1b37948f24d2181fa07b273dc7dd024a3a9a8f1d3ab23c639ea7f8c45b22f14d368f482af0e0946d680e8eb2a3db47b48da4e798fd24c5632f9314a5ab36fc96a93b0aa233f041ae4e7184da426a993d3270fad430e80e9142a1eb43d486151c1a38239c273dce7b2a2138367068e78aa1f543c73c50c59c1a43126bbd50f218937ee6fd89fc9d0f3a1c4fe55139bf627ea734ce8713f542de85b8e689cc339847344e55a16e3952871d0e32a2539fe73f8d769cfb39f49a64ded9bda3fc273cce791a4143168628d209cef39dca864f279e4e5432732ce6527dd4da69b487e0a91b523489f546d9ff251b2681cd030fbd427684e87dc9e07332c7815407a87e501aa9fd06f0fb9503e3e7940e9e7309cc79c4fcd87e23f326f5d43f1bd54dfe9bf8e96a94f529c3ec553da5be1f8aa27d44f0fc536766ce87f0a5f71bc497d553ba3d2090aa9cc3050ee14a9e95387f0a8fb51f43f450c9a89e1f8a904c12924114a0e94187dca1bf3bd41bd520f94fa27dc90755158d3e1a8c6e052e796964b9c59f4e759cea54528ead1d50f4143765ae90dd269a2d8486f8d771e2a307c8645329a1be35da872d0e51fe154665a195189cbb4a3c9e8540f899e503aa06d40d1cba4ca2a9bd1e91f0d54d65e78bd10dc61b743fb553399de370aa07c5b30bc140e6a1f84cf227d37f665991c8a027404c6fe9038a5971b7c25e8706a97f52fc7f852b981464ae2637d52d21e743cc63792cb16c14ec63f58b6b27614806900940e9f9b383c1fa8fcd0fd5325ea0690e7192d4a269448dc11256113c496520f9422520285ecde928262d245af8b59281a42f4994d34d2a224fda8ffc44523fd37ae13a91109903383c7da52a39dea4a8aa5fd0bb21c93ce679c8275297e1c3a6f3ce611bce3954a8991c91666320264bd34d1cba325a739c747079613ea731ce0d218a348474391dd1cc64fbc4f089fd142a3c9ca868a87128a404c7308e5513f2284473995151506436485d90e51fe247248348a7f21b63ca46f5932927a2544c6f390eb21e2418c9678a8ca64f010c9935335a66a1f7a67cc6a51ff14fe63f58b6b257a4f42865ce6327dd4ec693093d0a19343245ac93b1217a3964a8891af206a432c626927127f13206640951aa0b71fa455a8e8713f6543c3f093e3142a39e46908a851db642ec8728ff1238e398c9f789e113ee284473b950d15023c6c7948deb26524b9c87091b920ce2cf48de92271bce544c599951b168e43bc5b191df18de41a48e48e551cc243dc4af895d090211f4a7e5079a68641e28edd1db086d4fe683293f920b5490e9218e5499033204877540fa81e4aa69548dc0a07b24ac49680a7207949ce929809924e554b68678e732a2a29f487890d5265637aca96550196c65402891c0fd0fc5351e0a98dc2a28b0d1c8a24d039af616ac7d681770fc141e63eb8ef5053e0a4414e8eab205e4a1c3f5910709a2179c06491671d8641e46818d47224633e43fb502f9dea0a643874f4d8fe253b41a8552f9d7a409aa76c26304da3f8aa7bd4f70e0d40f6495892d25124fc481e4fefa5aa374ca6f53e982f64fa2824cc851b7d5276664949c9b7b36f48245009a8be14b27d2d10d28c946860bd8fac990341a48ef4dffa9aa3d1a807d00f0fb538fe1818382a47b43749a64cb39cc23952a98c7f105ce50227ebcfd70fe1520e29f9482a09f50fc2679140a4f3120c93c8e109de707e47794fd79fae109c3eb904f0fd601642118e19053e03f47c954db8fe60d8ca6d5207899e14ec9034fd78fb63f5c82787eb053e1f8c181853b0fc6133c8c591f906f93f5e3ed87e3099e1f7c29d8e850f9e3f5c3f98341228554a686a9046aa1743848ee8e6327de37ec4fd950f218a348454290cd20ce2cdc86890f71cc239a44fb8e55219e39cca8a8a7d21e243ac6f3951316664f445a68b5516a6546c10a90ef2a3a477c82f9068a09f413c3f8500f9d96403a903c7cf240d549e182837ca09f386482795272a16108c1bd830524de03f47c9550baa4e03f4a8554f1a21a53c2a85d04f1c32108c7c991412a160c141bd54939d2e0cfc8525505a3d23d9a827d52701fa413aa96d3291bce2cc4a898b47165a2d8ca964e4b8fb648fc725936ea28f1fcc17f82f919ed32b619f8cad228d413e8279527083610a4a8294932a5248fc752953119661fcc91e8e0305223bd42118e191ef611843f98ebd0e1a47a48a18f17067242a46709331070233a4746917f1c7e3e3c1a68ee51bfe383ca018e40a09f5414a939529083610a4a49923f1d4a54c465987f3247a0734701815d02c20a4414e84271c3211847bd87f31d7a3bd43eb95250e1a1fa48f4918122863c5c19c90a9032e06646df933122fe0c5c82780e7190203343fa803b2342081c893523da27e133c7bd923c996754c4a8295272a5248fc7528ef5292632cc3ef8fa520120e6c1cb83391fde47a4a768f66a01344fc26787cf0b6652327d2cf7b2a625414a939529247e3a9477a94930852106c7d2913f29da40248f4952f06713e9665987df2a62549ca94815f247e3a943ed829d0522108c70c81df1f4a542c3b594c12286)) (q (ReplayFast.packedGroup 6 0x4c9442d918b0a761f6a8afc55522bd4c967898e350a761f6a720ce41264a54ea789c7db0a761f6c6bd87f106f60e048fc91f70fbe4c4478987cf0fe60d047aa91431f5a324c8e14f13a3f21f7c98891f719c641ec78987e11db34c4414e82910fe23b647448e85251a131caa091ed29da098c3f48f911b7e0324a0181772346383c00e90789e2735ec3f8938b1e26450c7d68c9323854a363f8909b068e4a32713c7f329de3fbca8d554da3d2199c198532d85ce40ca969d2d30e193b8677085a510b6462a986c2f906be0e0aa38cec308ca03029e4c7f3202a1e049e453bd8a761f6aa26ce0f2899554e091814ea14b4fec847c173211d32b63f987f119ee32b48525477a0de152caacd4630ae1545ea8b8e84a94335eca505243a4864722936ca11196627e2a05d40b0fb5458e6bd81c92315351e75e8f970e0d4f069e08d469c9b406c7269162a07313bc77b510f84ea443aa3cc12128f139360fb87e89bfb43c48f08a8f20d240846fe545fa8be4ac29a8c57323153a9e09395058602482a721ce4321693d7e3eb83f51ebd4bce9798dc2a51b3e4494652a19c1e384a95cd2b90fbd3ad6a2b8eb51b8140ee81d87e0a04b40946df525d8fd60fd492e50bda17a471472c4cdba302336c84d4e819ad651f2926d24d1be9547e3df951ea9df53bc74050dda1ba3a02668ccd11d0140d681a8e809beb37d474052e3a5c64a82a0ad4150fad469e8d395050fe61f3c753923f26a13a9e75391a72a0a1fcc18187eb0fba1f6c3e787e30fe20be41828e132a9e1f5c04790731d22470c78b80fd22a948266429126aa0b3a9c17f82f90fba02047cfd07327f550de50a950ea13b27846fd526384c6498aa92c2f927f74fec3f8511184ea4442932c29129670d841bf4ea7a34e1f7475387f30f961f3c1bd933707021fc477a829105320a743f594b324ca3deca9292a705ca42a48c08f17213a36fc88e8173286e01ec0b78c850fbe1f842df91711f3e413ca8283309f3f48fc3ed8f9f241244d490d8e130672383c7265525a34e3a9c3f987cf0fc649941bd8299266e1fac77a886d0fd2549481c926d2ab149968d38ea70fe61f2c3e787dd06f60e04a5987e3266e1fac14e829124ca0204a3b937101fa3a4491f87e9215655443ed87e12aa6384c99d84fb0e7e403aa59c7dd0fc61fc4a59950305ce049408e93bc9d4f1fc475387dd234e0204a3b90730fa20e041af91c328e13a9e9b88ea69c9b082c1069126a4cb1f7404080fd1d864cbc7484ea79d4e0e041af87f10fba0204932907307163c268e191429d4f48fc3f887e91d4e1f748d3933707021fac1b1835f0fc2020474890731e12470c0f08f1728364abc3ed87df09d2455463b4f0990b61fc483991c322864e2c8c54ea79d4e1fa43ee838106be3c243f882eb1c9a450c03d833d215e3c32a38d471228552ce86480e91e193a9e3ee838106c61f841af93370fd60dec77a8ea729661f6c85787d71bbe4a1c1fa933b252a4d5491f8ef0a26b1d843b58eb8a397282450393c31a8d4d368f6934ca34f1f6c8d3923f0a7651da8d3c7dd0102469c3f8907323960dec17c91c2a3971f743f891a7203a472c89a8291053a4c3484d82e50fd23aac35280811d2213ec76180c5196e4cb2a3bd4770fc54c368f68839261950de0b49436a34f1f7404087db234e48fc29d9350a34f469c3ef954d0fba1fc474887db23023c5c89a826d06fe389c0b78c830fc24ccc3f193631fe60dea713cdbf198e389c7098e0f1d1203da8d3c7f12a9a41cc8a1834529aa0deaaa6c7f1230247b489a8eab04ea1fa27cfc7db1f3e0f1caa78d932a9948263ed87dd1bba48243eb83c72a9e553628193471d713bfe1e9874709f5472e3ee80811e1a05243ed91cb0a764d42a1cc2fd2871448ea5a85432245472e3ee87f10fb6020474891cb0fae44d4173937b1e2e460413a826d0fd23aac7138e1307ea3f343f58c831dfe5532713c30506f54a5694a87670fd544d6a1f9135099e55643f18e2724db1f74a30923f010211647868e9102924474936901d1f0a450c0c7904aa26b1f6ca1f87dd01023a448558f63226a1f8c8d387eb22aa4f5470951a7853e0c0c1bd51358fba1f6ca1f87f11ec6020485590731d223c34263902d1c1e44d48d38e7b029a052c8a191811d8209b4997955b24ee428c3f051358fba1fc40408f0d0fb650fc8558e91098e40b47078f63288644d43eb802520ea09b49978291225a331ca938e12a26b1fac3f887dd0fb650fc7b195410fd2197c0408f0d1c1e4a5c01385e7226a55747fe87450e7e3714aaa8dbd231d557669a913ca05b3e4c7da8291053a40b2855d0ab0fe137fe19e8dfea4ef42a41738e13271644f418294c124ee0cdc70e9010aab73d143f54ec18fb63b04a5a955a9d831fc4173954d2286486c760555ba52a384a8d3d23f0fb61f743f891cb0fae50fc0408ea7234e4c640a2907504da4cbc148837b060a384aaacd43f099e4502aabcef506f5555699d93471b8945567ea829d2aa54b4e3f992d31b7e0d848aa555387f2383c7ea8fb5052240b2aa8ce91035644fa82cd0590fb9553e1fa8e12a4db119427d52dfa5be1f8a993d3270fd54fc6495892d27e249b2aa6c29f06060e12aa5c7db263252d470955499d0a17847018d20aa8f3bd4148829d26ae4cba784c2911e1149de18287dd0fb6) (ReplayFast.packedGroup 6 0x1f7c3f093330fb552e6a5c870eab2b3f5c2b8553f9fae54fa9f7d42527dd4f36020807f0fbe09cc84b80cb213611249e652bb8fe20a7c95981f91b7e4aec78b559393ae3b744ec55919b163644711558f9b0e3634711556b966655aa836ce33196241b4064558d9d86010c87d54498b4a5122974d13f25d24a9a7d0c29f1f41562ea1295898cce1fa271bce370fb9347620f8d1caa4b0bfca92506fa0de1f72738ce710fe153766a894dcaa8f0a7caa3543b810250ea9e2d3c50fb93b6676c87dc9a3b354c68e51f3a3e61f62781ce370fb940b681687d899ef33dc3f9556daada1f5aa1cc28f2871553eaa787daa66714ec9994cc999923c0a93cc47f24f13d7e7eb8f5ea8e350fca38544da87e5132753c2df1d4d545ea8b87e2a5430c149505145a28a1fc2a36c53b0fb53c4e78987e2a9bb3554a6e555d8fe209d484a52e9a1523e32821d02121393f367e69042a13f041c84f4f6b8fc6131c7b551339c0616ac8a4550d8fd22cf49d7950ca907520c3ed54f3a87e47b423380c0a9bb5374ab887d89f6f14fc7db4fd788463f5c3ec538385ca47a43c99382a35f31c472c91af29e640d2936cf1b21b62a3c53e902124da52028f9d403012247cc7f182912265509603f910ea7ef37c48f28b5f23c639fc73e93f6a41f39849078dfca32f1fcc8cb9157067a5092ac3c7e3039e45229dad1e51cfa478c9da539d8fbe2a3c96791df1cd636126decfb906c647e4818848923153a2629d8e890bc2462c6de87f105ce3c5c8a187d10f9e55843f9939d2b0e52bc83787e0ab0f14ec744918b1b7a17843f882e71e2e450c3e887cf0fe64e74ab090a906061faca4295871e3a4ba42ba9036a73b0b9c0af953b067a14ec857939d060a0c0c3f5948501fa0204a4a818b254240b29ced39d2a0536f63ee853b1d12462c8d3815f0bc252143e887cf0fe21fac3f982e706064d547508dbc9d131fc429d8e892a2e1fcc6bd95870fb244b48fc955d07024e2489c4e899af6561c0af8e890ba252143f5830302be1f641738ea122720fc43eb910326f651b2744cd7b1d11561eabb958582be3482824c37b03160a6c8244f9b9f361faaac1cef5053e4be2ac0d0ef1e624b6c55b52378fb20c149c483030fd61b0491b54738fb20fe4a39557f85fe0e029ded3bd12bd55f677a837aaaf748740b391c2a0131fac3b09008aaf33ee41b190310fc21224a3b55779e261f8aabac779203d4f0e9e187da9cbb1fac5b58e5caae72514967905eaae3257c928895caadf5464638556d83f202248925519966a2cb45a59518a25307e40449128aad72d245a3930b1659340e3ef80991a053d567aa87f0aad31f64362865f07f2422aab1c6c32ac5559e3ec917d0d864f52ab2c7af1df54c7e3e68ef505364c7a800c7f1257640046e155638d423fe2ab0c7cf225a1fcaaafc7d10f9e53ba6ded53b215e50ec786555d9dea1b141bd83030fd5457e1478384a3e31fc413191f0a8771f6470c808728755146a2887e0a98b0c24a624d1b9ff253243824d1d8fc2347468d915ea63f0a5c14790271ff64c7c6df515fa0d6457aa93d10b1b7d40ce3f092db27c6379a896c7df225a40ca9c4c303271144b617387f0a4ef1eec3da8efaaab70c141c14ec1853636fa73dc361051e0e0a9eac7d91b821afc9b253639ba25472819d0330fe1320e88e8feca0f350fc083918aa9db1fa459e93d72845490e8ee90cb2a26285479389e113ee2844a408a831e36436c5468a7f20d24b3c9214de7956a47748659513286e28547938a8713c227dc50894811506436485d90e51ca243348338a7d21b63ca48238b3721a24b9c3ef8a8f259e489c87b8de6aa83059c90e51479fe61f6a71bcdbf27a638da772d00f1b163b9271bc1731c6d47ee87790e923f5466e330941ea7eb2f7c830ce1b20c2307c85f93f4a3cf1f6492591e6a7b710649ed4e9f87f23a7c3f5830306f554ee18582f9066d495e3ec906b24ad4ef693d895c995b368c709913d2922364c842528d90163a42983d307078a4d7aa68d4d10fb532e67fa818a9987330c65c8382a4eb1f648b5927520d53d5617394089db342346df8173229950ee3eb943b2271499e93387e09d13041c0f651e7a3ce44ea673c7d91aa6355c20c9364a9271f5c02080171e65334ea7f90f6a5cf2cdc973500da7ae40343f453398fe20bac99c4e358b56131c2f052c58fe6361c6c68d8f0f964b12992c54b0fbe073c7174f138fe23c4c9928e350f9e216c3f982f905ce0b948e187db0fd214ec957918b24ca3b746bd8cd30fbe16948fc87e1214e524a669c7f1068215f47df8f369c6b38d478993250fe235ec66987df0b4a47e42d9837f053a524e3f982f9063a524c8e14cd3a64a3c4c6698ce70fc2407418287f106060b9c3ed90410fd614ec7448e850a02411425f8d3d1db1339e6bd87f10b4a16ac9c587f319ce49947df8f5528b7516c7d65325a64a4a343e78f1305fe0be4656885b277a462a656cd7b0fe60d8c3f890a722864e2c656528da51a1f7c992953b1e9a38d478987f11af647e42d9919b228d4a3671a87f1264a450c1a087f30b7216dc946853b0fb54a3678983051d120c0c3ed90410fd63b6482253258fc24c943ef93bd1dc14c9699287cf0fe61fc41a09142aa771f7c2d28e34a64b1f849928e359c6a14ec3ed53258fe24e2c8a14f139e26))) (q (q (ReplayFast.packedGroup 6 0x4fec6ee81291ea63c32a0bcdeb247e133c0af8eb719c61fc275bceb7280537ae6f587f0a4ff3d6c1bd8cbd23f249fa6f5cdeb247e505c1828ff30606384c3ec87eb07ea469c3eb94631faa338aa0bcdeb02be077c0f0923f2afa3ec49b887e9255e505c3ec84c7274a384ca0191391a22365c94b85651ac646b48ed8e46a74b1f64abe8fb126624c641fc87d70fd645cc9d2828f06f545ce0fc829b22e54e967d893190fae42ac6df93a51d224a0c88e932f02de1f7ca2287e109d2430c3a2938b1d154e967d893190fae42ac6df908f0fb20fe43f584c70aca45f49d2932f02de05a4a2287e11f0a430c3a2938b1ea54e969f693a50fe61f3c71a94b724ce530c8fc8d02a74b4fec1af8f5aa82f057c91f957d26e21fa49578fb11bd607848d3946306f6510c148829d0fd632b467193191faa1f5a656ce13292232b46cb93229f6302047d84deb8fe2057c0ef81e1247e37ac709913d29220c14abe9403282e1f5c0438ec31d6e443c06087e923da09cc13692af07a221441e28d39274a4c743ec84c7291a1c1489d8d290cb634143fb53a58f9e1fcc1bd8381197a0d7c99793230316377409093fa9d6f0f4c9b887e8a82f4a5ca0b8fb19f6249aaa01c4fb195a140a6f5c1e11bd6175ca0187d726323adc77a926aa80737ac3e787f30ba21fc47ea87eb0606510c7ad8f5d27da4cc43ec835f27f6048404387e120e6062c2ab8efb091a15c27eac5d11c1e057c0f0923f1c963f541fc88550fb2469c0408e9d26e21fa49578d3128064e9475283d3218e506c7a68d891b3d500e3ec90ab27de500c28887e09bd71fc40f0923f19c6131c26787d90102510c74e944d26321fac3eb8deb197e1fa480e92990e8a3d3480787e099c7057c0ef81e1247e523467187eb1c964e6c7ea83f907de0fa41fa8d3b0fb21f5c0408e9d242a47b47bd9181203a32fa90ac29d05223bd490a87051d5634bc6a087e904ea443c6e790190fbd338ea46830328863d6c66b957d06f61f6465e91f920f6338c14d83e507e20fac3ef87d7298634fc382870b1a821fdc8819107255e13bc79b4d3fa3da426a65cc30319ad34ce27d85031b4634caa61d1f90fbe0d141a3938b0fc20d8c3f991f723ea4f4ca618cb89a9b19743cb8d4d0e114e3665894029c3f4abc28087e9203a011c70f5235a0de1f827a2ce531e8a51bc3eb8e0f295552ce6df828f2965562613a9588a2af1fcc8ab923506c64e326a1cd431a7d3bbe3ee908d1ddd552e9f98dbe9f3b073c0e49278a96b2d7c9da5345860a21549a254778b7e1fca93cd27901fa3c4aa41cc9303153a7670780f71f6a0a7c74e5279a34e1f7c3f0854b0fb649e47eb95592a7e520c3f4947729ae3c4c3f89295296a384c70794491f3a552c95187d7024601049e6818b1c66449467c8c99190a1f2c71d87f302fe49948e692bb0fd63f548aa829d1e2e0b8c71e52798fb6469c3f094770fbe152c94a94b51c26383c93c85110a123e74aa587d71f26126c83a85709f273ed49f78f92a0eb469c3f087db1e2651dc3f887df0a964a54a4187e91f3a552c3eb94b51c264a8ca2492790a221424aac90751ab61e646af8dc528d21cec6d4958b212e1c3487d91511a5a342ca0c5075a34e1f7c3f0854b0fb640dcaac8f1328ee1fc494a94831f3a552c3eb94b51c264a8c8558e0f289249e4288850920ea3714a348da9024601040c580c9205a551c227936d29c941d63f491a71b363654a22907523da09cc1368ff91ff61f2c89f86670fe61c348a8926523de35ac81254838fb6469c3f094770fe21f7c2a5929529063e74aa5910f0fad520e3f087db0fbe51dc8d3854b1e264a54a2492a72152412c22d9305290542f693890bc9f3b38640409036a4f31f6c94a94b5232151dea3b8f1299030c148a38c811c2551de8d394771fae38643f092792a9f1f6c18187eb060a3d8c7f992a12322553c7048fb51f2614443eb93efa7de1fc293cd1a728ee3f5c70c87df0fc2152c3f8944924f245040f68f9d06f6510c998838126e242ac14e82911df61fa470884911f6a51b483b95031c160e3c6748c9f18e6390283bce0f0fd64abc2748c76a4f31f848d38fd7289238642a5923f02be0deca21933126e242ac14e87eb1df61fa47088491255e3ed42748e0f18ed51dea3b87db234e1f7ca2187eb0fc2152c81b857124f20c14a2491411ec6392c193926f1f4e3fccaa78e090a223f543eb829d011e1fc48a18f171f6a42a48168e1127de412c75d907703163bec22387991b8204843d795250fe549e68d387df0fc2152c81b944306f64cc43f5829d052249e43f494430fd6469c3ef87e10a9651248a08f631df61fc497482e509d244d463b8f1724de124c70890711f695566aac9036a4f3469c3f0854b28924504a2791771df648fc28892b1206e15c49578d870f321dac0409278a8ef469c3ef87e10a96169483794770ae20204a2187eb2b2e17543ed8e89249e0dec99894f9053a45dc77d93711a4214443f492b1255e361c3cc876b24f331dc93c926f09263ed2927c5d501020c147f992a12322553c7048fb51f2614443eb87f126e2493c9f754f9a34e1f84a3b8e890baa510c3f5854b0ae2169486f8f9d06f64cc41c087cf22ee3bec9b887f30a2214243f4838b221a4d0ca7c936125624abc27d8d2b0ed6366c27383d126be454c6a29150ab2f) (ReplayFast.packedGroup 6 0x48b63eb9419053e1fac3ed83f528321f5c14f87eb1c3248b480b85e726e21fa2916d41905223e441e587e904c20f1c761829d245a4c6aa0ccf130fb603f4a0c904528861faaa0ccf130fb603f47b18e13060a0dea6cccd9928314e7e9cf87daa247070c98c53a181fa4e8274ed0a922854a4e0f79126a52b4a543ed50a39c323f5c0634eb3818e3acc85192929f9b3f3474e5295a52a03f48919141288652a43f5807f1ca61f5aa54cd391c063e743f980fd224645043e694a9209e510c7a28ef521260324a799311233649e2849cec326ae4b5c8494f4581fa448c8a094431e8a1faa891d1231f461f5c99b87eb0ece0fd4709533786564cda7d1c32b06f601fc0af8fa3224634e47ce87f301fa0a7c148829d1f421faca0792d7252a1f2c3f092790f2e38248838f8129ae1fa413a8dcea9af535c2f28faf23da4c5a7d1c32b0701503e69c8f9d0fe6070c3ef832f0f961fac3ed876702be03f491f866106d606c4a078ef525ae1e5c3ba9469212a09d413187e91f22179474e9112a81f0cac1bd519b8fd634e47ce919b053203f47a29140a33703f48a08d390fe61fac8cd940f1f461f6c89192a11ca61f5c03f90ab23e53e8e69c80fd22821fac8cd86612afa0e040d887db0ece3e8c3eb925d0fd20b94aae4fa380fe3e8c7da540f83861f7ca0787da992f3c549118df529c6325c72c4e4da00a3934a9b527f8cc60fbc2668f0b8a7a372a848d53f0fb934267c7917ea77f1f7c26e93be998f48fc0af92aea01b19a432d8f74a9f7276409f89d6a3834b9c87987eb16d247f49e88b612a124ca487591c121e22f8453e8e57290248f45088b5d1412281ca7d8b4702a205548068b30a94f288479355559d8613faa1dc7dd28763c32692c36b0606457a952c7dd1fb6202c82c4d318fc607248a44e779e4e39dc51193e3142152d66f494b4a26f44dc3ec4f0986c60e0289bc6c5226d4a7e846929eaa9b4ee4aa651618fc2152c2df8efa999b27e48108cb2999f15548984ead9a721f6413a87e904e63ab46678ccd23da4c64a1f916123d24ee433391c30672338478451619caa1fac7b383031d41395632f86c51ecd54b67098d971de1399691f853b229544162f79104a81f14eca074e019e460dac3ec8ff30701378e87091b91cd235dc5428edb2176378c8dd91c71c0239944f089f7142e3c9c5408f1b1e5237b459a8b4b21e654b2882c799220954b6a968cb31caa45844bb53919fae469c3ec8e1908424e42792cf250fbd34e607e9318a3371f448cd541fa47e3b92756c7f3199e33348e1833d228547ee86291dd219643dc7308dfb142a3c9c5438e6b13f22844a408a8321b242ec8728e51219a419c8e4906914fe436c7949047166e4344973920f23f638b673591c920d2477c78c9021151d56067008cb3239241a48ef9580a91b152c641535b8fe242548a191ed06824d6a98cd31903d940c67ce913e995b0f4c27d4e2faab245f271ad5890e094c66718913ea4233bd49084e319c621f6aa0bd1b1206d40ee2ab903a9c6338c43f84cbf9c1e1f64a55807f197e3a72842d13d29224212718ce31282e057c0ef81e1247e4c6480e83271d4a0b9427d85010fd23b0c1e587d71c6a510c84c807f06f61fac13680c9197e0a448838e9d0fbe13a463b4e3585ca1fa480e84fb07961f5c7528ec30a021f743ec8e350fe64cc41bd8381295e32f41af87e123863b74717916d206e3d948d880c904da0d3c7df8cad0fbe12348184e358fb20b943f483cb0fae3a94761837b070232f42638e35291a1f849bb85b323861f7c76e81751fd20d3c7165319a30248fc0f081df02be505c71893190fe63ab4a2187eb04ea1fa4a0f807f0fae0fd41e59402a83f48fc0f081df02be505c71893190fe63ab4a2187eb23da09cc13a87e90cbe507c72592af1a7234c41368263254a3ce47b38d2509a255546e98dbf0522529c663837ea54b4a941829556aaab09cc3f582750fd2197c8f68f3926123af42f1947d1b5633f4aaa8d090fed3ab63ee87d9228e0dec77a8ead225e4244218918123da09cc26392389d5b1f648a3918106f63bd43ec91ed04e609d413687e9098e38d4957902726125234ab48ead0fc234bc36a8d3d0b661fac7858ef90fbe49fc7b78fdd20714c6698c8e3103be078493292790682450a932c7d90fc2131ca46938b22854c660f0923f1d6e0d8c98c87d924ca429c7f194af1f22320298cd14707013ade131833f06b938c6a0b815f03be078491f85d10bae1f3c3f887f326e21fa49578e31288649943f58eb71e2e450c7c883410fbe49e42748f4d1d3a31da75bd23f03c2057ca0b87cf0fe6077c2e885d71c6249949b887e90fe2407419384fb06f652bc84c829d24f2098ca934e31a6e21fa495787f10fba1f648a3933106f60e04abe94af197a0d7c97c87e10fae38c475b901d238613ec76e8e2f22da40dca528f65236212341368cac9d6f1f843f887dd23023c5c8a1826d1b7e0d0403a87df20de3b24818848d195938c63f887dd1d4a54fc7189142a84350848a3837a9bd7423c6e15417a82e1f64a2187eb010237ac0af81e1247e3adc98c87d719c63f543f84ce3a47e057c6f58eb7099e338c3f85417a47e451c998957d1bd6133c1bd8381197a505c2e887cf0fe21fcc75294af06be506c8c08f17228649e46558dbf215248ec3eb93d3211e)) (q (ReplayFast.packedGroup 6 0x12ec8d34d0990b2469a9e4c4c3234d4d1e26391a69b4f12548d350158982469a9a2c857234d4cee20f91a69a7310648d3506d8842469a763c42b234d3e4623991a699d311ac8d34c9d8916469a64fc48d234d4a1e23d91a6aa0711d48d35557891e469aa47c489234d3f3623b91a6a95711bc8d34fc3aaee3f0a89dd57722754a86abb9138a02f4ca49da4c8399061f7294ace03271e452a9e7d1a7287e4f3a710c2e71c41402e02082e71c425322a26d1ed21353586abb92f89c435624710522da45a469a9c6d1a70fb61d9c1fc8e12a11355dc84491a69e8f0b9c7a35585a23a5612758cf971d614d5e29d9148aaa70b9c02084eb2aa54c9e8d38e0f07f24c9aaa9c15f2aa540bea408e7514464f8c8e4558da6a65632987d1ed05ce4602791c7dd1fda0e04998911d035645da93cc29506f54c4677a837aaa9355dc8d387e126ca41ac2af8efaa8b747b4854909aa3eb0e2c1c051f7a3ee47d48fc87df220e516c79b52b5820e4c62760c38522be3b02a21c7af23093d2e0839318a9eb55dc8d38e19211a53d48b555858a963a42690c36307013c4e8d38d571ab23c82916c7cb1efd4e86abb8976a34f1f64abbc7db2aee469c9d08fd7245a057c07e9141099e3a229d0d3a10fd248b40af8f131a421fcc07e958522823d2c70c9443256a1fac3e79549098e197c98892791e464c3c77a829d205e4d5c658938d1b7e383c6e991131ac23af2987d30f06fd4c467a58e19245a057c07e91410a763c4caa49311289a384a988cf13245a3bd414f931126ae03227a5d22d28861fac7a5804120161f5a7a5d4430fd648b40af80fd22823a2429d95851e26469c3f893b705ce09b413184c7228655647a59295202e4a8470987d729563f3403f948ea52b4a54a21922d2b0a03f49d087e91e260decaab83811c16540c1489287193e32746708ce91f2236fc3eb94b10192025c763906ca56b48b48f693b6a7434c149164f139e2648b49d080fd289d4e869d08f130bae4ad29d0cf130fe24a5491683052a06382c19293a1228214ec98c8e03064234e469094c126764d148a190151b4e42129d0c0fd1e253e3e7c791b69a7348b4789815f1a721f7c9d0922d1e261fc494a815f1a421fcc3f0913305ce0c14a8191a7228653049a3933b21524f248db886d1a1134e67898305256a1fc494a922d02be03f48a085d71a72380c17395031a421fcc8d391431d3a530499d819b22e2420480852b59e2655269168d210fe6057c07e91410f9e14ecaa451c19aee39445428edb237242ec83390e51e4e46f45408f1b25b24702916d3710fd248b495a9419053e1fac69087f30f9e1f8c7af943f0fb652ec3ef9141198e44d426e84e9247e1bf44368ef5218e133425e8cad1b124ecc90b91530efe182c8b4522da56a34843f994191ebe50fc3e787e3245a0a7414f87eb0fb652ec3ef91410fd2331c89a9279247e3bd49f78d8921563f8c7e6945ea7df4ad469087f328323d7ca1f87cf0fc648b414f87db1dea1faca5d87df2282331c89a92870fae137491f86fd25624fbc2f28fcd222552ee95a8d210fe650643e787e31ebe50fc8a0923f0fb64c6437e86fb053e1fac0e187e11c96144428494bb0fd2431c8869311240e48b40648ec32b1a13fca4485e51b56403aa5dd2b51a421fcca0c87cf0fc61fc47af943f2632070c3ed9311240e48b413a94baa31f1fa48f693609ebf4ad469087f328320a643f8886d053e1fac77a8f5f23da4d8413a87e89ebf1f6c95a8d210fe61f3c3f187f101fa3d8c9168f5f212a511e80e8ea5288d4ad695a8f12a8bf517c8c7500fa5ba403a90bd01f226a485a807d00f0fc14ad607e92b51ec61f6a95ad2b528320a7c3f580fd284a1f7c89193110fc2553c9b887db28161fa428490c6aa9f1f8469c8e0301fa48b49b880c92a9e1fa476192af09f64434998911aa84b4ad407e87f1245a5064a1293710fd24abc26e829f0fd60a6414e82911dea34843f991a726864ac488685e509f63b0c84c8cb11e7236fc3668dd3257e1e649ac87daa84b1fc469c8e03234e3a949b891431d3a1fa40cd8e8d218d4ad63ed8d8d1b12506407e829f0fd64ad4a1287df2246403c3f05425a8320a7c3f580fd256a3d7c69c8e031dea34843f9942509ce138480d90051b6a53ac6dc900321521b7c98d8fd90fd20fbc804501b9b1a362469087f3234e1f842a59520a00b506414f87eb0ec21fc407e92b51ebe48b414e8ef5200a443c3f4901b1f9a0fe465f91b51fc54016a0c8ef5053e0a643f58761200a1fc495a8d8d1b1234843f98ea5242e3d343f493430d4a4c24965901e9e9b1fc402182751e9a3f3480d8e4ca84b1fc428192af0fd24c6ca1290a903363fc2802c7eb0cc60fbc8024d219a423e74abb4d219a421f8c07e8d2120621f8a690cf131c623482a32c0430189405e18287db0a760fd47094d139cae41945f093f4a45b01fc9164f5fa45a481c8918d391f3a1fcc7af93710fd13d7e7b191a70fbe506414f87eb0fae0fd414e8ef5250e179ca158f5f07961fc43b0876b1a26405ca328fa520fe10cc80e93bf289e3af475987cf1e71481ea0c829f0fd61f5c1fa922d1dea469c3f09279262234e47b18f9d0fe6481ca279141283e4a649b887e9262a3a8c8f680c6a40f1f5c1fa87cf240e032492980c70fe23b0c3f48f390bce505475e8433202d) (ReplayFast.packedGroup 6 0x3ec691f8e311d09323e9a38c8f0fb63ec49ca943b1d2232347fa93830fd634bc9b887e89a5f1fcc9a3853b1af6323c8138d2f270a47b497d90a1276e46049c790fd201e481c28082db0fc21f7c77e901f0dba465a9c2c7051ff247a49c253838fb64d1c64793ef26e21fa4813865f25f61c129cac7db0a764d1c64793950fd64fbcab48e1321164e0c3f45395a68e1f6c6478d610fae3ec49ca93771eb6470ca6191429bd73f34a558eb0a72b41cc6b087d702424e540c54c8fa7661fac1818ea099bb1fa41e285ff29113bb670787e9017e02dc05e8f871dda4c9c8938cdd19aa323c6e154eba9d61fc2a31d4eb0fe155963f08fcd2ac953aea7594630fb615946f592a121be0c14709923f0a763b526f5c7db27de1faca75938919ad53aea3187db0aca52143f594eb1c0a45f2a75c7db28c61594a4287eb1c0a1f6ca318565290a1faca7590990ac64a846b09207201e1f5c7ad8caf1bd6375c6ad87050e1647a46958d4127124fb41bd828f26e21fa43338d1b24d6486c80e82d328f2550491f853b0a3a4d3aaa0c7e109f61404679954126be45da6f5c7db28c61594a4287eb1eb637ac8f68cdb1ac21f5ca4287eb27da440c935869d28f24d626f5c7db28c61594a758d610e1649ac38294850fd61f5c8b991e91eb64a849c493ed22060dec333828f24360b4ca3c87e129564d9475e8dd90fe636fc1af8deaa8f30da4a3c8dc2aa671f849359173031649ec09481212a6542663f1853b1d09406e0839244a6b34d943f055419a5234f43fb54eb8fb6518ca7587e30a76545c3f9918b1af61fc4a4a93ad0fbe0d0486193e7293a55049fd54eb8fb653ac9ac901b0fe2518c2b2856321324fbc80794bb0fd61f5c7ad8caf22f6437c1bd8cd72aee32f414d8ce929563f343e593ed1d623d9ca09921b203a440c75294c90cb645dc9af851d29a53a96043901d1c0616fc89987df247e441c7529445236603128bdd38921331594a3192a121be0c0c84c54eb8fe2518c2b287f30fb653ac19e833f22f64a8477a90df06fe0c141c58e13247e4d5a8bdce0f27de52ec3f587d71eb60d7c1b093d32092370c84791731b7d41263eb93d302520c240fd904922f54d3e9a791489bf31fc41318e711b7d53ae3ed94630aca52143f594eb1c0a3582a75c7f121361594a3182631ce21fcc3ed94850fd63d6c1b08dbf211a0d7c8a187d7211e470a9acc7db0aca518c9ac87f329d647b46fc923f1b6953ae2b2946326b21fcc8c094eb2999406e3f094630aca406c3f987db200a53ae91f8df923021f6c19387f128c6437c1c08d6124d60da43eb9479238537e63ed87f128c615948f687cb290a1fac7f98e011eb63814a09837b06d2358465587d727da486c8e1826324d637e290dd1431e2e0ce46df93d3211e486a802c7f3200a47b46dad4630aca1f2ca4294cd0fd60c0c7029413066140163f99181299b1fc4a3185650f9e52148a487eb1eb638149358369035635848e194cd0315406e3f087db26b33d7484cd4850fd538be0e79318a34f52ec3eb4c838ac6320cac0d11d25194e869d09581234d403680691a6a84350848d351fba74247ea716d3a11c5955deabb8e2e9cab39548d34ccda7423332a39d57728e5325e9d08c96a26f55dc89b520fa742483a6decdbd234d4ef69de91a69ed73dac8d35579aaf2469a936d3a124d948deabb9236a68755dca39509fa13e469a9ced3a1273955ce9d09572a4a349448d353dba7b6469a8a3d147234d4e269c491a699cf55dc6735563aac6469aa68d4d1234d3a7e74f91a6a3cf55dc8f35567aaee559a68ecd1d234d495eabb9256a4874e849215275aaee49d29ead57727a940ce9d09033234d379e9d08de6a8a351448d35571aae2469aa4ad495234d55a6abb95689bfb4e846fe4cb3a74232ca730d3a11cc1432e9d090ca9cc74e84731505ba742416aa85d3a12a1550aea1591a6a9cb53948d354c7a98e469a915d22b234d5216abb9484a84f55dca13534baaee4d2aa45d48b234d528ea5191a6a92f55dca4b511b898e469a691cd23234d5076abb941c9dd34e847744e6da74239b2a3ad475234d514ea2991a69bdf55dc6f74e159c2a469aa37d46f234d345eabb8d16a7bf55dc9ef5393a726469a924d249234d4ff69fe91a6a4bf55dc92f5369a6d2469aaa7ce15234d4dd69ba91a6a6fb4df48d35365aaee4d9289cd57722714b2696491a6a5834b048d352dba5b6469a934d57724d14beeabb92fa9a2355dc688527ba4f6469a981d303234d4be6abb92f8a497492c8d3523baaee48ea920d241234d381e9d08e06a1cf4e848734f19a7423c6282fd3a120bd39ae9d08e6aa0bb4e8482e5063a742418a860d3a1218143b69d090ec9e634e847984f2da7423cb287cd0f9234d422eabb908aa0d741ac8d354259c2a469a7e8cfd1234d3f3e7e791a69f2b55dc7ca4f499e92469a7f9cff3234d3dfe7bf91a69e7b3cf48d34f699ed2469a7b8d5771ee13dd67ba91a69f0755dc7c14f6f9ede469a7b0cf61234d3caeabb8f2a9e433c848d34f05aaee3c1277ccef9234d3c06abb8f00a01f0fac8d3520787ca469a8bed57722f9517e23691a69d9f3b3c8d3516baaee45aa7f1c4c5234d42ae36091a6a7df0fe48d351538d86469a90bc6bf234d4ece36291a6a18f0fcc8d354bb87e2469a7afc499234d506621891a6a103))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47e2999d3330fe152862c98fc29b271f6c9a38d93290a1fac3f89395278e0c1429d93330f9e1fcca508f5d2469364e6c987f1272a29cc87087db0fba4d1c61d89ef278e0c1429d8a211fae4cec7639419128a1f5ca6f944715da3dac742951723161fcc6bd8c4b2942557c81092c11dc247e42d785b1198639a48658ab71aee27848dc8a8513ee419c76d8a1721763c9c8728a811e363ca482392e7166e43446829103255e4ac427384dd0ae615eca48916d125a481c64f8e4919ae257c3d08bdd20f647447214d05956e1f8481094df0fb629cc3f889ef060a1fac9f793b30ec2502ca01913b28d64ac4761901d0fd22cfc13a8d0517ba536c5938da1278a46ac8ea8e48a9b728847348d77150a3b6c85d90e5142e3c9c5408f1b1e52411c87091b920ce2cdc86887db16622d1ca8c950921d643c453e9481142255fc74a4d058fd234143f593b327de1f843f986ff29b608fc7c3833903ea07dc0f9830f1dfa4f048b38fcf1baa14646c1851b23ae1212a23c7f1272a1f747eb8e190fb614ec71894470fd64fbca018ec3266617449aa907904e60302a23c7f11c624e543ee8ec70fae38643ed93c7060a14ec99987910ba24d5483c8273288e44526c9c7db0fe24e549a393c7060a14ec6cb876b1b2638ac8b687eb0a024ccca4a9350a78f1f6c29d93c720824d1ca4f87eb1f621f3c3f88303271652847fe906f1fcd3ec699987f0a93f1f6c9f78e12a0831f6c82093ef0fd65256a4a8cd6aaf33bd41c151f9a3f255e48c553518f9e14ec9aa94a11c624d427f3c7e11eba1fca83dce6b14421f6c867948114fa43c487595091666546c87791df20d2472482f958f246136166598d84a7174d1c3ed8e8919923d7c82053c7a72a1fc2999d3470fb614ec7f99332a133028c8838fbd04da3bce14d8ef2a69b0a6c1bd546584ea5192999d333269a40749ca87dd0fb614ec173850109f633cc2f08d3d05ca1fa416d8d7b21324f1c81d938b0fc252bc95a837b07021fcc77a907b1fce409c7b786d521114e2e6bd938b0b56527a9e3d333269a0b943f493950fba1f6c29d85e11af6426481b933b28324f1c3f085ab29414f1ea5792b521be4f1a999c7db0a76178499985b30fc252bc3f9534d8fb614ec2f0934d0fbe4ccc2d987e1295e1fca9a6d34d272a1f747d89589066247a473787eb2456437c1ae8273211539be7d89589269a39bc7ab87e92796437c8f55589a69a0d748f682732b1255f4382534da72a1f743ed834706821fcc9a6946f0fd60dec98f958327c14d367d883312afa4d348d453c7a78e409aa6dc7f3054a536a664d3950fba4d1c76387d726aa0524664948b05ce14ec718918b24661f3c3f987d11c323b443f58f3324f6383c892956123023d3c6de8f510706524c1118ee719ed49ee29d93471c62462c3e787f3227644f42c787e106c64e543ee853b268e38c48c5858f0fc20b9c91987cf0fe65064ab0914323023d3c19e826d1ea24f0493d8c8523313b4617393550a764d1c3e793ef281644ec82094911da24ce48c791809da31fcc9ca87dd0a764d1c718918b0b1e1f841b1876b2466506499d8ed122ae3a3c18a8efd068237543ef8dc5226a4a648ae4cc99d4e332476b94b10fd64d4c37986ed0dde4fbc7ef54b185ce049c7538ed723021fac3f491ed27664d829aac53b272a1f747f987cf0fe61f4476387d7268e3ff49aa82e7291654ec19b833129620c4c8f4814f1e8e3a9c6648ed723021fac9a987e923da4ecc9f793611fbf51f46b590889e8f4e543ee8ec70fae1f443e787f326aa52c4a4594191c324d1c7a38fdf19223b148148c951e6638cc3f58e0f18e64ecc89d94270fc2458c1b1919901ba0364815512daa9647ea7fed395268e1f743e7853b1fe652843f98ffd0fc23b242d2854b26e21fa495784e92a5a327ca5283809ffb1f3ca5787f2991f47248098cb299872a341a0857d21861402a50c7f30fbe52843f987df068252748f891432136407416d91c304da48740bd8dbf06c2330c7475395a72a14ec3ed53958fb64e549a38c8f0f9e1fcc7fe912d1d120b9c70c9143067a506c8c58ee1275a1f84a3d94d4a8374e5464787cf0fe60b9c8a1833d2152506c70c912d0fa238c42e8953b215e3c349ba85610fae554c8b84ffda72a323c3e787f30fa23ff4abd8e310ba24dc43f48ff309f6500c784837b07024cc480e8f8525da1d1470793ef297632f475b941b22863d4c13687eb0fae412471b8dfe9ffb4e5464787cf0fe63b0c9a38ff31e121f84abd931126e20dec1c087e9197a214495794291ffa49ac3eb94670fd64fbc772542989d213c43ef94291e2155ee9ca8c8f0f9e1fcc7f98f090fc24d1c8c58ee11af64e2cabd9142a8cf4fb41c0835f27f604840c58c991e653d861e58f60aaf740743ef949d05b655ea9cad3950a761f6a9cad347272a1f5ca338d7b256a451ca8b87f30fb652ec89e837b1a423bd43f0858f22754e56a338087272a3a447fa87f31e1a04a49bc90731af6451c77e915719860a9493c8381275a36fca619334a72b4e543f482e528114e56043939504e61f6c29d92af1ffe1fac9ff94671af609cc88b93ed298647dc1ae4fff8fb614ec9f78e132806451c89a92791ffe5084761935d0fbd519ea33853b0fb5519ea04907928cd4e561739408991f4d1c64785e10a761f6a647d347191e) (ReplayFast.packedGroup 6 0x1f5c7f5949913de1fa459e920f21d65424ab58b5d247a395c87a8be320ca4eac5ac8de9168643bc5968e2d27ae4fcc7278ee51dbe007c73280c7031a4532aadd3ef1aaa35647678ddb227645aca1f8e191fae3b1c3eb8feb246a030476180430fd22cf46b687e315de35ec89187e116d247f451094dd23ba432ca1f8ddb0fae3fac4f795131aee251496790f71cc227dc50b8f27150e29cc54090d927c649b486990e5241e435482392e716c24ca472890d720ce434487993ef1e8235646a894df156a556ca84956b16ba48f47f190811cae43d45f1906527562d646f48b4321de2cb47168b27164a4f5c85a8e4f0bf6181c772939f0a721dac82983a91b8935b629d8eaea6034d148b54ebfa7e6417a9c0c66724594c163f8955f1b263b54aab9141287e141c2848511260a37ac7b393710fd240348869380a60b557c6c98ed51d8e1f5caab9141287e37ac7b3900b27724c143f44e219c424b1a80ad43f202a4502aafd55f0a963c7c7018efb0366364c8a0943f2a6a3d6c3f54f1d9ad2359c78e555f9f72364c8a0943f2a6a3d6c3f54d298a9634a4a1e4f1f9b2645229cbcd930fc64e5c70a926b2292380c8a08d312b0e1f7cac28f1f1bd64fac77d938926613c7e6c987e3272e385493595870fbe561478f82e50fd245248a08ed52abe41cca758d610fae15c4090818b193247bc386936123d2199c3f58f330176426c9dc8395066947bea0c91ef1d7e4c0477c555f85a6470ca6a835f07013c7e6c987e3272e385493591491daa35bc78f87f32b0e1f7cac2955f1eda1c346b69073259a47d2aafd55d0fd13c7e6c987e3272e385476a8f671eda55743f451f59b261f8c70a8ed5272e3db46b78f6723ea1fca6b7d1ed230147d66c9914923ea450a6b6ce0329d647bc2b88ef91ada35ba966c3030fd64ecc9c487eb060a4b3478f4daf993e3d7c6d79268a03729d4a758a729d5f140c6d184fa9af735ec6c98eae9af748d43f88d7b20361fa417291809af7364c91f8ed4a0371f6c91a92af1b46406c27d518b8b763dbaa8bcda30a053a164fb8a169ed728547935447a152426a91ac2730fe147e613987f0aab74b6c8ee90cb259e251487b8e61156a4f8c53990eb241e27bc9108feb19661f5c4fc937d151e489a664c59322d54d5691f815f28d54f463b39506a85f55aca8c942f27a134a6a758570a76b38647eb80c09a6748fc29d81e2a6171c0c37c92a098f3321463c8f32a37b426413981071f5d434686891bd26162cd26d6d06b1f8537b6a228ec31b46140a912d1a71f854c4e9fe92e72762552c83d512da7fa44b2944d289259e1f7a9f2d3e5262547fe8ff92251edd42de11c90b29b774fbc92b5353a6a636ea69eca8f032a2a32731cef10fc13f863ed93ef1dc945fe6c987e29b633ca486a8ab721e240bc53e52559b7e4fa46e14f9f928a47ea7e2c9d913ae564c7e250859b26452271fc28f1c7d54d69f793b322754c4613980c69b331fa487d8d9922413e3e60b8c150f721e047c75397a7664e5c9884f85a3da4602979d43f22814c9e3eb87f1264e09d409092f29b47368c3a293710fd1368e80e84f51b463e14a9a87f11b264214a5d93ef0fae1fac8c0914306821f7c75c8de1017e02e48d287e121224fb4a318f9eaa6b1fc47c28da3246230ec27c89ef09ea40744a28a211b2643145778e5123024b5ca04955d1e2e450c1368bdd167a4ff41a091dd0fbe2a34865902109c2139c75c9513248628547938a871db6435c869906721ca46f46c98aef144242147f994bb240e4fbc80787d70fd62daca9a92551b623d3ca57917f1f7a1f84ac287dca4ab364c3f1920324aa3f826d8d3fd246236bc6d88c4b1e9e52bc7458b551b7e1f8455a93f30b7e398ca774fe1a40646443f090b106c63f84760517f8a9652bc3f04f858fe2364c3f18f85203a46048bf93ef0fd652ec3eb87f31b4613d427b84f925ae09b49c48d3d010e42dc6f68f6928c23d6c998937320223a446db9559232236b46994deda7de1faca5d87d727123a848c091ed2826486a85bd3ef0fd652ec3eb93891d4246048f68da72826486e3f893ed1eb60dec65e921a9a7b368c9188a21218a13e44f787f11b26407478b918104da4ff48ee90cb2a2628547938a8722fe4fbc3f5827325ae4e2475087f324e2557459e87e9183e2f748f68f8516d652ec7288aef1bea30ec27a84f70fba29cc54090d921ae419c69e8fd71b4e25147b3860d18963d6c1bd8b271cb232f48dd8dbf27e24fcc87b90b71c5a483c93690e921aa434ca848ded208e55ac596951925ce2d8c5a18c7126522d7c6fb93b52b2213746f28a8f1e6134f63ee8d930fe640dc81d8d33266234f48088db71b5a464269ec27323da1f8c7018d3d0ae651847c58f6722fa3bdc32d8d2909de3dba8bfc4f509ee13e4a0150118fe64044436917ea50340849404e89a87e448aa31c54b28c656528c4c6cf231154fea9f87dc9ee73dcc3f150098fd64ac49f79008aac34e846f44c6d9c32428c63680c0a5df0284977511b97a22f3c15492710fe54a0694087deaa632a3c2bc8a8ca05f433c8174feb80823faa999d4a5070536168ef90131b094f1e70c8e90a72b021c091818a9b27364c9ca87f0a78b1dac3b093c49b271f743ed8d93278e0c1499987f12a62446c3e795611d121fcc9aa8cc91c623bd4aad87db0a76)) (q (ReplayFast.packedGroup 6 0x1c326aec7db1aba364c3f14d5d9aba1f749f78d551ab23b3c67787e124b24b7c9e34cef9aba1fc49528e8920b21f5c70c8cef226d35763f893ef1aaa35647678ddb1aa23574a2c94732ab61fcc3f08ebd1b764964a1f93cf1e724d12a2ccd5d28b24024ab493710fd140269f78d5d1f4e1d9c7258d511ab230ec8048c4b29de3af460f876b1aaa3b3c6ed943f2792448c3f08f39218e14243eb8df7280a49326aed3ef1aba1d9c3e587f328e648fc7094d5d989630ec9f790091aaa3564a778d5d247e057c7d3876b0ec2392c8fe8f69268654d470c8fd719de372c9b887e89b97360c6a88d5928b23af46aa8ecf1bb6395432f91ed2142372c8b391c118ef4264a324dcb9b06185c3048dcb09fe31dc71484ed1b6e45a492551c1a2ce42640628ec309fe447c6d58c76a3fb53bc60f81cf038637d43f08e590f5e3e3c6384d5d98764024a778c1f27de35546ac8ecf1bb63544a398df51cb231c460b87b32ab61f847c793011b764964863943f279e1bf437d8e190fae35fc88780c90fd23b0c3a28d5caab7364c0e19148a8e7364c6a88d551ab2073c69893cf1b761f82a2ccd930fc635546ac8ecf0fb64fbca2c92590fc251cca1f9122a4b33f348b554599b261f8ca2c87e103863d2aa2cce191b261f8c3ed8d511aaa35647e68dbb287e54f4a3087f30f5e51643ee92591d2151663ed8d931aaa35646a88dbb287e4c0476a923f1bb63864a2c8ec327de522ca0153118fe235fc9885009a012556c0e18d930fc5556eaad8d930fc5556e3f08fcd2012556c6aa8d591d9e073c3f987af23fa18e43669164a3fb1f847e68d551ab23b3c8fe916b27de1f6a8fed1fd27de1f6a8fed1fd1b262bbc55a90091c0635546a887e1039e1fcc3d791c129ca2a3ca6e91dd21963f5c4a292cf21ee39846fd9221142e543c73b8a871db642ec8728fcd1df615845398a811e363ca482392e716c243848dc906721a243cc70c90c70fae4614aad8d591d9e495c9f587db1442384c283850f244e3434a848b3324321fc2771c0431dc64b4290ccd591aa2537c6ed91bd221e2f7484094fca38340240e787f30f5e380c7e68d551ab23b3c3ee9259238245ac70c8e90a3834fbc3ed5009a012364c3f150099e9640243f88d932ab635546ac8ecf1aa247043f091491ed248fc0af92190fb605949f78d612a6a3c043eb919d2a66384c6ef8e4b0ed642c290ccddb243253d48f88fbca4333da48048d551ab23b3c3eb8d610fb553d65398f691aaa3564a7a94730fb553d6a7a87f11bb6556c84c94650fd247043f08d9325ba041407d8f6922924024a6e91dd2196251496790f71cc248843ed865f1b262bbc55b94dd23ba432c4a290f71cc237ec50b950f1ca2529c54390cd20ce2a0486c90bb21ca434491f8bdd1aaa356476793ef2a6a4224a2f870d23da0314761921927de3b1c4f7923f29ba43dc6ac8d5129be392c70994910ed64ac47118a8f1966057478d8db1208e4b9c83d90b52a3a34d46e8910d1a0213fa8e0cd551ab235447b48dbb0fb540266ed8d511aaa35643ee8f6923e2423482c87e11b761f6aa7ad4f50fb64c043f08d930fc640243f892a519dd40266c987db26021f8496e943f27de35546ac8ecf22754c067e69300a9eb53d47e693010fb553d67eb8d551ab2364c3ed9473287e53d43f1555baab61f6a9a2d0a31aff06647df50c79aaa35647678fcd218e3b1c8b5555baab6364c3f1555b8fe2556c7e694f51b261f840e18ab71afe4fbc51094dd23ba432c741914913de48fc63a8cef1f4e52447f9876b1c464d144f089f729ba477486589ef2a26285c6aa943f1ab251cc07d8bdd1c32364c5778ecf1aa2537c1c093710fd22cf49b0900923da35bc5478cdb05b64704a3c8a7299df3f343f081c31aaa35647678d5124a253d4a1f87d71ac21f740b28cef233a3fb47488c8b238635546ac8ecf287e1f5c6b087dd1bb63c5c84653458fc2070c7a554f58fc2070c98c555ba7de28846aa8d591d9e3544a6f955b17ba53d43ee8a73227645aca1f9345268e25143f18aef25ba4504a30953d289e1f84a0f87f313de563c3d794e5206551764f7920ea44327dc4fc89ef244232caa7ad3ef1aaa356476792df29ea45aa96fcd930fc635446aa8d59223a05943f08dbb287e4b7c3f994612ac953d66c98d511aaa3564a7a8dbb287e4b7ca2e87f31c32364c3f194612aca158474854f59b264fbc6aa8d591d9e1f84a2e943f227551763f181c3227d46fe6ce8dbeaab7364caad5301a7de35546ac8ecf1aa24c046dd555baab64fbc6aa8d591d9e45ac5b491fd15de1f8c3ee810725ba2ad453a90e114421f849f190c5150a433483394dd23ba432c9678d551ab235446dd9345128a43dc7308dfb142a3c9c54090d92176439486891bf1bb651749f78ecf29ea537c9368f29208e4b9c5b093291fd636043f48b3f24e6494c13889ef220e483c87595092ad62d7491e8e5721ea2f8c83293ab16b22d0c5968b2504123c3a6c0c5e70fc6041c96e87e11aaa35646a88dbb27de3b3c38187010dee459c6c092df1daa51846d2941e9fd72da48fe8aef0fc61f7408392dd156a29d451087e127c6431454294dd23ba432c967894521ee39846fd8a151e4e2a0486c90bb21ca49b4794904725ce2d8499490e1219a419c86891bf1bb651746a893ef1aaa356476794f529be) (ReplayFast.packedGroup 6 0x28843f98d6d020e50fc6ae87eb0fe24a9475b921724b21f5c881952f0f9e2bbc8fc955b156a1ebc7e69161151e53748ee90cb128a4b3c87b8e611bf6488450b8e771aaa35446ac93d5242629cc5408f1b1e52411c71783031bb6426470593e3286e2a1c72890cd20ce3b6c85d90e521a22f7407d8105244e54247ab4e2fa87e4e1c16d8d6f28253d5e599956b25ce27bc5398d5d0fd61fc41818f57167a37d461d8c4b1cb21f5c60f8b6b1ab23544a6f8e2f29c642d47279543002a004416990ad1d59382e70c948b1c1603148f69412a427158489995649c5f35745b58b6326522a3ca6e91dd21964b3c87b8e6124422844a408e6b239241a453f90f121d654246fa8e59183e35646a894df273a43bca8d8de918e233445af8fc5192d47e63f991f91c5e35546b6943f1d6e35449528d592426041c9ea8e190fe207747ca87d71bb635743f5909928ca2cf4181934d1d7a485c07d89451442057c7188f8915de31d491f87af1f9a331c6d184fb288a03148f6826328263d9c6df860f27e6413459381fb19fa486c1c093bb236651e48b04cfd9d6e4f8c86294dd23ba432c4f79513142a3c9c54392cf21ee39849108a1129022a0c86c8e6b239241a453f90db21a6439459a8b4b1ca2435c83391bb0fe235743f58303189635b4a1f81071e56383c6aa8d511ab24f5470c8bdd01f630ec5b594df14e63ab4a2e8e2d21aa43a482395092ad62cb4a8c8b4321ba4fd41bd521382be48fc7518da3198d38be71787cb0fe538be71791f99ada1fc4a1f8eb71aba1fac7ca91030fad38be6b687f3287e041ca97cd511ab2485ca974fe98a0e170c8c24d6d9d6e3f349528ddb242e45fc92c87d71dc635b43f44fc19d86442c7e08fe89adb4a9475b921724b21f5c7e6917f1aba1fac6ed87f121323ebc131826d1f7a36fc064910b008235b43f192dd1c5e47e43f892a51d6e3f3490b917f24b21f5c6ed8d5d0fd642647d7826304da36fc8858fbd019247b42848511221a484c3d78cfca4274a9475b921724b21f5c7e6917f1bb635743f590991f5e098c7de80c9008235b4a9e87f299fb4a9475b8fcd242e49643eb80411ab2354475e9165288a143c283853d0a3a3cac84086fd09fa448467e9212a3f34a9475b8fcd242e45fc3f892590fae376c6ae87eb21323ebc131826d1b7e442c7de80c9008235b43f192dd23f247b46a88d551ab2448c29e8e65039e380c3f9956526d61ebc91c930922c2154c81d90a9230a42047be851126be443427784fca2474a9475b8fcd242e45fc3f892590fae376c6ae87eb21323ebc131826d1b7e442c7de80c9008235b43f192dd22461d1439f8ecb1c5f3adc7e68e2f26321fcc7019442a2474a9475b8fcd242e45fc3f892590fae376c6ae87eb21323ebc1318fbd288a032292ccec724b145ce14d91289d6f3adc3f8517f9fae4f248be4eb78fc23adcaad8d930fc53ade75b917f0fc235743f5830906f64d3471892dd287e4a948b992171ac21f5c0fd8d511ab2448c1b187f31d7a31d491f8fab1bb635540ae82db2a0a426407d935b212a45146b780bb016a36fca098177209a49448d18013001a1fd4a2887cb067151466ae94511a464a12826c7d70fd644ec8b28e0f2306449c10a821d209951463f081771aba35446aa9251193e51448d1913d004200348c18ca123253ade75b94dd23ba432c3f0912306d23f144f0909d22fe38c496e943f254a45cc90b8d610fae35446ac83630fe63af45ee8c7518962bbc55b8d5d16d61faca6f8ddb259e03eca8790270f96288461d91f102ba057c18193bb26e235dc7de926f13de4d341bd8dc323962cf4728947924aa4fd4a718a1514e6529c4a28ee920262a0478c945d24da2a1486c90e921c643bc79490cd217637a4823906721ca55ac97390d121b9543ea1f92a5242e35843eb8d5d22061faa776d43f1ac23f5c776941c9d6f0c148bf87e106f638c45778ab729ba4774865912306d23f1484e89e106c61fcc96e943f22e64a9490b8d610fae3adc4f789f7142e543c72894a7150e43348338ddb1aba1fac9a6921f24aa251487b8cb3219e548c54190d92176439486880fb213235446ac8ebd17ba31d46258b6b29be30ec8f88dbf1f7a4fcca3295730fd2409c3e58a2102ba4eec8348dc3239651e453f93e92486418c53992871e5243ac8fd8f192276411ca8490ef1c1e4b9cab58de927ea437292ad43f254a485c6b087d71bb635743f590991aa235547eb80bf016e45f466d91f124a2495275bc15f22fd45ce8bf87e103864ad2905c1272415448e6ae8f5b0fd54fd63eb8b53251e4af41108dc30072003c89350dd96c64ca45af923d1cae2f845ac90dd275637d483293f51cb13eae6ae87eb1f723d6a756c34505a63ab47d552a58fba1f6c95287e11f9a1fc46c987e31aba1fac6ed83032246469c0b4816722e61fcca4d83411d6e54428b9c7dd0fb61fc495287e11f9a364c3f18d5d0fd60c0c89191a702d244746ed956528c23e543eb91731fb747c46df549b85b60b4c6e187f30682073ca4d51239dea0dea952cd930fc61f6c952912320b21f5ca1f8e1929763f6c6bc92a09fb71f743ed8d930fc63f6c82c9123287e48929b7cd9326de1f8a677d2311bba472a8d3c7dd1d223fb470c880b234e45aa7cacfcd242e3e52912ce191016489292cd4bb24b13b3ea1f8667289a))) (q (q (ReplayFast.packedGroup 6 0x2f748a48ab7270239547b387eb23d24ee48058f791eb64e1c66c934d13de4fc40d894e312ba28848fd4e159dc64dc43f4901d2142502470290c91eda38547b34f7b9b263b8c9b887e920a24f2478294ad219202fc0f14f059b263b8c9b887e907a653ac7eb90370fe24e8c7828f7b1a6e4edc05f81e29a6f3b8c7eb84690fd232b427e8d3719f615d43ef91032ab61f8468b91ff27aa559c8a9900d1ecd47fe3f48d4f1ae647fc32d91209a2f3f5c3f48d171f8635cc80691209e0b364c77193710fd20f4c9d18ed4aa4354846e24e9d9d3a2a3a894c7f122524446a1f87f104c6426c65b93c91f5d41466c99051222250fc6e98d591aae354c3f894eb1fc6420468493711e261f7c8f88e4925ba3fcc3d087e123a6155478294531c1e52ec9f7920725321f5c71287eb1c7e44a66df829b225138fe6c987eb29d63c4c3ef92dd0fc252ac3f48e3f051e3ee46628d1d1fd244ac9b3920523d20cb47c29150a25309b48944f139aa63c4a828cee3222250fc6994e9d83362a32888ce05222138d68f682731c69444699d917d1a3e3d6699d94eb206d512e6d5944a9b5b3c146848dac98f755646d38e12993b04a47864c9b8242059c0c54cab9dc6364c1bd8cab070232f49988087287e1f6ca12923f28c23f8c84093c923da326c7489551223a4cbc3f08ec300861fa477d9177193a14442848e13221a366264dcee30fb6509464d901d2aba1fa4864cee31b46331a64dd3711b263b8ca1f87db06f632ac1c08cbd2662021ca12923f1ed2326c86494611fc642049e48ea123da1fa463d8f5925ba06aca1a81c70fe61f7c0c587f109f6048409482632222470c76183cb1e6a370c6df91431d3a032467090510136404419c904b0ef21e342b08f8298f7021c91f943f0fc231ec64e8efb0a9651149484c7b9dc61fa43ed8161247e326c7d3913d0a26366476183cb078a03246588c7b26be4bbc6438dbf1ba231f43fa80551b92088489353b18fb64ec497c8ff3247e4e5c3f852f99b263b8c3ed93b107020dec1b0835f07163bd489f9149287e48fc93587f126e2498c3f491bf25f2331c3eb94291fc21fac9a693ed214a36fa777c7930e0946fe7718dab18764ec49f18a21218a39447838ab525b64774865815f13de544c50a8f27150e43348338a751d0a42ec87290d1150248fc7f9838106be0d8462587f126e246fc3ef8a8d20423c6c4f08f2913ee411c91392e72a1243cc931908d1dde41cc9fd91c31bba4f9c0949409071a0e243eb8bdd206a2f3ca5d8e731cb253b47785263a4c61fc28dfd1f1250646fa783cd93295e34c491f8ff2a763364c77187e1295e34c418293891f4d31de4ec8c7713ad446e88d93b0a82316542aa9566a21f1f6ca1f8da71cca384aa17c7eb16d250ba7b5cd77150a3b6c85d90d3156e3c6c9f18f6b150146c6171920ca5fb1f743e5952f26164bf492cd419267649646a355218b7e548299ad3351b7d3616171920aaae336ac8628a851db642ec8728e69142a3c9c5408f1b1e52411c97390e12372419c8688e5b219627844fb8a11290229f487890eb2a1255ac59995192a364ebc87795711b093b367898ebd2472516c7665275a4be342493a511f8fc216fca7253539cc2488268bcfd72792345c75b4c6f9cd631ba81fc7f106824a9a6d5cd9315dd3b8e6c987e2a9bf506499d94dea9430c149c494a1231938169d98e050fd542f63f990bd1be94c2e7cb9380a5533e5cab592e717ba49c47b3934922a64aa486e4e4b9caa1faa74fce191fae03228cfc30b261a467c10f833a9a3b355c68e5083a1a64392742d5131aee2a1476d90d9151e2a048108f2713c23a126d9c7db247e3fcc6d9908306f536ce3ed8db31d3e3e9a6d9c7db247e36cc74f913c9b6736cc91f815f0fc232d49b887e8996b4ac43ef81c31e953a8e0af923f1d46041c3ed8ff3246a364c65a87eb28564fbc7258faf1c261dac9aa87df25ba028ca6787e11de21fc49858fc11dc614048838dab207e4d4c88f530b9d461f843ef91030ed6041ca1592352616386499d8ef92362443c7cb9410a6174ecc28493ef290a4c2c8b586f70b2e163c783907c996b1fc491f815f196a1f5c1e584fa996b041c91a815f247e3a8c6bd8cb5282e13ea65ac297020e48d411d82b11f5e32d43ed923f1fe6057c90991bd0fbe152c6f687e11a4a3eea8dec7db1b264b748de87e119824ecc9f78cc91c95484e3ed815f247e46c46638da309f537eea3c8380a4131f5c6df93d3241151563f5915f051e515263bc4ef09ca1fda8fcc7e129ca35f47b84f3b8a0213a490151a7a23a164c8d35111878a0f043f491110fad3e663f98f991e75496668492bea54b1f8c08381e29abb0ce41c894eea65b4cb43f84eb79fae507281ed2cf207a1f7a942d2850fe94c0698093db1d6d35b66c98ed49a2f454c68b4eb7a7de525a7d4cfa918f23ccc63e8faca2071f6c8818d930fc5440e3f8910306823adc6b691431aba1fac0e792a5242e49646aa943f1aa235649ea8e19213602cc05d91f11bb609b46df8c8923860d7c7ad4c898fae05ec00b81a919123cca881c7f11d6e35b4a1f92a51aba1fac6ed8d511aaa35643f9910323f2041c90b93d50f96496470c952f0fae31dc3f451f99d6e35b4a1f92a51aa235546ac8fd727a9440e75b8d6d287e4a946a88d551ab2440c7eb93d4a207) (ReplayFast.packedGroup 6 0x44041b0942923e209b4a9384fea64b3b8c6c987f10a964c943ef84f1039e331c8a54ef19dc650fc3f88ef12076154c2a58e151b8a1f7c3f98de1039e0d04732914321860b6c90e4ef19d963bc48ca948f2ab13bc6771943f1c0639947788da72ab14a3e8f687f1251e0d3c91892f5183e3452918cc3b1b56406c70a8d8f2462564496d91dd21964274a1b8a8521c228546c891ed251e42a497b93710fd24b3c87b93531cee2a0486c90d720ce32cc88187f1069e39543f5830316d6312c131826d17ba49c44f085091baa305c60a9223217e1e1c6c289ef1442483c93690d521a6411c87292e721a24c346b08f6728263cf43eb8f6d216607ec9b792b11de254e45478e0f240e1dcc99591831f924764a848cbb1c8a55ac6df8b5521ba4fccab0530d9d421faa68acc3b1b56406c70a8d8f2462564496d91dd21964274a1b8a8521c228546c8928f21524bdc9b887e9259e43dc9a98e771502436486b906718961fc41a08df51cb2440c72a87eb0606278497a8c71144249b486990e521a23a8479ecee31b561fc49b887e91caa1fac5108e152b2232cc1818b6b167a4b6c8ee90cb0a12363c9188d91203635847b394130fae196c7b6900b21664dbc4f7945d25623bc4a9c90d5151e481c3b9904726564764a848e4516aa4d226f3cdab156a4b6c6f391fb26fa4fca6c2c5530fe253ac6c28f3d0fad4a3e61d8ee326e21fa472a87eb0606312c3f88bdd24e24b6c70a8dd51b22363c8a182db05ce470c4f7928f286a345497b92cf21ee4bd460f905519a24c340e7835f1dfa3bd49bf870b0f761ed48db50559b56406c70a8d8f2462564496d91dd2196427450a89e113ee39dc5408cb3205e29f486d90e1286e2a1455a90cd20ce436485d90e521a22daca258a211bf94bd69b892f50fd134566d58c3b2036438470a8d8f2462564496d91dd21964274a1b8a85156a43348338a1513c227dc73b8a8121b242ec87290d126e21fa472a87eb251e2dac59e8bdd24e214242a994eb1a2a1f7c54792cf21ee32cc82a951f19a2307c97ac7cb0cce38143824d158aa63644a7585bf1d721e9cab28d15206d533e7718d9326e21fa46c687f104e6041c75194cf21364a548a590a925ea440c0cc8f971f5e50043eb9121297617f492f511f9aaa3544881911f0fbd4f5e7718dab18764774865815f13de544c5478f6b21ca1f7c96790f7142a3c9c5408e6124da517486a904725ce4d4c91395092ad62d8c55a87f12b1e4f5c6598de7165a47245a1906916be477c73f90ef1bca4794a068e7d23c6471472b8e5917c237d48d78341183e0cbc8a14e159b263b8c9c08e151ef64dc43f487f120a250fca039425289e3fcc1bd8381197a4d543ef91f11dc64e8c82b8fc10fad4d5677193551b4e34a2828cdab1dc64dc43f48e1528b638149c092db23ba432c9f18f7b128a41446fb901b21c2358495c8ab51c5e48fc0af8ff3144227bc99890c51d0a544c54290d72176285483390e51e4e43445408e0726aa34a464f91609c0f36ac6c98c3b1dc62ad48ee90cb14423a1485d90e50fe20dec1c08cbd0fae381c60f927117ba312c3ef8a8f22064b3c8f88f1b1f2e43dc7de8f291caa3d9c9a990470fd647a4913934d213254246df931318e239646fa81cf2a7a357487e838d06be470c05d8c889c5f364c61d8ee31b564ae43f893710fd23854a2d8e051ac21f5c8288e07183e49c45ee938127c64b6c7bd8945189637dc80d91412292392c3ef9103039e3e5c6fa8e551ece39643f593b9201631c471789ef250228846f34e4b9dc644cc70293710fd2152caaf8d291bd64c147b3917727724cc295ccd931dc64dc43f48e1528b64e0495c955b22921f7c0d9955f1eb637ac72552b9987636ac771905126e21fa43f88e1528b638147038c1f1bee312c7838df51cb231c46b0938125b6477486593e31ef6251459e901b21c248fc0af8ff31c0228844f783812662431474281b3036a2a1486b906727464ae49aa85bf0a9634a49588c9f0a22168a95ccdab23ba432c4f79513142a3c9c54087df151e4ae488192cf1ed63c6c7cb90f721ca39547b3935328ba43443f5860f21aa4d3459390471b7e4b9c9f98c6ea703364c77193710fd238543f08f0729d64e04a1f90811d12501ca309425289e1f7c7f992af26aa4ac479a84e72662369c7b790370db61dfca7453819876364c6d587e10fe24dc43f48e1528b638149388c4b1e0e37d472c8ab71ef6251459e90511bee406c6b08e07183e31c49c08a09140e48c474a85171442563c9eb957f05b60dac0d791811e2e45247418f8b04da36fc91f89ef12564fcc9588a8f1bc5381e3e586672ac64b1aa2dcd931dc63a8c76a53819dc636ac3f08ab71c2a3dec4a29371167a1fa43f8905120364e0491f815f1d464e8c7f990571c0228844f78bdd286a437ca2d8e551ece1fac5b5860f269a2c9c9f88e071e2e44b2703cdab17ba2adc3f087f105b6470c94094e31c0e378c9fe91f11519516e80d86a11f2e3e1488182db23862a3494094e32ae14e066c98ee30fc21fc47838ab71c2a3dec4a29371167a1fa4828901b2ab6452476a87df151a380c5ee90211c0a35849c086a1261e3e5c7c2945b13de3cd491b93871d764cc46e292b12732157c80887830a7a0f14925917ca70f37848e194e3144255c29c0cd931dc636ac3eb87e11daa)) (q (ReplayFast.packedGroup 6 0x3bea835c7db0a96199c37786f520d61fac7ae8e490e82366c67a4e498dea1bbc33387db1c921e848e98e2519ea1cec3ca920299eb33d48a88d6b1a923dc484491f90d9e462a835c3051b2e1e3c3b394af1c921e848e98e2522a235ac7b8906b1afa49a2a56c7f1246a460417287e9295a516a952d23523021fc417287e91dc6364c75192a4a64352ec990509d9d5e13f429e901e9cb736ac7718a730f963774911959301f6305460b8319062e0414a8e8e5b2196427418887b3223e472ca1b8a8521c22a3476d90d720ce28544f087df29ba404c66694a715023c6c86990e521a2354418187f1269a40f450892170fae1d143c487871896041c5ee943f1ece1a944a290c11cea29f487890d5208e4b9c785900f240e492c8be8e191c1648fc0af8cc71bda407c94e80c49c1730ec6d58ee3242e50fc8be8a8d0f963774911959301f6305460b8319062e0414a8e8e5b2196427418887b3223e472ca1b8a851db628544f087df29ba404c66694a715023c6c86990e51422354418187f1269a40f44a290c11cea29f487890d5208e4b9c87090d720ce43446ed8c1f189649c40838bdd2abe2adc51090eb20d254248ef956b21de2d8c6f4932916be437464b92bd13de4bbc705524ba8be492c80f83c5261e13f2785cdab1876485c938913b1e56360ca81945f156e2d5487595092ad643745a18b2d164e414c3088f0aa55730ec9558df4991f36ac87793a123be4a2483494dd191d53fe6d590210fe255c454694ff21fa09b405f93fd1f3d473e6c98ee326e21fa48e787e11de23a0c8a48cc709ba4e0478387f29d073b8c3f88e8305b60b4c8e787e103921fcc70a8dd529aa50d46e14e839dc63bc48e787e1228642a47418e030336072474693810fe53a0e6c98ee3239e1f8477893710fd2452466384dd27023c1c3f94ef19b263b8c8e787e11de24dc43f487f10fbe070caad8e83247e3c1c3f98e151b22375465a91f12936470c8c08f851f1609b472a87eb1a4a36fc0bb8ef709be331aa4dcee3239e1f84aad923f1fe650d28e7cee30fe24a3c3f991cf21fa0d040e791432936498c136932d1f7e3e641b094ca9f7f36fc7df91a0a65b30ec6d58ee3203643843f8928f0fe63c1c55a93e325b6477486591cf265a27bca899437150a43348338a150682450c16d928113c227dc73b8a8121b242ec87290d126e21fa487e9235259e526c5ee90c3220640d46258e591de22cf4a75854b2a7e4df44a294e3206e39ac79694df1df240bc9d78a7d166a436c8f08b4b1e5243ac87990472a12508c29f946aa39f36ac3f8928f0fe63c1c55a92db23ba432c9f18ef126e2406c87094eb0fbe2a34789854b2a7e4df48109043237225143eb903713c250dc50a906728322a147248edb239e42ec3ea90e521a2533c6d791ed04da40f487b8ccd1cee2a0478d8f29208e4b9ca768ff32ad25384a848a21244d55a6a768ff329d61f7c3f88daf04da533c2a59037283239243d091d3251e1fcc931937d0fae3d947898f071de24dc43f487470cce55a43c88e9b0fd639ec6df946b1dc61f5c3f882e702be3a9c749919f27f6047ca494e9ba9da4e32ab4d1ed28321fa4ab48e9b1c72389474054e19876364c7718b3321e62f74a6f9035189639643f98b3d0fd21fc43e9942325d62c9c71c860d2016183c27d54ed9876364c6d587f1251e1fcc7838ab52036438454691b920ce4f8c96d91dd21961f7c8219437150a3b6c85d90e521a2285481089e129d654fc4a2854b206e50646d7826d207a43dc6668e7715023c6c794904725ce43cc50894cf17ba39248e787d529be498c9be8f13206a312c72c8ef126e22cf43f4853f0a7214f4a7787d32ad21fac5b583031cf636fc9f990c11cea29f487890eb289654245aa8b5329da508ca708ecb0b7a33a48ca4daf987636aca678bdd251e1fcc7838ab52036438454691b920ce4f8c96d91dd21961f7c8219437150a3b6c85d90e521a2152ca7590372832537c50a902113c24df43eb953f1eca25147898c4b1de24dc459e87e9295a4edc79a89ef13ee39dc5408f1b1e52411c51092272a1251ac29f853d29de416ca178ef3207951ae2a5946b1e7636bc95854cf9dc61f7c2a594eb206e50649be87d72a7e3c4c3f8928f0fe63c1c77893710fd209cc083909b295a3ebc85494cf1d463b2c94a919528ae41aa7bbc7df0a963ddc8b784e724823dbc89d528f9c2a37549478cdb29aa4bdc1c0544f9a223e5a97bcee3187653ac70a85531b1a36443f8928f213642a497b944f020e2f7496d8945259e43dc87e910326e21fa49388dd519b653548c091c3286a4edc4f78c4b0a123bc47dc8ced230e2d4ca558deb2616395460f905519a1513e6c9944f227d4a3ea758e150aa636344a2928ea89f3b8ca278e151baa1fc49dd94d529d6154c6c68d8f1de2380ca168e8b0fae3ee4abc8d609b1b3f5c81b542d928a4a3ca16909aa51f3bc491a928e9de350fca278ef10fc1513e7718d9326e21fa48d292dd1a66513c3f987df2562364470a4ef19b263b8c61d93e30fe250fc51093710fd253ac80d8ef11b1e3634ac7873f1c2a1fcc99294290fbe54fc9aa84e9128a40dc8a58f8d24c6537ca0c8e032152343c8a1909b1bb60b9c91a826d18964fc44f78fb717ba36fc6f394eea853364c77187f326e21fa439f87f1265a073c87e914b1cca) (ReplayFast.packedGroup 6 0x3c967928ee2a13f427c77155879b26561a899d1331dc540ce6d59032aaa3364caa854ef987653baa84cdab2a11542e6d5950a99a330ec6684e6d9b5639b2a30d4611dc544068808ee2a7d74fac7715407a80e3b8aaa7d54f1dc5380e7018ee2a1cf36ac8734e5998763962798cdab1e6143be6d590eea10f364c8435425a84a3b8a6a6cfa71dc53da67b48ee2a34b364c8d24ed59b263b5279dc1c51dc53bce0e48ee2a88f0584771506b82ba3b8a85dc1051dc5522e07d8ee2a323041c771550783863b8aa11c1c71dc54a260ee8ee2a1ab073c771514b9b26452a872cd93229145066c99140a27f364c89f4e9782be3b8a678d3ef226a13cc70950ab8fbe3cd4855909d203e33c280bcdab16622d1c5968b4316be43848dc91bb13de3a1483494bf23be4b9ca8c90ef16c6379480b4cf199e245e2a8bd51709f53d867b087d6a85f364c77192dd020e364ca1792dd287e440c9f793b31a223a5c67d8e670fd13a5e771942f2ab6070c3f983631bce0c8c74b542f9b264b74a1790e50fe6379c8a150e59b264b74a1f954a99f73e5c72a50eda3da536472a87e8aa9755748c087e923da3952a17c1071dc549f69b887e8a9cb364c77194e50fe6072493e54e59b263b8c9db8fc729b21fa48f6815f21963db49798e551ece1fac1818ea0a52b364c76a4e659e42426a851cdbf0fba42343ee8e911e1a05cc88c4cd58fba450c9318df9211a3f94786817319aa4fea95fcd4f1aae199c3e592be98db0d1c3f853a9867a1fc2790c33f0fe1410e13187f0a5ab0b8c3f84de786821fc264fc2e10fe151ae16987f0a1970b9c3f8506784da1fc2a6cc2750fe1479e16d87f0a53f4a7c3ee4e1f9c3e140a855d0ab23cd4dce7dc93729bdb01046f64d47aa5e351a9ddd3bb0fe1408e14d9022a8c7518ca9f5105a832441293fc3cf24fd4a6e840929a9b1b36343ee543399aa50ca85cd0b91876536286bcdab21ae419a866cdab219a419a797cdab1e5e419a8dccdab2372419a8e3d1c7219547768ee90caa10736ac84154bf9b5652faa94cdab2a514b666d592d8a7a31f6c9f793d0a6174c2c3e5952ea08f38647eb80c4a037364c3ed94af1eba406c69854578a964ceca0c8f3529ee515c334865b1f2233a47ba83c521393ca66d58c3b0fb61f846949419207a2f748108e69144235dc7288ab514e62a14866906721a24b6c9f192431e52411ca6f8ec90a963c4c280946b09d2365c7f0952d1ebe327ca2b92d729de379c96a5457a4ee48e26aaca8d17ba34a42a58d5528ae16fc821505b9b5630ec54687e126fa1f5c694941929be3b242a58f1314e63cd48108ec31bda010c058853f0a7a1fa4495905b239e53bc6cd85bf2aca412c7908f9727514ed67718c3b213642a487e8d292832537c2a593b518da428c6f6803f247e14fc732929503a607541cb945729de36ec9fc5369a3da48d438654a59dc6073c0e48e030a963ee41c594a526d25394953909b09ce138478e87e9246a403438654f7a9ee3d9caab92769c4f30ec6d58b3325ce4ff462594ef1c4e50bc8778f4f2a9643b2656cfd707a632b427e84690a7233ec7b74f6b99823fdc65e83a6a0370c143f5923f27de384a821cdab18761f6c9f18a21218a4b6c8ee90cb208628547938a871ca2406c54090d921ae419c7b590e521a23c6c81089e113ee2844a408a7d21e2435482392e721e653ac81a8fd7128a5064a6f92891e4243dc9d78cb326565424a118c4b1cb14b5e61d8ee3206a1fcc96b87db0fe23b1c3eb854b0a7e541c8c88c7b288a3d7c903900f193e38d46258e59291609cc08393b4a917522c3ed853f271a1fac7ae88691d8e1f5c96b944529d6406c3f89419217647b413a870d20d61fa285dcdab17ba1f6c9f18a21218a4b6c8ee90cb208628547938a871ca22a0486c90d720ce2ad485d90e521a2141c5b587eb204227847eb92631d8e1f5c4a2933b2832537c70c854b018a511c87e8ef3151a40f478d90f7199a284491394812a1229f48788f3b1a9a1644945916f1eee139c8b28f2128823ac438651659b563ca482392e72ad62d8c9948b331bb61b2c6df916527e618b48608b5320d2512c971528ba832113c9454d4da832412ca2b928b81364a2c7b84e359dc63b1c3eb8fd7288a1fc470c854b1c6a4ed4062909b230243f408390a905ce3534280901f1e7716f4226904aa9173b24a458f3aa5af4b5c3f84f3b8fe21f6c29f8f3b0e861cf4901875f28d13cee7718d7b29d63f5c3f887db0a7e4e343f58ec70fae37b499d94191c32152c79a850109d213742738fcb1c26464463d8f3b1c1e3d7c903900f193e37748a7955f27ca449409091891b8251049938e351a9a5514062935f215206742de9456a64f21a43e58f5b0e1a1fcc7cb835f264e1fa28c4d00f0fe246243e58f5b0fe64c64a52835f0b7a4c9c6e1935f0fd20cf43658ecea31338d46a680c526be16f42269188a9171f6c29f938d0fd63b2476387d70a96522c89e8c9f1eb64e547dc81b5230d522e77187f129163b1c3eb87db1d92048c29f938d0fd635ec99d94190a1246c47078da71ebe55b471087f3272a498c63c94b2a3633b8ca458ec71c321f6c29f938d0fd61f5c76481231e6635ec99d94192a0e3d6c1828fcb272a46c4a24900b1bbe3a8464c8dc3258e0d7c3f95449a87e523c2a593199dc63ee498c94490366)))) (q (q (q (ReplayFast.packedGroup 6 0x3a849e487db22fa40542c98d8d27921f6ca4287eb28c64f7a8afc7eb22be51541b091e927b14f7e3ed93df0fae048c80a930125aa4004aca8feca0031f7c0b49000a8c71f6c9e49301272252143f58ea127be49ac3eb9463258540063ef8167200250e46df90cb1e2d48a655a90eea02b4054914940b0fd548a69148fd71ee64054980837b0702335c77a829b051e320c70793ef1d2e518c3ef91032792339ca8a93df0fae44f470f95171f7a1fcc1e98f670fd247a40f794d91b9e460c6768eeca5ab4b549054c839dea507289ecfd71a5247c43ef5229a452405489e8c830fba52ec3eb880b1d22048c707940b0fd63c8c89f943f26de4c041bd8381053632f491d80bd2a2e48241e98fb2a47748ec3f9835f1e423354732523b8b7e47c43ef52299e4648a489f4c839e4644fc91487dd202a4c0489e94bb0fae202c74881b507013c8e9808f2303660e02791d3c91c064c04791936f8fba3dcc980936f1906530491d91772b021f5a7b9cf7326e21fa26c5cd8b1b1e364499891b69ee740543ed914107a602fc9db8eaea51b52ec89e4c839dea0dea80ac7db247e4c0487290151c06320c29f90f9251a3dcca5e9177223a4e4c908837a9ee73dcc77a837a9ee743e491f90e51c064054673923b0fae3dcc3f98381036646148bb8fcd19d24474a8a93931ece44e48f48331203a432c8f38e6719b21fa4090865b195a3c8a7b9d0e51c063dccac391770fbe5614405948ca51b4c049984c83a47e43949809331202a437c91d87d719061f749b891cf0fd21d14a9f4c839c0653ac6419177035a4a32a9fd30121be339c3ee953f0fbe3c1470f87f2a97b3d240d994bc9d6f1f8428385c322ed387e86a8de71c3d4c0698087dd06064e2475b87eaa6031f6c98087df22fe0c0c3f590db298e4e4c64693bb29a9436e7b1943f290945fe18293891c255656a7595950b2645fa946d28d1fd94c0698083030fd54c0698087db21b6518c7f9923f1ec643940c880b71d214c0686d87db1fe648fca0390e52602380c22394a11aea412c6d18cf1215235c46b392a72911528688e93932941436e89a87e09c3f426c05f913ea26b0c0c3f58f490fb5557680e87472aba1fa29b4c7dd1d5e3b0c8b68ec70fae3b2455b936923d244d42bc8e1f255e53643f453699d922adc3ee90211d5e3b0c8b69369208e4dc47648ab713de1f74a0c903d1fae25148e39513277a43dc73089f7142e529c54090211966433ca918a7d21b64b646bb8a8521c23a1486b94bf21a245b43f98bdd291650fc763933b29be1fa459e92fd255e351c60f85792a624aac878950b18963de49958c7125de5424a7392bd1cb64aa29b4c9ef283240f47eb8945238e544c9de90f71cc227dc50b94a7150232cc867952314fa436c96c933b0fe63af45ee943f1d8e537c8f694d920864da491687e9167a528c7bc92ab183e4abc9d78dbf2a624fcc878905f2656542480b5135a83240f47eb894517ba537c54689ef0fbe408473491c713c24ef487b8ccd142e529c5408f1b1966433ca918a7d21e254a4763948b1d0a420ca8592e721c246e486890eb2a1255ac6fa87f3287e1f5c99d9135208e536482187e9167a312c7bc930b0c1e39646df8c1f164e3afc80b513597ba522ca1f80b3245e1fa459e930b0c1e2c9c5968c4b1ef22d0c86e92ef257948be0f78e670c3248ba64fcc9f2ab945be8c88fc701813d269b887e91e9245bc89a94af2302336c8f394d5286a370aa57d4af27de384c958923f280e4a2c87687f2a95f52bc958d3710fd245bca728d6d23223f1c922d23f248a4bb427d54af860a45bca5787f3286a0e049b887e91e9244d49588087193a55446e1943f21da336a958d4e50fae3d841e58e191d2255440d5943f229243b491f92aca26b05b489a8e911c323d8289ac16d02423fb27a4cf4926e21fa27a4d3ef22de35ec9d994e5285e1f7c7a483050ed61d8489a94af2562331c3f9940722924a8472a8e030ac24bfca264f49a7de3d243f98fa71a613d268b793ef1af650ac04393b31e9248fcaa78d1121da552c67d8cdb23ce48dc6fd4f49a7de384a8b7d4e5285e1f7c9f7916f26e21fa495791351c2545be3ee94e5285e1f7c8b78e2b2832537c7a48ec9156e491c77193b31e2629cc9f7923f0a7e14f47b191492516509460f948b21764fac7018f3b0fe637d46c4876b0ec244d49e2851f189628846fb87a5141239648bc8c711a4e4dc45ee87df20422a344f787e9167a33ec88695712a064d8c8554d898fba5394a1787df1e263b8c8b78e2b283248fc94587f31d7a50949d993ef1ec64fac9238d8926e21fa472a865f19f6360ca2f95030c8e185c30a8609273242743bf91689b1336249b887e89b133624a78516fa85e1f7c3ee8ee327663c4c9f78f7722de48fc7b1928b284a4fac3f991cf26e2366c3f4865f27413dde6cb91cea2df4fbc70953a199f6360c3234ee3a95a1f7275bd3b31d6d42f661d90bca55330ec9544db39b663b8a751cea31dc5364e7718d9303c547be8f78ee2a1bb30ec86e4f1d9e3a3b8a982d3051dc53e9e7d38ee29a6734cc7714d319b2634c2aadd55b1dc54b766c992dc9af735ec7714f739b263dca979cd9325e53a267448ee2a293364c8a44f4b9e963b8a95ad2b51dc536ae6d593a0a517364c69851fb9b5647ea64bcc3b1b56325a663ccc71dc5) (ReplayFast.packedGroup 6 0x4394aa7913923de4d827dccf5b1f9b33049c687db1f9a3ee49318361266a545c9578cf10fd64cf4a52908f20ce408a7dcc0871af6330470d87f31f72199c9e887cb0fd632ac9858f672ac6359499d91ed26ca336c3f0933d28f132ae7dc8cc10cce4f443f583032a9e0cbc65591809f731fcc7e687db28c628847dc80871af653ac66095871c3625149c689ef183e3fcc6c5818b223a47a41b48e1728c23beca478570a3d3021c0c58fcd0fb63fcc6bd8cc11c364e348f48d6119da552c6e18c9b19321f7c6f69517255e3ccc67887eaaa9751ac66d91432a9647b467087eb28260ce2676d1e7267a552c3f551e9a23a3ee4a7594611ed206ac77d948f0ae1362e7e687db1fe61fcc6bd8cc11c364e3409081291b1644646e191ed277651ac3ef914319c2545c957833919e247a43f58cab1ecd362e7e687db28c63fcc60f8a211f7235ec66095871c3625149c689ef1bc20d9c1b48e17287e51847b48d8b0ac2523c77d4d8b8fc2362c8868ced1afe34a43ef4ceda8c6021ca2280c89c2f1fcc7dc8369223e1f846b08e511aa6355c99d93649ca30da455a93c3218a39448dc87e125b64774a898a151e4e2a1c76d94bf21a20d9c70b90f71cc227dc508948115063c6c6768b530fe649c45ee8cfb1f2e1fac5b594131fee0a6c6258cd1289643c453f9069239232cc735902127e63f6c3ef4fcd8fb63ee40438d7b1982386c91f853f21ca553c7018fcd0316048409494a50fe64c141b48d1d19b14c1688c8dc323da51ac7b68f66a94b0d7c9fd4cd99f72447c67d8f970fd60c0ca098cd89f9b48fc8728e030fb614fc6bd954f1f72021c6608e1b223a06ac3f091771df614747e68deb22723be46ec94a50fe63d9c98291e91eda4ee43ef91e719363362a52d4192a9e439470d836123de529499ac7df21aa4cd2660d3710fd132de65b80c4ab0f4dc43f495870fe62a3c54691f127763304941915b1d22064469e81671e9644fc738909b27ce50fc6df90ed1b8650e43f5515b9982456c91f87db2b0e1fcc70d938d1c32021c99087d7079613ec80e90a10c26450ca048f671d3a3da28adca8d151e4504872819b0322426c05a8e9099831f6c54693bb2b0e1fcc5478e1b271a33043eb8087193653548ad923f21ca421c70187e10a9634a4998930522ed456e54695870fe61f6c70d94eb271a2a3c66087d7010e326c6bd93bb2206545c9578cf10af216042bf87eb0ae24cf477c8dc30daa1a748ad94390c1e3d9ca1f910b225133063ed8d6129760f2ca039402ab0f2a3481f87e90fb62a3486a8f692b0e48fc6f38e1b271a49ac8a1901d09f60f2c3eb8c9b247e3fcc9f393fb06be0e027b5cf6b198233141d35321a6421f5a6fed1dd204227844fb8a11290229f48788dfd19a62a32a7fd26329fe3974a7193fa994743ac8748ab725b63c6270dd3b30fd63bd4181837aa66b1f7c6ce8de72669423e6df908d211d4fe65b592e72ad62d8c99487eb13b2275cac794fb027a050495e93f916ba31c491e8c151cae2f8470d8bdf20ca4eac5ac8b431bd22cb48778b251946547471693e319de1f8299ed1e706024cf29c6d38d26e21fa474b9141276e02d405d90cb26f645247aa92f31eda4ea43f98e551ada1faa9d4d0cb22864ea41ca953b066e42bca6a9483029d4e363ed853f26721fa49c686670fd635b674b954f1ada0c0c8658ea122864dec9d893d8a5cb544c9728e8699cf48fc1e995170fb5518e3ed94630fc2539467393710fd20f4c9809517247e34cc8a480b71d2206ac1c04ce799ce1fac90893c928c61f84a7293011fae1f6c9b88ea10fd250741e986a51d5e11a491f85392ab634c43ef87f328ea196c7b34ce7a8c61f847a487daa42335ec7715463a792518c3ed5119a302336c88c53919bce43547d65463a8c64e443ee8fd724224c041bd53919af6518e3ed93c92602518c70794bb27de1f5c3f593911d42339c6ed953f202a565489092a703de399c99f82391da63c5c19c91831e06338467551218fd2518c80a85110a3a1424890553fa7921f7487c9371239e54fc3a287e8a723518c70793ef27924c043f58ea119ce376c9c8853f29761f5c80a85090a224adc9c9917d0b263634aca8d39194e36fc9e98c851d21329e9c890152602518c9f787eb1d424f249c9917d0b2e163c674853f0a12144495b85011c1e339c6ed900f240e329c7908df921353c868548f2118da1fcc80895750fbd4e4e9c890150a12144495b94631c1e4fbc9e493010fd63a846738ddb0a7e52ec70c8fd727261f748d38d39190a36fc6ec93db22061f7c77f84fb0fd2114c95390a91e4251dc8254ddba6021fac75093c91bb654548af4c858fae321477f84fb0fd23b0c9494d39a6020a6c1bd5463a8c64f247958d392a2a4c04a9a87eb1d4241b429f8e130f223bbaa9ad463202a1444283850927923cac9ed8d392a2a4ecca9a927f1e863dd466e93710fd13376886937119b941b698094631fae1f7483687d71c323274a638121202a4f24750913b0b1e165c77e87e90a22141c2848f2b27b634e4a8a90b722413bf69538e67047242a419c8efd1c3a4042890d39107a6443427d50b7a47e14f485b87e907a63f44886912123d233641c050b79cce42daa31d3c92602521489c8ea10fd54e469c894630fb64f24a4287eb05364c041bd54638fb64f2498094850fd6)) (q (ReplayFast.packedGroup 6 0x1f7c6f392a721fa450c8f6901d23ce39e483387eb0fb6358477a92b31e9e4fec7928c93272155ceab98fc4a78755cc9e14d299a52488286cd57321b137f6ab98dfca9ff55cca7f4ca3aae6328a9fcd57327f14e369c6957326d13dde7bb92209dc74e347714f13a71a3c4a952d2a5244152b6a5692209aab355491052d7a5ae488282dd38d20b64882a2bd4572441496692c92209d473a8c910528fa51e488270ace152441473e8e79220a9bf537c9104e359c6a48827accf5924413b369c68ecca23f447c9104e85aae63a1280bd573202d323eab98c8ea76b4ed49104f29a4424e34794512fa71a44ba74fce9f2441411e82392209b5b36b49105411a822488286bd38d225d438687090d69e5f438479753d7aae64f5a63dcc7b2441392e72592209c0f55cc7035571aae655c2866d0e1219946e687091b8a8bb55cca2e4f8f9f1e4882aa4d549244136aeab98daaa3f755cc8fd4e2daae638b2882d105244144c69c69130992f55cc64b5091a71a4242936d57324d946de8db9220a13f427c910539daae64e72819d5732065542eab9950aa85750ac9105227aae6489a736d5731cd950f69c6943ca65755cc9955249a71a49229bed38d26f935866b09220a1cf55cc8734f19aae63c628f0d57323c1477eab991de9e6355cc7985109a212488287cd38d21f13d967b292209ee33dc49104ef99df24882865c54b24414ce63cc9220a2eb4e348ba516da71a45b2715d38d1c555066a0c9220a6774cec9104fd79fae4882763cec724414a56ab98a7c9e3f55cc5405185aae62a129afc54f2441371e2af9220a97347b4a6c94b89a0f1f8495e8d071b8e4d7c8c2514182f63bda667d221271a4cec6674e979d2e450478f91911d2e4504a1f92952672432c9db87e9228647b4aa687f307163d6aaa6d54d1c0a3d9a8b9d06722e53b269c68ec8a52b3a5c94a94250fb61fac9f793b31a2253943f08f2b2292525c3f98cfb26721fa2a4bd3ef292e52149d991ef0cbe49f28f7d22123de3c743865497a442525c7958ef8a1c34384ab9d38d14e548869c687dc999b333491087de9f8b43848dc8f2f21b22ada9e1ca8f128a477c9ce906927863f14ab953918fbe441c9c84d299d8e34a2977c03925de03229c6d463128a4e344f78fcd14ea49143ef91f12506330460f8e1b266a42346df87f31e1a3a4482c8e7120ce059c0c7819322324ad44eb8bdd0fb6288493890331896334270dd2450fbe4eec7e68e1b28124504a1f87db24d63a440b394d51979502691f87db1fe632f2660cfcd248a1f7c94191f11982386ca048667212a1fcc86a933521fa379c6ce8f6906c247b474792d324b61c3284ad4090f9633047e692450fbe4a0c8f88e1b212a47b48338ff91b7e553c1958cbca12b49143ef8fcd23e2426c84a8f61211a3a440c7832f21c93d8684a8329197b0e0465e837aa8133b541979408a48b49146608f610cce3f349648e9128e23da48728e1b065e35bc7b393b10fe53d867b087d7271a518c6608fcd28e243949648f0d14421f6c7488c8d247e3da4ac38e1b128a27bc60f90ff193a4ab488c8ec3196e031463f911d1b7e408c3f58f4927de1f841c093b11a223cac728511d86ce0e0264ed38d19823f34a3890e525923c343ed8f610fae48fc87f8c9d1d2244746468f691c3647b48339043237e1fcc87691771a4a1faa8dfc7db21ca3f348df8cc0a2ef1f847b3954b0b7e4cc46e191771d6e3bec6f08509201a4434a014f61a71a33047e6947121ca1f6c91f8f69079652ec95684fb20ce410c3a2873f1ec21fcc87687eb1cc63496692929e9ec31f6c8728fcd237e3302964d47121ca48fc89f8cc1271a021c05a87d725da0f2c27d54718fb651c49648fcd1d22021c3eb8e1919823d843f583cb1fca4e34a1f8f6309f6407478b8303211a3b0465e837aa5933f34a388e91010e1f5c70c94bb1c3644e2a38ccc11c364ec43f99471247e4504aa792c9271244d49dc87e11ece37ac9f552c99f9a29d49c689ef204239a488e93b10fe64b24a38923f0fb628846bb8a852b0e3b6caa78c1f1bea330470d9463128a552c53a90211cd235dc54290e121ae48fc8a092711c062f746258381266239640d587e1156a45dc96d93e3297e14749218dfd28764fac688956521a24b648758c8d1bd633eca848f670fd62dac7b691e72a8551c63ed90ff27621fcca31911d1c06330470d938d07020dec99881ab197a3adc3f091770a12144477d910d1bd613ec1e583c51d861f5c80680871ece50fca389067265d43fe18293891c2532de8218cb721354b269d887f31982386c33387cb2592330470187f30e8e1f6c29f938d09f60f141e887cb21fe3a6418294c10eca0e049629372a1ff1f6c29f878d21fe481c70950d9a5b6477486c8e85150a288c9f18e0ca763498c7e68cc11c364ec4738909b22864f9c8f6946b1e7e52941c083272a4a0c740b9954f25a73d9c96954a5a4c652941b08c8d1db13cfe32f93b90fd60e0479f835f2145500e1e284faa48b33049c691911f8e491476a4fcd9f9a1f5c66083cb1c364e343ed8d612976553c91f94029f9b3f347dc923f2a2d3ee67dc87f31af6330470d954f280e0c0c9c492370fd6344467d54079f9a0e027dccfcd1982386c3ed8fb90fd63d249f787e12a2e48fca0393611e56513aa8bc7db1fe60e029b0cd7b1c36) (ReplayFast.packedGroup 6 0x55946878ef91b4613a426e87a72a423ad48258d9b1d3e494c6b48d731d86456284dd09b05360c0c1bd509ba46a3a5c3f9909b0f964dc459e89ef25b647745108e8528c64ee43ed8ec9151e544c9f18a151e4e3c7c78d9083199e375c3ef91031b824ebc59a8b4b128a4b3c87b945d2a522cc45a38b631e5e46ec8798e61199a3e5c833918123ce307c9768c4b24e232943f58b6928563d2473c932901122ad49139509165a2d0c66891911d464c448a54cd196be48d46fa8e591d2e27bc3f992db17ba54046388cd1274e325a72fccfb0fd54ee69dc8e5f0fd64ecc3ed8f778fd648d43f98f7727de42a284dd2350fe6426c9dc8e5f0fd64ecc3ed8f7727de42a685491129cbf45cc3ed9321a46a1f5c76393210fe54ee632f93b90fd60a6c1bd5321a64242a66cd928ea13748d43f99067213642a49768dd7199e397c7548ef51a124a947bf93b906f53aa66eb92350fe6419c84d90a9199e397c75e92ed1d5250ac3f5829b290e4a943875487a7720dea754d1731d52521a72fd2350fe63e5c34e91031cbe4daaa43d1730fd60224a31870f052a521cac6916ea46b48d45ee937d25b643e49318dc726e21fa4ab9910321fa4b3c83387db14424f8c625901b28c6473c55a89452672365c6cd8fef1e2a36fc7a787eb27664fbc32f91129e2b3a5c4f791dd1d0a52fc87b8e612a2628547938f1f24da5174a9492e721d65424ab58b63166635dc8c290e121a22cf43f48f15183e374c9f98dc11c5a4ebc97590ef217237a46f293f6a123355c6ac8f70aae72a346e38e9713de4b6c8ee95130fbe40844f089f7142e39dc78f957321b23c6c84190d114421f6c9f19091128a37f4a9492e721e650f4a6f94191e26432c87c93710fd248d45ee91cf1b2a365c625901b1e6a489ca848b332ad62d8c7138d0921023f8ca478da7221e4634701850f29fa53bcab292771a1e3e5c984901e9c4f2a3474b89ef25b647743ef902113c227dc51087db21f2473c80d92272a12312c6ca9513142e39dc78f8f1b27c642444a28dfd2a523c4cab990d92106434491a8bdd26fa1f5c713909b2152355482d93b49aab43e484d90a9151a371c74b89ef25b647743ef902113c227dc51087db2036489ca848ab518963774a898a171cee3c7c78d93e3212225146fe9529287a537ca0c937d0fae432c7b28f132ae6436484190d126e22cf43f4923517ba411c0608d551df236eca7f94ef0b7e5592713ca8d1b8e3a5c4f792db23ba1f7c81089e113ee28843ed90f9239e406c9139509156a3654a898a171cee3c7c78d93e3212225146fe9529287a537ca0c8f132ae6436484190d121964dc459e87e924c648d45ee937d23da419c81e8e270b7e515ca7b8ef52aae4ee49994dc79b8e50f43ef90d51bce450c81f832f229540fe9e88e9713de4b6c8ee8a211d0a1f6c9f19463128a4b3c87b9513142a3c9c78f8e6124da420ca2e901b156a43aca848c4b207e1fa46f3914321fa47b486a937d0fae1fac8b9853f2aba498c91a943f017602cc7948fad1e6e324c66f94c51cf636fc6e98fa926165274a194dc7a7a21fac3ed853f21f2371c7eb8e192aba4df43eb8e9722e64314a1f8da718f652441828d971cf64c8a862c7db0a7e43e4aae8e970a02431427484dd2a5a3f2c7af9207201e4b5c3e58e34a18b288496d91dd1d2e27bc74287db27c63f5c4a2941927a21fac9be87d722e640f487b8e612a2628547938f1f24da420ca2e952925ce43148c290e121a243cc6668b6b29be498c91a8bdd0fbe2a3c881903f1df21fa459e93af24b2312c80d8b31206a2ad49138b471cb239b4a848b63165a4ca45a18b5f247a395c5f092e0a1f343e43ef90cb22d943e63ed90f91d922a3c51093e325b64774967894521ee39846668a1129024a5487890d522064df43eb8de7225e3be46ec8fc72636542491390e91d2e27bc995939d1966393c85a93f313b2275cac794fb002a04f47f091a51fe6522c85d8f6b0fe94c6e6f3931b0fb643e47648a8f14424f8c86291851db64b6c8ee92cf128a43dc73092e5199a285c73b8f1f1e36420c5089481252a43c4a9492e72ad62d8c881912f1df23764a6f90e121a248d45ee937d0fae1fa459e93af2a322cb474b8b4313de2d7c73f914927a21fac5b59173247a395c5f09259206a312c72c92e1a5c22f7c83293ab16b254349309228a4b3199c3e59258a2931f6c87c8ec9151e28849f190c5230a3b6c96d91dd259e251487b8e6125ca333450b8e771e3e3c6c841923517ba43848688a1129024a5487895292ad644bca6f91031df21fa49d78b3d165a2d0c5998fc725ce4bac78a91491dd61faca178fe118964f5a775d1031df24ebc6ec94df26fa1f5c8b98f15183e2a3c51087db27c643148c28edb25b6477496790f71cc24b946668a171cee3c7c78d90831422520494a90f12a524b9c5b18b5f1cfe3a5c4f7923517ba3bac65492291bca50346f88c4b21713bae9be87d722e636fc1b0828f1dd548a66df939127e605dc9ce92289ed70c4c3f59173046e3dac6df5149a1aa45227e3d0d5247e452291ad2351f8e43f4a1e87de9f8f3b5491f8fd71c3245bc7e3909f1d864bb427d537d9d2e4df43ef90d5203a50fc3ed94bb229648fc94693031bce3b1c68490811fc645ac2c991311b2e54b495390fd25321fa48f683cb260e196c6cc501da6fa))) (q (q (ReplayFast.packedGroup 6 0x3cc4a848de92ad64d2486e4cbda46a3a5c66790cb287e46443f9952f0f961f6c8e78d87210a48fc7f08b6b0fd6365c937906b13de4b6c8ee951328c6251484d928f207a43dc7308ccd142e39dc78f90d927c650dc8c290e1144249b484190d128ba54a49739237197a0dec6b0954b264237749b88b3d189649c45ee90bb291637649d78dbf1f7a2cc49f993f5168e38b487495092a322cb45a190dca10b288491a90cb232250fc667923707024cc43f9952f0f961f6c9478c4b2136421489981b3223e552472593b31bb24ebc3f58b6b24454a3e91a87f326724a3aa97d235199e1fcca979339251f4a3c3ed552fa19650fc8c8923721be48d43f9952f204e1b547b8523786061fac91b93b3a46a1fcc9d98cfb1aa64242667d0cb232250fc91a87f3199e48e418192371cbd48e691c90cb287e464491a87f328c62514667930b2176522c84d87db14423b243ef910319f63e5c3f58c9f1ece3584a0987d721e637748f381fb241a47c48c08f6d067202cc05a906b197a3d6c6df8f2f036a06dc8d1800d002600849424f2fa46a1fcca1f919126621f6c6b08e9713de4b6c8ee8a211d0a2a3c797951327c628547938f1f1e36420c8688f8f1c0d43ce8659191246a3a5c66787f328c63b243ef91031f2e50fc7b3865b0cd235844f792db23ba3a145478f2f2a264f8c50a8f271e3e3c6c84190d1128a4b3c87b945d2a524b9c8798e61199a33ec5b587eb247237d46258e592616307c9388bdd2176522c84d8ce5156a489ca84956b1ec62d8c6599033265247246389069182e30548ef87b30f720c643c490ef1bd243746688b53257a341c59e8df3007a33a4a6c904722f933968659191246a333c3f9943f0fbe440c67d8b6b0fd64b3c625946326162f7485d948b2136556c7bc906b220e339477c9411226133963ef9507246a3a5c4f792db23ba3a145479513142a3c9c78f8f1b2106251487b945d2a524b9c79790d11bea396460f87f324e2426c6ec93af1b7e2cc40bb93f31dee33949e190e92a1255ac7b195431b5604e46f4951b257a437264fd0cb232248d466787f3287e3b243ef910319f63a843f55223a46a3a5c4f792db23ba3a145478f2f2a264f8c50a8f271e3e3c6c84190d128c625143ef92cf21ee5174a948e61199a37d472c8c1f0fe646449388bdd244e5424ab592231bba327c7c78b3d2add488e54792db23ba48d474b89ef2a264f8c50a8f271e3e3c6c3ef92cf21ee5174a948e61199a489ca84956b156a3a1484192e71e5e43446fa8e59183e1fcc8c8927117ba42eca458f63196640cc8e48c7120d2405c60b8c152446477c59e831921de399c11c8de9066243749449261257a4bc46df813922813d8e4ec89d72b260504aa15239a1964644a1f92350fe654bc667923919f61fac1818ea0a473432c8c8943f246a333c3f9952f1f2e48e4a0c90d6a197518c3ed90cb1ec63fca865c7db2196440c7078d291d8e0f2c6d68e2b0d3a355c91a87db0fe6473c9b88d870e8a365c6cd910921f654b48ac8d4d0cd214e42ff8d7326ce3f4494d939e9b5b3b1c6d686a124ea4ce48e74d299c1e52b491a8df5189639643ed8d2921964b3c88189450fae4dc459e8d4f1df236b43509153227245ac7f18f9120863ddca1e8b6b269644148e74f778fd6197c7bb934aa087028c8218fae9a9f2ad43ed93e325b6477491a8e9721ee2884a2e90eb2a124ebc5968d4f1aae1fcc9388bdd1bea312c72c89ef2a2639846668a171cee3c7c86c94bf24da54a4973956b16c635dc8c290e121a243cc59e920116862d7c73f8cbb1c5a43bc6f2950d23c639f46894cbb9bb2353c6ab92350fe649c45ee8df5189639643ed909b29c64fcc6df8cbb16b239f472b8be120c22f7c83293ab16d64ecca1893d11e82307c6388c17182a488c3c287b30f7237748db4cbb96a632ec66283829c1f48d43f994ad24e22f746fa8c4b1cb23a5c4f792db23ba544c4a290cb259e43dc7308ccd142e39dc78f90d91a522ad4a5f87db27c62884936945d2a524b9c87595092ad62d8c6bb918521c2434487991032136383c9f794bb201e481c3f58b6b0fae4ca488d8faf29b2410c59e943d1aae353c9d79201165a2d0c5af923d1cae2f848308bdf20ca4eac5ac950d24c243bc6df93f31c5950f691a8e9713de4b6c8ee9513128a432c96790f71cc2333450b8e771e3e43646948ab5297e1f6c9f18a2124da5174a9492e721d65424ab58b6326521f5c3f9927117ba35dc8c290e121a243cc881909b1df250f454790b516be540491e8e5717c241845ef906527562d648f28b5516a6498410e82151b7e3ef49f98fd325de4e74873803f21de27644eb8de5027a13943fa8dcd20a542d68818ef925b6477491a8e9721ee5174875950913de1fcc6f48b4321de2cb471691df164e2c9485a90690bf647246598c7719d242042e2929b1a32559a88dd2351d2e27bc96d91dd2a2639846668a171cee3c7c86c94bf24da5174a9492e721d65424ab58b6316d64ca43f587f324e235dc8c290e121a2440c84d9107014a0a3c930911b1f362d7459e923d1cae2f848308bdf20ca4eac5ac8de9168643bc5968b27164a4ebc2fd8ef9287a2a3c8ef9069239232cc63b8ce90b8a4a6a694d2dd21971f7c8658d290fae1f6c7b29565227e44d40d98380aacb48d43ef943d28323b243f985bf2196) (ReplayFast.packedGroup 5 0x3bcc89f8e05144248dc3ed8e97247e49243eb90d720d6511c7a48b6b22e6406c9c64ef38fb648dc51090df1d2e27bc7348d77230a3b6ca5f9463128a471c4f089f7142e529c78f8f1b25b24b9c8dc90d10fae3d245b58ef328464a243f980c9196245cc97893fd1b7e2d84a8593f32652417c82e952320d24a548f091df21d643bca848b332ad637a485e90bf21b944d691b91351d41432e8658db31da9440691b87f306c64404aad535fa6e21fa28b6ce0522d94cee702933b26be45d299ccdf518963962702ce052672473c3ed4e05a46e3814a1f87db279234cc8408e97234a4b747a494610fbe1fac6578f5b1d5e0dac7619371239e1fa43a28d9729a2366c95783c51e6a384c63d87d71ede15dc8888fbb0cb640448f68d4b28f9381691b8e05226a4cc2702d23721be3814aae8c1f1d2e4dc44f787e91e0e1fcc9388f5d247e41aca2387db144235843eb94ad17ba47c48108ce7198e3abc734894509ba13a46788d771c2a1fac5b591851bba365c8668c4b24de44d48b9943506f6552c9de903d1b8633bc8ee8dfd248654aca718e8521d6420c96c8a8d2a6247ec78c950921a24b9c96e8f6521de55ac6f4948b27ea43728f8d2371c0a3d743ed8d610fae48fc9b887e91d2e1f7c8f895072776380489a942f239e3ef4a1a837b0fd637743a2829b1b86441c0ba8ef727ba3b74aaa4f5da46e3d74aae8d9323223c1c3f98e050fb644d48e794352a964d027aed55d1b2646445ee8f071d2e27bc60f8e051eba1f7c546952ba46e437ca9595931cd250dc8c28edb297e285466587f324e237d49b88b3d0fd21f6c5108d6128c63c9c3eb94e3128a3c7cab88c4b191e3c6c7a48e5925b21fac5b58c7125ce45cc9de903d1bfa328ca84956b1bd22d8c5af9329192d3d76aad92369e0f48dc78387daaabb48dcaae87eb1e921f6aaaed2372aba3d743f9555d8fb648dc7ae8e970a7e55743e58e0522fa356488186cd0fbe401c27d85011dc61dd46798eb9258e3b346cb947f0cda17246a18cff1c2545f67028d610fae3a5c29f955d0f9645f499d8ef91d7a511427d8ee3257e3594a5c922f0fd145f6702917d26e232e43f4930b1a3e3d6286fd0cb156d48de3f090cba1964dc43f450cba19650fc8c8923721be432ca1f9191199e48d43f9952f0f961f6c6b092372a964a3c8488e9713de4b6c8ee951328c6251484d903d21ee39846668a171cee3c7c86c93e3286e461487091cf1b2e37746c39371167a312c9388bdd2176522c998837b14425174936952921064b9c8689085247e41ac9378fe10fd62dac65e8dc11bde440c88f8e190fbe2a34a1a93f52042370c65994e32656)) (q (ReplayFast.packedGroup 3 0x333465994bf142e529c86795231e3e4a5478d90f125b243ac973950b2a1231c4ab58c17182a2d8c3c28311062e4ca4677951d1b56439ca5a4f798fb6381491b8f7921964dc459e9463128a3d2474b9447226a41ac3ef92dd1d12522c6b087d7220245cc897935f246e1f6c51090df24e22a3c8dc89ef0fbe4b3c8e38e85297e4344a89910317ba2daca0c8ef924b24ef46ec93af183e43dc6df8e61199a05dc9f98a17294e4e447358f1f2672433ca918f1b252a4b6487890eb2a124fe482f9016a0d748dc3ed935f1c0a41aca23923f1ef2432c5ee8c4b2042492486b916d2192331c3eb8e1929be5114a988575125a) (ReplayFast.packedGroup 2 0x48dc3ed8e051e921faa702ce0526be48dc3ed8a2121be312c9b88b3d28c63d245b58e9713de25148658bdd1ef234c46c9955b21ca50943f98df52176522c3ef8a8d1e7649c472c902124924cec86b8e690fae4c2ca0c8d7722e6307c9de9185207a477487b8edb13c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1100000200000000110002100000000120120000000000001100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1100000200000000110002100000000120120000000000001100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1100000200000000110002100000000120120000000000001100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 113, 116, 125, 128, 164, 169, 184, 188, 225, 248, 252] 0x1100000200000000110002100000000120120000000000001100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 82 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 17 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
