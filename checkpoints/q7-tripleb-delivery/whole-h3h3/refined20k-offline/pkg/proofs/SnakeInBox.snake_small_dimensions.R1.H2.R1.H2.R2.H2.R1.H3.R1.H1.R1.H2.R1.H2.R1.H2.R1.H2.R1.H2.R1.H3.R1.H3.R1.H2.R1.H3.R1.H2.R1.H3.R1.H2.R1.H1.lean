import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b9)) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21642b819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x2022043f861) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd618c2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe1642b847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x79072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e324638c3)) (.fork (leaf 0xce19431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b45588d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0xd219431845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c456831)) (.fork (leaf 0x1aa15429845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc21742a81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1941a825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5589b)) (.fork (leaf 0xbe15c29847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ce38c63867)) (.fork (leaf 0x106a0b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12620c09803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c61847)) (.fork (leaf 0xe61ac33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10616f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea39452865)) (.fork (leaf 0xf21dc33857) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f821) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642b855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61bc35863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x63e)) (leaf 0x1622bc48831)) (.fork (leaf 0xea1742a853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644a889) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21642a819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba13425845) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1642b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3a473867)) (.fork (leaf 0xee19c2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1d21c434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619431823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(finish h)⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10f1b3)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1b62744d81b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d85d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61b435863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e334658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc39853) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d432855) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1a433827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ae15c29817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c434831) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2d44a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c66891)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842c821) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642b819) (leaf 0x120890))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3783f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0xf61bc3582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bd)) (leaf 0x1822c457831)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439855) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b21642b819) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239464869)) (.fork (leaf 0x2022043c861) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ae17c2c857) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc33837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x610a212422843084)) (.fork (leaf 0x13a2544681d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa1742a845) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xea1942a835) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12a824))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac2682d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e29c4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021e434859) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619c31823) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224446889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c437851) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc5388f) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d452895)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc2b837) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5702e)) (.fork (leaf 0x17627c4d81b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4888f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3182b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1d436865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10f195) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b454831)) (.fork (leaf 0xea15429845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d439835) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642a849) (leaf 0xce595242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1d1)) (.fork (leaf 0xf21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2844f81f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39857) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x114a27)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21642b855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61b43584b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0x12789e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xb215422815) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394718c5)) (.fork (leaf 0xf21d42a835) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x110a1f)) (.fork (leaf 0x1762744d893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0xfa1742681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc738af)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xda1ac1682b)) (.fork (leaf 0x10d1a7) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469853)) (.fork (leaf 0x1d21e434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2c45782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215c29847) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1cc33857) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca33462845)) (.fork (leaf 0xd619c32863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642b849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f87d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x115197) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bb)) (leaf 0x1822c457891)) (.fork (leaf 0xe615c29813) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439865) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da374688cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21e42c857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043f841) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61ac2582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45a899)) (.fork (leaf 0xee17c2c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0xce19431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45582d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0x11a804))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1b435863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xd219431825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc31853) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2fc578a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c456891)) (.fork (leaf 0xea15429815) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161bf)) (.fork (leaf 0xc21742681d) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3946686d)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c437869) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21dc33837) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842e859) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744680d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c2a819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3184b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x16629c51883) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1a432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1742a853) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346284d)) (.fork (leaf 0xd219c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xee1642b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c63867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4d897) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61ac32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d459835)) (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39867) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce19c23827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x20230440841)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d83d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb212422809) (leaf 0x420740c815)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762d459893)) (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf21d432835) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d81b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10f1ed)) (.fork (leaf 0x15226444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea2f45a835)) (.fork (leaf 0xbe1642b853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x72064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e27c4788b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a473869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac2582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x114197) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bf)) (leaf 0x1e22c457891)) (.fork (leaf 0xb215429845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d439835) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722644a889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21642a849) (leaf 0x121892))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x20220438841) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x130830))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d454839)) (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619431843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e634c59873)) (.fork (leaf 0x11518f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x1aa1742a815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5)) (.fork (leaf 0x1762744d81b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe15c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b899)) (.fork (leaf 0x1da1b43584d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1b43582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19431825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c456831)) (.fork (leaf 0xba1642a815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c6584f)) (.fork (leaf 0xd219c23827) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021e434839) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61ac33863) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c434851) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c45788f) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842c851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4888f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642b849) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3785f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61bc3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1662ac51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1b432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822c456891)) (.fork (leaf 0xaa14c22815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1161f7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b235c63857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b452825) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61cc35863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d88b) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235462895)) (.fork (leaf 0xf61b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b63346588b)) (.fork (leaf 0xd219422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61dc39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432855) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62744d893) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1131a7) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc5583b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61d439853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1642b853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7506a)) (.fork (leaf 0x1422744d895) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c32863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3746d89b)) (.fork (leaf 0xde1ac3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1b21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043f879) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f42c5437b86f60ddc0f3440d967613fc28380ab0a7e07fa204cb3503121704108439586fe0e52203c207103e1e043bd4405831214b21fecb41103e0f465748aca879705f414343c988e611bc0ff43878f5a0e1a1e3cae1152e2c821e2c00915422c0c59243c395a22d021e0ca13142a07e21dfcb41103e2fec0fc8a1315a50ef649c893304010eee33381cf05850ee65838b40874712fc300439f89a20e7631f85f68737278c4f48b4c872f266c1cb439983be260c1cbc99f04010e561be81e6872718fc1c5c0a104f90e1e3cb8a150ef50e1659a87f517e61fba1b9c129025607fa1b8cba9107d0dbe57d8ae90bfd0db632085f686d717dc1b4c4030802079a1b3c287172e0a0a0efcb3912fe077c4c143658f2e18fc59e436387fe0ff40f3436187ae0f740ff434b9ff2402212ec25d1c710d2612e8e36868f097471a432d84ba38ca195c25d1c61057e0af8d4e8653057c6a6432782be352a192c15f1a910c8e0af8d46831b06346a04321831a34fa18fc18d1a790c760c68d3a8637063469c4235846a348a18cc2351a410c5e11a8d1e862b08d468e4313846a346a188c00b1a250c3614a8cbc85ef0a5465d42ef852a32e2176c295196d0b960ad8c9a84e709cc64542df84e6322213ac27518f90a6613a8c7a849731b414c824b18bd0b7614c8c5a831f2cac0c742bd868e22fc59d42b9967a2c1c46a8a60856f2cc405384a702350ad61bc858e854f2cd43fa8be10fe50a963ca87f285471fdc3c387cc84f7047c59842619c9a235c727425d9c5a0004717421184222cd2015cb31023600ac090405d875e01741db424f96661f345ec87ca847b0fd4237834d08cd08e66498c95012b1bbc04a8b38846b345c1038d18831b34d469b818b83161e640c68b3c8317062c59a42339a4a2e3c69341c99aa2354c0ddc1bb03922ccc3d98b3482bf350c1098d448227340c6808cd5170e335a005c00b19fa33b2005c2a302260a5465f8251196209ec65082731922057c11a8239047a093c119800b200e4014610400b801630ba119c2331879093e12e8c46847b093c62a4239847a319211ac23518e9057e1308c8282270a54128815b04e609d46688cd3198232f46568caf194632746458c7d0226092c11c8c5d18be3164626815f1895044e6368c6702262cc2151c29504a2056c6738ce919aa335c14d8ccd197a32bc64d8c9316e2325214dccd719aa2e046604299853231241018c4a853308e462642959966083c65a425182b609ec64f415b852a0a64128824b047231bc6388c6918ba317c62c8c4d02b6312a14cc27518fd0a561398c8c84f709ec13a8261190109ee1398c8e84eb31dc0018c7884e732141028c8684c308d41288c72846b08f411a8c62847b093c11e8c52849f09741278c4484bb097413090052006307a130c00b185909761198c3a84a308d41258c60846b08f411a8c50847b093c11e8c42849f093c128900320023072128c00b1855093e1198c38849708d411c8c4e846b08f411a8c40847b08f412590011ffe306a125c00b185108f61198c36847308d461f8239047a3ff47fd8c16847b002c6124239846630ca11ac23504723ffc7fe8c188473002c6134235986a08ce5958c3080172c9c611400980122f5c005422b80122f54005421b80122f4c005421780122f44005421580122f24005400780122eac0054005800a2d740034213800a2d6c003420f800a2d640034003800a2d5c003400180022d54001420780022d4c001420580022d44001420380022d3c0014201965a2ca45a441ff96562c9c5a341f996522cb45a241e7964e2cac5a141e391ca001a0f0c8e1000d077e46f800683bb227c00141d7913a000a0eac7a5000d074e3bc8002839b1ddc00141bf8eea000a0d9c7730005069e3878006834b1c2400341a38e0e001a0d0c6e30005067e3708002833b1b74001419b8dae001a0ccc6d5000d065e3658006832b1b2400341938d52000a0bdc6a50005057e351800282b71a840014159800e1a7c0024157800e1a740024155800e1a6c0024153800e1a640024151800e1a5c002414f800e1a54002414d80061a4c000414b80061a44000414980061a3c000414780061a34000414580061a2c000414380121a0c005412780121a040054119801219fc0054117801219f400541158cea0022088c66d0011043e32c8008821b195c004410b8ca60022084c5d90011041e2e9800881eb12e400440f386e60012078c371000903a61b6800481c30da400240dd86ce001206bc365000902f61b1800481770d8400240b98656000205bc329000102d6190800881670c6c00440b1834a0012057c1a3000902b60d080048157067c0024097833a0012049c199000902060cb800480f7065400240798326001203bc15b000101d60ac800080e7054c000406f817a0012036c0b9000901ae05b800480d302d4002406781660012032c0af0009018e056800480c302ac002405f80de001202ec069000900ce033800480630194002402f80c60012016c061000900ae02f800480530174002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x163c59f46d194762cea367c7cb16651b363e28b328d971f3459946c98f8e2cca363ca3d16751b161158b208d872b345a046c195a22d0235fcac916811aee5198b3a8d6f2b4c5a0467b959e2d022fccacb1681047608e8b308237046c598454b8bf22d02004c0090cf50c5e2a2854b16950bbe59d8a910c2e171213ac31705de342c0898d0d166233b46788cdb04ea034c66042ef85de33b227cc2ff05990e0e77884f91de507ae0f58b3287030e041c181e68d6b2cc4185805302351aae6c387ff1b11108e2118b3a8d5313240f344258012199433d402f80be00bc212412182422cc2152cb350fee0a92353c9ad136a2d32343c68718d50bbe1778cf4888f111c7e646a5888e3f2a11cc239192d02a60548ca68d47029c185827c8d4309a45c8826c8b97172c2dc8b4a87bf3a7c1ef8ea08d3f3bc44d08ef28d3b0ebc07083b08d3700140ff46999c260c0c70846979bc636fc6e346959d3e24ec7504693965e03e45be80f68b872a9c2e18b3c8d23062429a468f876e2d841d9468d86862ce2345c28504fa14d403285e880b7016c5984689967e13542c2c5c10a61086610c8b348a6316345dd8584891b2cec1a1862509fd0e764ce899916990c464a98955073a2d0217bcb3b067e14fc28142e58dda1bc414dcb2f02022d8407e4295814e0946324827c846b06e416982c884670b64162418d8bee2d020bac1b9058905ce082857882bf12344d08b3882b72cec262859b09fd04962988b3c820b05cc0ba8b3281ab2cc413d8b770249002e119868902be06341398d33046a0bdc172800b02b6094414a8d131a2a0a6c0828cc11a0634046498c9501aa1cfc5974105993632bc1888cc11a02328c0828b30862332f46558cbb199e338c6768cf885cb0b9466483110226337a17bc31102260bdc6718cfb00163452344c1c91ab908ce6b88d6f0d12357c1198d608d1309cc697832106520c660e48d5a84e70c6434482ef19f609cc17b8ce48d1334441778cf519d90bbe1398ce119be0a6c13ac24b198909ce12582e51995092e17786890d1609cc13a868704951a2e11c8c988d1302a465446879662319c02d8c68800f387c0038e208d0b396c0028e5c8d0739a447a8e6a8c272cc479684ab1e5516c62d8861316763e7454a8f9e8b632ccc7ce85b11f3d184e7ce85771f3d111e2238fc90c2e3f1a223cb3b088e3f243098fc6888f111c5a046819fd208ac7f5430d9fe200247f942f785ca333c18680a904a232b2172c2f70d0208e41724681815232aa11ccc9304722cbc0488c9484c3393c1308b3d06be3932159cdd305663752054cca30152329233fcd011a061da43b382008753021c03e43a596720ea41d284368cfb080433cc20f03fd19de1ab8381065d19d65a089590c6119ce35687ce8ce31e543f845579f02155c7c145499f0215247c1466d967628e46008a3a8cd709045a5466987e60fa40ff46618c92196432dc5ab013e07fa32cc1810b5d195e7788ef308ea26dc59c465596822b246068ad0856b2cfc2df82b48c27184c329c617167517f62fe8b408c87117c06b846486cb062c1b28797167a0d742964637966606e42d281ec8c671f24599461795ce185c5a0462d876e017459d850709fe03c4316463195c6281c569462d815607fa315c5950b422d2a310cb4b05f20a2c141461d96e609aa30cc28d02d609b2305c37303fe010408146058c3a0a4413445f3830e09f202dc6c300b62cd22f6cb3b0b3a131c27f45e98a7e15040ff45e38192032c0f345e189be13740f345df967222ec4e789590bb32b8c2ea45d79672260c60089848bab25fc59c45d38c1e131430045c5946a2cea2d7c28d050916ae13e8283010216a614781fe8b3f023c07c45839f0229dc7c1457f936626e4100457b90062d322bcc26716da09aa2bbc59f167d15d60b684268ae71fac59a456f967e16345de85868acf2cec2a0816d0a09033e59880a3019e04822b2cb3d06aa14fc29b8b950a61158e4f289ed169915761aa847f08c1148e32086008a2f1dac3b68b4c8a17204c4078b4c882b25b420a44fb9f9e193c7e844479f8e3f242238aeb16710f562df83d489f326a44d2820089ef36346d044f59ba60a4c6ea43d586ba0f52091c123166113ce59f84d10b7e1382278c98716711086262842089df15745a544ed94ca301453444eb8f6a13a63c1877a89cf2cfc2c28bcb0b1113862c28b3e89733ec410b8fb2896f2cc417f8124896b0bf416144759de211d477944b39f023e0c53e8a7f040112c60928b30895f0fdc2fe411f96622dd408f449f9d863b6224acf39042a3cea23ecfd308f9122626885f689072f0c2ff4481898a17e210dc21b1fb911f610d8fda88af115c59c44078f5a1e5c203447794ce2cf20eacb330f9207543e344718c2a17f2236c4c5167511ae40c877a88b318542fe445788662ec421a44558f5e220c3fc87f2889f1fe43fe8b4c88933e042a18f82888f3f1c3138fc8888b24bc5f0892c84373f5c10d8fd88883209441181f8887b23ac20d443b8fd62fd43f6443991ae2cf2215c881059510a659987c717ea1f12213c50317621412210c421168110960c485c10439108e45d8ae314690e661cc8b38884318442ff441f967a0f0415c441d8a662edc29a441b92c6279c4e4441592d607e20bac1750f1e2cea209c305059510462fd8b40881f) (ReplayFast.packedGroup 6 0x2dbc07d479f8b360de42c5479d811603f23adcf5d1ee10c9e7a68f21064d1d4677b8f0a862b0c54773474f9d9a3b9a3a6cecd1dc11d2e7528eba8e93001c74747479cf63a3a341ce7b1d290cae19586828e8b37646f7473f9bb237d2275c4eb1b851cde6d78dc28d6736bc6e4431b863636820e4c1c91afd1a666b28d7e8d0b07246bc46819aca35e233ec6510ea23be2328c3150e9e3b8a18ac3150e9a3b3a18ac2dd0e963af216ec2610d323a9a130c0070d0a3a42003c26105ba0c540038e4284c3098473e42dd8c420b743a48e068c4316c43a38df08b6316c43a28dda8b6313ac39f8dc489d713ac39b8db089d70c6c3598da286471834303862086370c4c1918d8e8627072418d8d7a83930c4c0e48d66806b003c006820300aa0dec01a407d840a0324042807c87e70fcc49f894707d219f2235c7bb1416081c3cb878508d512e61038a11104613aa0c8c6510321092e125875a8473092c67882390d023422189c24b062616c467944478972111a3abc4b90ead1d4e3a987568f373df47c747999efe3e323c8cf7d1f191e3e7aa8f6a8eff3d547b4477b9e2e0d1a3bcceed1e091dde7778f028eeb3bb478147739d863b6a3b8ce9b1d611dbe74e8eb08edb3a74759476b864a3a1a12ecdfb04b91d966fe825c8ec7373c6f247619ba2379a3afcda91b75002e0058d9a8ebb002c6cc475b99e20c4a125c75b0496331a3adccc319b90c367f0830c86533f7c18643219fc23f9218ccfdf1fc909ce1398d82853309cc6c0400b84e6002c6c24275853235a2139c75b06320ca4190827504e634c23adc2991ad91d6614c8d6a861b3f8c186421b9faa086a223cfc5088d1d5e7e184468d4b3f0435247559f7e1a9225ccf9b09711d4e7cc84b88d0f3e5c34346139f2a1a1a1a4cf9306910d1e7948346865b3c9c19644959e4a12543098f32892b12547a047519dbe1d3e765874d9d721d2e75186999d1a1a161308e78864b392c192431f9c920c7a18ece4506391a0e720831484c3001c34186851c7e098472846858d0a397a341c6831cd90976707825c85db383417642df9c120b7a195ce0505b9001e3a4832b000e380c34c8e14800f001c71147499bda1d1e6eb87459b821cfe6d687379b3e1ace6c583239aee0c6e0e48d628627341c11c41c98d020724191831b1a52341418941c983923552340ccef0b63330c66c40a998b202a21a5cc5701510c361a5830d0d023fba186c30d1fed0d2e1a585b10d023fb22d8c30d1fe912e625c8faf0b623e9225cc4b91f711a1e3438fad0b623e8a343c4b91f6d0d261a48fab0b623e821a4c4b91f690d1e1a386131e6d0d1e24a8f44865b0cb43098f34865b12547a14327864e184c7984327892a3cfa192c325064e098472c43278d0a399a192c6831ce90c7e18f832504c2395a192c6851cc90c7e3418e72863b0c7418f82611ca90c7e3428e62863b1a0c7384315862a0c741308e52863b1a1473043158d0639ba12ec25d062a1a6470e4315800e38aa176c34905da1a6470d42ed800e38a216fc34705be1a6470c42df800e389a16ec32d05ba1a6470b42dd800e389214cc299064e09d4696831e853307246ac423984720c9418e83151a5508e60e48d5681530bb4054823905be0a6416e868689af1acc0238b2e8997135c59e84cb141a2cea39acfa70b863ea2399cf1d1e361ccc78d84991e391cce4ea8b38895712ac598457b933a26642bd839686d72d0431e836a8e632d04320836a8e5f0814050807c82bb081c0e1818302b91cb6169817104d51cae00088f1119e229a393c1b9046519c659a87f70ce11a36102808300f9141e5728b3b15da2ba434685068cef000433b467396661fec339461d840a0304050807c82d70a340b5861d0c3113a610384e88e370814052807c8e33081403e4575967615042ba46318c622d022d7c17d0b5d0cbe000833909820cba38bc205010a0fe403e4185840e07040c2815c8e2b2c1c59e8b09080910ae439842a85470a8c59947138a4a14a413e45db85aa0b2a2dccb4115ca283c5654387840e0e1a1cfc39f168114c62988b3e842f16e410b854507c6176a388c465176e119a1d4c0cd040a028c1fc83a88e1f11a45bb84628e1b0b145cf82c68a072cec07080f10a0517ee2fd8b40823f047c0914427884e2cea203ca15080d115622a8b34817f083c05f470b8fde2cd22ffc5ff168117de2fb8b408a5b14b459e47098fe22cd2383c7cf166510be2178b388e0b00044534703946e2cea380ca6316791bfe5358b3c8dfb299459e46fb800a239a37cca6116791bde5348b3c8cdf08ac33740fd81fa2cba37ac749165d1bce4c08b38878b27b41e2418f8316063a378c001065d1bbe4c18b388db7000c36d4215842a281227fc4ff16751b9e103815c885b10b459c443188622ce2219c433167110de21b8b388977085425d4435886a2ce2371c2130f551b86102807c81ef03dc597410182022cba07cc0f9165d03ee07d8b2e81ff03fc59746df840600d21bac00506e91b762838b3a89fb13f459d46d98a062cea280c501167514162828b3a8daf14bc59e45378a6e2cf229ac535167914ce2998b3c8dab085c2ed41f383e62cca0f6c1ed166501c6001807083d307a459941ef83de2cca0f8c1f1166516362c68b3e8b0f161c59f458b8b162cfa2c4c589167d1b4e103877a8b1f))) (q (ReplayFast.packedGroup 6 0x1f2426f83b48f932d0430a85fe876b0d8c3e443ad875a2eec1da477b96721dec21648859672023c47e86250ef72f042174733893212ac4e446f384260802342cb3911461bca18dc7351ae62cbc4428cd70d0a2cd427b88b706350d2e399877a864f231c399832686930d2c1a444958e6612523acc7350eb10cae41b832a800f1cd441b80a9000e3a5218ec837063916c639a80a90b6237d218fc837063d1dae41b876a85331cd414c42758e6a09d20e4c0a90e6a0722139c73504e5098639a8837015209823a4c0a90e6a20dc3a444eb8e6a02a42754651815220dc39a865085bb02a439a883705ba3aea49ac0a90e6a1a12310c73501521882499c0a90e6a16c46f749318e6a02a418d43138e6a02a418941138e6a02a4089475f80161d7a18ac735106e02a418a475386961d4a223c34b088d1d5e1a587568d0f0d2c34346138696184a3c7c8c70f1d1dfe463877e865b1ccc19643478e663c641a3492f918e3d42390c8c71ea51c7638e872103f124ae4f086c49253061c373492385fe176a0e2c35b08bd07060e081c503cd24860c48284923f12f459e491d839e07440f349138b162e8c2c7484b89ea3782319cb330ce61ab43fd8632908f212c423820092172cf410087d7119211da484cb31094e048413d80a300aa079a21ccb3305b206e40f5435f86be10e2482c0ff16be03f2426c8cf10991bbe3798bfd0ddd225e571889692072ccc383863397de18ca3dfcb33008a0b8c3df43f39d3e0fcc7504901967e17240e584e091ff00ec07c48a593a6229247ecb39011e1894216470d85aa1c3211ccb391d9211d411c48f9940e1f5c36848f7838e0bf416448ef90f61b22473cf81115a3e0a472c2ff018a0b1a471c0a90e6a0c4c27b831b0d5635d2470c5a503720f6e2c38bcd0b110f661ec83db1695237e04780910ba9237659780fb16da03fa46dcb3f0b4a06bc2c548d982e223622cfcb2f008a125c2cf48d9808a16b40fa48d785fa0b2a408cd8710de204459948c384361d5423e88c2918329dc2a98b3c8ebb21cc0478b2e80171cd43ae88d71ae62344460800a91af0a6400548d190de357a463cb3f1e8e132c7a447359a4a0414693434b8e6a2cfa054c8c70152135c1a548c796660d2c02480a891873f9c18648c184ea09ca45fc1b9117b16fc2c848b78d56358245ac5bf0a5922ce59980390b3a05c40f5404d809a00dc36f48ad950e2a1410048718922126c5a547eb90e21fac0ff48ab86aa11bc38748a99a0604c468048a780721b7a452c6ed0ba9228e5f184f091432354536489f838e0c14161489d96662a443c684288aef15dc59d450b86b21bc20cdc03d0dbd06660cd81990de910ee21d8b34883b142c36d40998bd2107203fc09900fd226e1828b30913314b429a8355015e07fa44bca070d85225659987f70f0e0a8c5ee87069127021430e48918b262d2a41ac2fd1069223e3fb8200911b3e247c584491eda3dd2445c8a90e0908be6c3822f1b11221e59e817f0a821072125c6ab1aea1a0211cced11dca3bea089c24b022608e2442c34b008e02a2441ce7f1d2521f66c3880d1b1121e67c08a871f0521de07e803101f121c659c808b08e6115a437cd87044e3622242cef1090a3bca3dccb3303fe1ee401f87ec8af715ec10a8b4c824b2cf40928bb50a6921a67b08f7490cf2cc4053811a90cb0c6419448599b0e20246c448518c2218022bfc12b1661069e778857f1de5068e0d381a30ddd213e0b88504834b13c40d285d4909b22b4382484985ea0c244174845813602fa421cd8710023622417c53d105d0b4616d82d116951df63be86d2907b1b4c0fc483b9dd23bfa03fc07f0dc120e677f8f12906f38ec1a28e3c906b071c16148338b7e163a418c2ff0585057e0af81fe905f14ec5a545bb8b762cf2183c307169520b617f8b308f631eb43d881f8905336cc6e347cd8f9a2cfa402cb3f0b8220122ddc53b0b7614d2413c2c317360b1a409cb3f0372203e59f859d0add202e5a088078c2a152a329c653167d201659f81c709c1194e0e385c909c118a631486529007062c37c47f58c92062435147df96761f5c3ef4345857a0d1459c47f391661caa3f8c5a5008a0eba3f7c28117260a0a30bc60f0c2d1fb659981ed171a07ca3f5cb39068211bc21b418d968219040c647e9966616940b887e9037a07aa3f4cb330b4a05c419c87e503d51f9e146817d0fa51ef63de87bb03f11f960da81e689db13b459e47e385fa0b323dbc7b70f6a07e2260c4c30982079a3f0c28f013e0a02274c7b509d11f7e59d86c70da222dc3c5820083c31b440f085c48fbb282450581f88fb722bc38247cf94121f3a3ecc6410c9e1afa3ebca7314ea08023eac4cb097a134459d8ae50bf1025604a8b2e8fa70a145bd82868fa3185430bc6170bf11f3e458872a8f9b161c5d0858e8d53131c354459f965e0b8c2cf47cb866e1bc23e4cb410c2a17f2238c47116811f1e5a086410bed1f1619d86f08f87087c11183c88f83060c37344db89b613640f347bf966616b40b881e9173207aa3dcc21f044607fa3d9c08f085d1eae1a185ad075d189e05280830e31185e30b862716751ea601d81cb0dbd1e9e5078a1103f11e9650788cd0e0912664ea849916711e8e77f8f0108ea3b947638ed0878f166c59f84bd056908ae4eb822b10fa0f1a3d0cb2f0202) (q (ReplayFast.packedGroup 6 0x2a0e148828b16952a0604d826894f7062c5344a79851a06044c0481f903e20840fc4a77965e0b544fdcb2f025227ea413c82d104d29c659a82fd038e10223c7ce0105ce37fa139c78f04e629bc6be427384e63652537cd871b1235d45d38d7294d73adc75a83fb12ba2ce22efcf810bbe3e0a534c7a71079171659d878d11761aec60885c494cf29d459c87d70dd20e62532c1a1039a07e22eec6290bba1b02419c4d51251201e04782e304c90d3e1a786f0880b2cf431f84048e072d041b188068da313444194421965e125c0228692844b2cec3818bff0da108862108b4080d708941108b4a80cf07fc249808d00c3019c0358061017d298e6b08699166636446c9886f1ae61a02530cefb1dfa1a7c76e874c94bf0b542f182c494bb2ccc3fb87890d95296e047826494b30fec4ac8b3894af22e43424a559ba60ab46ea4a53967210d45b984368c47188c3374a51858a2e0c1644a4f968218444f547618ec236fc6e54a4d8cce17842fb48d796762b942e2477f85aa0b32390c1c711ad06160b481848d171a2c59e434b86961c821a3c3470e410c761a3877e85bf0b7c18e4299853236523c7c2731b2d1c86390878e94971c847b34325892a3bdc788431f863e20dc1928e88943f0c7c742492f863e3a0a24ac495125d0cb678a832c9103034c59842eb81a62cc2173c2e716660bac4408b2e938f034c598489991322cf24d3c151143d142e00a850a8b5300842d4498f8702079c35489c691f323e459d496792b2263a49dc9a7167d1ece59c86250f650af645882bc923f169449d48d985c62362474cb3f15562a9448f858e909b23a442648e191c22cfa3f9ca090fe51e964b387a494932d045718a0715951e7e3cf8b3e8e330fe405280870e311ea61bf87a88d232cf431f8690835b014c0d6493d86fa134c49e454f927e19a44a386f28a933e047c185490a9d177e2b085de948f131c1fa833b0ced1bbe3778b389227244c59f452f967a02f4078852e948b20643c087b50da51f3e4ab87ce878f0f1c59f48119022362234cc7590d311e763ce8b2e94872cc404d81209483062c17f8286947f2c1c35b41e196762b8c0f04a3d95d219ea51dc4d309aa079a51cc81d0bf128de5a086670a9528d65718b40912f2d044a98b07112d28ce59f83951463166c2c34a259e260cb2326c64d0d6d287e50f8b3a80af015c36f4a2185ae0b3c5a5450b89b6142a50fc7d70f161c0a50cc7850da5285e3fd870881ff0bfc1b340f781fe2dfc07b4a0f899a133c0f34a0d819a03440f34123966204845b38122940b0d2c3bf4a039cee39fa0d6c0c3035a229a500c583167927fe1f683f1169527f6189893109ee21bc6b94269966204845b484b080c30184032826893f72cbc044829a93f33bec4fbc92f1e1e12524facd8704623622035c06b00de09a2033c06700da09a24f9c02100320bfc2d5488f8ff6223a09bcd031a0204dc59849f195e61b1241cc83906590fc674f83f11d410fb675083ed1d3d1d4674f8bbf1d410c9e3a8832693df25741fb8b3893d72d042a58bc50bfd12ee59a81c7097507ce59981f316ca07c24f4c1310ece2cba063c729018e2cba4f1cb3105fe0482482c905165d23be59986b111dd09be312808f04dd27865f4841a93bb00fc4ebc22303e926ee5f489c8914b2ba44524845914a2ce22d4c3731089124e14685a887b30f6424945358c2a1802296c52d01ba14d2448c1d1001a0dfc01d89ba875f00ec1d74317825a04bc18b837281df166444840eb81d603bc34e837293ab0fdc32085d2939b2cf450387d70ded271e1ab83f50f8927065838630937f0bfc1488635014e0a0a4dec0d10dbd26ee0f385e30dbd26de255802a8a9f153c5a545f38c9217ca4dac0cd135926c66f582c089df3e047c1855709dd211e6e988471ba90ec61d98bad076126b605186e0930f030406181e68bbf150c2af8b3d03fe29f44c345958e423d92231c0a708c512ee2e482108947023c2ef44938b2a18ac4a08493094612ea219cbad086526ae0c3812493531ba410049a78b921e7a4d2cb3d0b8214b24d1cb3d0b8214d22a8c55114ee2cf24d0c73b0e7207e24cecb390682266208ec11b16fa0472231c4651766118a4cccb39086e2dbc2184995868207fa363c6c71675264e59e86ff17e61bf204ac051023d0246048809493172ccc2d2898a932322b400181fe931f20745748ad48d8f1c0c5f786c6931b000c23f81fe931701140f542bd857a056a46ec04111b9261e0018200930b2ce44588ae309e1260e59d83430c59234e469870492f32b9456a473d8e4a1cf42bf897893030a145ba828092ff0b8c132497d82d213fa4bdc345116210ba476c8ed0fb525e65978041092e03fa4a1c497128500a601480d492eb0c0c4ba4977954a0ae24bac0a704f90406392873d0afe04024b8c30b042125be5038b0715a915fe392857f165d258639d841492b72534015864303fd031e0638b3092ab3a2c7548eab0d2a39dc3a3494d966204a404e8120929703e403380fa86db0db45a042379b0e362411b823f03fd252625380a708bd25161a18b3a92870d0c2cd83ae928304b40978b4a927b0fd41ad87ca92772ccc2cd8b3b0f1a2a543644717814a1c5a49bca9506f21622240cb410c1e1202463c6670bf1228e59d859b09191f265998171007a06dc0f543b59682) (ReplayFast.packedGroup 6 0x2e1e7408e928de726e43794b858dd226e42eb4b819dca2dfe7548b4d1da111de3eb84769003361c6c48237041e20023e4cb3305a61f225bec0050cfd2de677289f896ef37cc16f4b7589ee36d46e34b73814e2a6a5b8cb41103e0f425b7c14116952db605386b4955b0d5c3784a0f941e2142310c621065527f62af856103fd22b67c088ad1f051fee3fd8b348c073b4c7728a61155a3bea170cb330c0627f403582e103d91ea602980c30f510476053811c96d7062c13f4b6986d22142306c2e9093a18325b3c0c505aa13e25b2c37304d125f659d861112f91d263a483df0e952d8e31786070bfd2d863a3874a8543374c1508dd496bb1f9c32d4b5b813607fa57ecafd0d6d23160b486e688f3027409a8479017d222e28982948f0f231444546d98db22cea383cb330fee1e1c3834b598e4a20c459848b79ae622dc59a4b578c8616aa45bc933116d230e1cb86e90bad1a1e34388c290cb111c352886496ab12140ff8aab9de211fc779498d92a62aaa45bc4f7116e238a47ccef11de612144c681a68f172cec0a881550f1623e2382c8b1119e1c125a9ca57135118c632786410c6120064008809040105960b288328f4b22c43d24b518c9e18fc35b42ad9ba60ab46ea4af3841e080201bc03715e51bd63a4874a88f73bc423d8ef2832f065c37a4b4f91622112587c93f04012ab623a8ec690cb086c23e886494d72cf47b68f7515591d563aa847c93fb180c3048b4a926b18a457184fe91c7367458789fc815329ac6ce8b0f01510c6e5878d9d06351e3e6ce8b0f11c51d2e535874a800f3674587878f000d16c65878d9d0b611dce5358772893f29ac24f41c9961e07223a4cb0f1b3a1d22275cb0f1b3a13aa328ca6b1b3a2c3c3c7865092672c3c49a4621961e36743104931961e3674499475f961e36744984313961e0c4a089cb0f022513de6ce84f689f736743af400b9b3a002c6d48dbc862b29ac6ce8b0f0f1e0c5210dc4fb043511f627d847c969b29ac75f4b499b3a369a5a3cd9d1b492d165358ec0968718a430885f8924f06644934b3791aa1bfa579c04b0dbd0b7659e879514ea2bca01ec03d0069059e0b386e682f305e437342619b3a29ac58782610e961a5c16e48c389f61d5c46148ad9182083c4564b2d8c522ca43bd4b2b942e2ca6571808f1671269632489a485530aa45a5473f8e7e0b7a51ccb4115ca28e20f5c5ad03d52ac60b48ab0894b03cc05881fe8013129400444f1917613c2593cb4112b228f234bc7511d15185e6e686968563183c5a086290c2e305433d42ad85620ab40ff47c182ce1f02425cdbf1b96212a36cc6dd17221b62592c5951ef12c8e47888f303f12c8624b83ae963f0bfc50682c696372cec1a1815a8fcb06f43f2416b82d62c6a26bc7450655012626b8049166501f605283f900f92c760f385e306d21c6a1dbc343076d2c6e24981ff011a09b2234cb3b14e61b1a233c46716f611a214ecdd3053a375258cc2ff03720b6406286670599221624b8884962f18ac2c84b15961e2cc467688a906252c4e32086a282bb05a40ae4b1189260a1a584cb09161f33040698b30932336d46e38990895f19042574a8b814e2a2a586c92f1d2d213e59d859d109d11c632083f70c2a10445e784709037206440d81f8961713145274b09822633b2278cb39139e13c2581cb3f0b3613144894b01837216942c44afb838e1f8a57bc03d1666135c4814af588822b0a579c477180e1bda578c2d302e92bbe1a283430cf9221659c834311092bb659d833f05ee2e4436e46f388fe26cc3794aeb967607fc1a0840c957b2cbc0958abc932b26541e48aeb03fd25261ae864912912bae2f483748cd33a7c3348ea095cf029c4554ae185be37746f9454f9d3e153c7504adb87ea079a056c0ad03fd2b4603b827c9157117c5e08460914b0b4c165483795a21afa39ac3c91156119404e81fe8cfb229459c449582ce13fa054c78f092a1cd441b80a90cfa3c4216fc78f05bd0cae3c7832a85db1e3c17647658f1e1d9212ec78f04b909863c782608e931e3c3a442dd8f1e0b72388c0a70e2200ac1e44ad197f61ada567cb3903fe0f2419e84348de71bcc0ff4acd96620314098812095970fd4564c34d0de12b1624b8b3880f701ec03c81f095870bf41614abf9662029c4f14abd965e00fc3d043fb87f6257459c4abb967e12f42ce858a8a73062429c464b8c7a192c36046c396822ba44a986c287a32d044ac83d084cb05c4169808704c92ae65a089630d7d2ade20180a30d192ad659d816f0a821412559c69f1db92ac63128264942f18a457282649183154446081fe8997132c59f46b9966a1ae450b48159b0e20546c449479d3e251c750499189ea37723a1c8c113211d063a1874112051836306866e8d7b23cc35e89248e032cf437c8c110e012abe4e788eb139114567b685151edd2ab67c28f870b063d643ad45df9f023e0c53f85de95572b8c4b74aa9967e1b445ce84f2954f1c1c5ee86ca9543144c4c047fb8d721fec38547f18932273c3f849a993522ce254fc005040126462a8899095370bfc141808104f92a6659d815b0b3602aa549c28d04d502ae05586dc951b11044b749a993520e6252bcb391336295a545c2ff04f922d645a8b3c95132cc404d82ff096e01b41414a87831612e24f9c09b13e5269659e81891349)))) (q (q (ReplayFast.packedGroup 6 0x22fa606c91d16cd17162e28b3a981718fc2084c0982de15042804c0796822b8c603425183120942057c16f015e13f24bfc17112fd301e3d385f8815702ac27f4b45929e2d12057c0af01260872480c7251201277e5038b3c88d32cec45c8468806700cc10e4901965e2fb2473c4410bf121d624f87748cbb2a3c4ef460d8cba183241fc013002e137c480450590ea1412375c86b0f1a1b2a336cb3b0f1229d433643078dd620fa179c2f3060d234e43c88c311cd0eae50488d2874f0e9c1d5869295ef1ffc57b4c0587c61b522e2caf90b89300e1a981fe98030b4416643d1968220741e845c596762a442e24beb9682207451ecae90f0909e6327865a80c3124c03081fe84d709e413549db82ba079a211cb3b15221e0c508842293472cf40c489a2845308a40ff40bb81d202ea1c5c30b071514164ed8504817702ec36b49c19682207451e46c59682254c4e0450595be1b120e5c1cb17d50abe36984e9020a1412155c2af055607fa5fec5e10b2105f60be828897f30c2c5f84bf784962fd6468851a97db2cc402c830b17d92fce7c886128c7305fc4d1462f8c5e18aa030c08900c1002631c800897e318fc0c4827c924318fc490460d8b421832125c6990a36092c3044be78cce03145f34a81966204a45404be9952a163a3c9c28d17d11df63c9877c97df0dcc14d4bed9662129c08e49018b9224042708beb8386079a5f4c16f0af12f9e0e383050efd2f96074849290db284c42647858cf630542fc428595f21e1450c86ed10da062c1b8828497c72cc40948a428ab73774176413d9a06340409e855a85530fb4154455b826e156c09f4bdd96122f722e1c5c3167d2c565978cd716291ee600d8019003a1ee25f0cead0ee52f7e34a8e7697bb1a6428d4bdb8cce25645a04bd9898a28ca21ccb330b3a05c421c4bd7829e069a5eac8f511c10c361698a508437086c1864bd38c820da430046e98dd21f5a09fc13f1a050b7e6df82de8dff0bb418f432d818a1bfa0dbc1b7065926264c48b3f16622ccc58c4bd1943e3a5a5a4cefd065926b61b489ac933f0e441c78692907b1ef441e48ed8fba23b40fc4989965e1c945a446e98dd2267c4c44165836a05925e6c615171b0fdc2914b4996662cfc5a482eb15e12e0e0dc8af117062e325e4c641171d2a3639d8a8c91a722c44694bc385d627ec5984b3785a62f0a194cb3d160e2cda18cc31906510fa673b8ba713ca3a7c75083e90e8d2f1e05082829787283427c445987ee11625b1c05b0e111476292851d0bed1bfe16c81ab0dfd2d660898680927f3ab455b45cf927e3b420c7c18f0b9d2d2659f86668eb73d8c7ba8f8b0c26111c10d830d17120d247c28f8708923d5c3ad42819692124c14081fe969303cc1a88460968f00dc0f34b4593ce2aba580c05100e122467758efe88fb029c091423b9b0e08ec6c443eb9f0a11f21f2ca8307d60f92159c155029e26a2154cdd31baa0acc15447439f021d0c7c14185898606123b2c011001e224218fc765063d097612e831e8ed71d943b5432184ba1daa10dc21b06410c6610d83188ee72d143b94acb968a3b5a55bcb451da90a6614c8b4884e709cc5a442ed9bf20bb2304cd93168d0b8630482e087b316841ec4a8d92c62a322a5c54b16811b0e3618b40949b29345a0470594121c12532cb631681269e1758b58934b269459e447188e22d023a2cb01167d1b463688b3e8c0705544d345a9803e16a20c8c4cf0321145628a8f6c894b030455b423986662b2a0dbc603047101be03784a48327064c532403d836e00f2195c74506550256598812b012927c6041861c8e5f021c39749df93be27c2498c9310655156e2ad855903fd2f0604680be93fb27f47c04bbf84fa01941424bbd9bba1cfa41cceeb107126366df899087cb0f9424946fb872e1f5c37d82008b6311044c642df8b620b7a2a5c60f06c6152a5ddc001173f1c7c39181f8971b0b4c16447a192821e825b7c4f70d651d1627584f50e891b0e40f86c296bf3dd47c48f8510cb184c1a48864969b184c23e46fb919622e437d41f1857e09f20f7c1f116be07ba531ca63168d2c3e3418ba693cb3aac5a6493f9cfe2eea352cd03027a340223ec4470692086c352832108fa0c32464c4a717211f0659d86dd171a140201ec0d100791d264e589e513911bfe18282cc827f340409f8b6e8cf32e7c598455f961e0caa259cf811f0612cc2b0855f0cf1174633f8748823b047459841a9967a29cc46486fe832306a43e0418f8ba206440c7490b82b2054c0ab890a9003292c7bc43e9927e0fa41958801161f2e2c3a249479d3e3a844a38b0e92ab35845998b351aea21bc5ce42338bc608ca3a8cb4d0ea225525ddce93174d2ee65988bb785fe229217ac2f505992ed601c81e683d72ccc02281ea9767084c0ff4bb19bee0bb25d6cf8111823e0a28acf6f0a2a147436c4bab89962d0c27e41c58c7a079c1b481c48a3736445a345118a36144436c450b86f6142a5c8c40317212ea604f82888a170da428581e6974f3aa45a64b9f86160ada1f2c3e515052e7634084f697373b447724923818a248a5ccc3d706e92e564dc85de9723028c22f4b8f83061a8a4fec9fd1f0528be27b8db4945b28bc51685d4971713dc39b428181260a02379cef11de612143794b898d4a11f2507c641141d1d2e3a3854f0e95) (q (ReplayFast.packedGroup 6 0x3965978b4107821f4452d89bf03ca1e82070cc6f07f610541ad820703ce08e463a406b90c21ce45a0873b07821c945978b31057e0aec4e3885b10c606e4035859f1672256460386551676193c3f38171014e277432d80e1167605c42ce86670afa2d043c2862918ce24d2070c1b9114a03843928b2f03720b4c39c88630e76216c6238c071676039439988f5167616740b8818b008a236419f898b01da2cec28180f1175503b61d988eb0e6631a408d40e58b3a05c40c581b905a6046c4f180ed087231a40fa40e1831616740b88b4105a631ac55784ab0236278c02d8c6d031207dc59e83c117d62d0c4bf80e503e901ae5978b4107822cc4332865f18de2f6c59c8abd16621f4c54589bf014e0a2c249864f0bba04845e1806b169603a40708c0a98eb029c5884c7392c228e2638cb4112b2301a637cb4107821afc3278a8a98db2cd42b985c3154a2aec59e4c6b8b4a011434e4c6983ee2cd43ff82a698cf03a44274677892630a204ccb3d097a026225fcb410c1e12fc33b4b6596620bfc5b240fd965e0b5407e4c6598b20fca46bc8d716752fee1e7879e947f2c1c51f8bfb0d7d318e5038ae5147d0f4e59f8b310e462cbc39d8c16879f0f4c1e747178e2e263a1e7c3cf023531864fb8c5f88ea3bea5e0c09f1781311e17588610595305e60b8ba31245303e59d84bf01bd1f064dd89c905d612640f740df967607fc2f487c081b3036406f842e8f9b0e543e64a4f968213143338a4e9813062c3cb8b1316692f6659987b70d912ebe16982cc8443193c1104ba5967e1704268858c95a7062c5894905967e1354270421d8616016410e421f967616742ba41ef965e0dcc48281fe829305340a4810502e229a459d416d966605b410f81ee91c7008400c8660916f2c2445b42678c4a099a3c7c78f11c62cca4c6c35d18ad261e597898713f520b659d8ab5175e2b4a40cc05b105a046a2e9c6670ba5188e0a2862285330a646c3827304ea35846af8ba51b110a1640c8284855f1ed4157483d828a20f20c7c5c3031d0bd616782f48ebf1d7c4c64bc392b22f62469c8d3167121ce4398c468c872c1c3214b4d969a2cfa138ca0904e120fe41f8b3e95a7302459d445988b22d02535c72517851d6e3ad8a6a8567055c15944f189e22ce2241cb41090617da4afcb410d82303c2fc487f95a62d0230ec3ff0c3902fe04580be838310040e04505952e14120aec4c902b9197643f865c90db257c436415f82be3bc2125c24b14c531760468432947f28fc5a04c5b803a00641144c598046007c1144c578c921182529cb39067a11bc5294b6d96da2cc223ec47d1661315602380f898a72cf4324856498a30c2c5984c4f86aa06041b94c4d967605c42d6848c8fbf2cec5038ae50fbd312e2cd89128bb30d1419b85d9167130fe4398c3e98931e243714b9d940e28fa473c789049d22de45b8b9c8433239c5a040ad843200b40564a27923a13823c2c78516811bde2638a328d0f0b9c43982c68c472cf43cb883d144e1bda29bcf851f761a1a299cb3d0a6e2e5c29945a38b46188a623c2e711ed1f061a087c082bf3bcc242815e988b062c4e64c43903a2b9436047b396720d0c3d94807820a201a620c1290f39099e0468266936b0bfc161402d843200b4108435b810a26d2197c35b065d167e17587250b3d2fde5fb8a62987f2ccc3d78a5c987b1e9c5a0463b95c63082317c63b0c5d1f3659f859b098a1f3230ec0850c390ede2cd83b6870f1e0c1c34c3b96720fd419b8434952b18a430a86c088bf005c00883690c82117a2bbca950aed30e659f85a70b0d30de54d81fe973b35cc59a8b331abe1aac5ce4c358b6616f44a0497b892e25ea4d5cb3d0c7e26aa581c5c3160530ce20381f882432cc409784a1024122662048219005a22622bcca07167501e624981ff0af201e44c04701967a2a94380434f86620d3a206cb3b03fe0cfc2064c31965e010409580fa8c732cf40ff85e90c7130be77e89f6985b029c3f74979903a25e20bec28d02f930ae01b81fe87df256459c834117b10f9e598898703ce014c06a43e5851a0a3c1f283e707de07fa1f0c3e11505296e1718a5a985306241858288984f1cec39c896e91af1e3446b407b80f60f224b7c3c103f2105439549058116241233ecb3912b219f224acb3b0b3a125459d45a995ca25ba14fc5a9052e0a7c5a5496f92c625ba605c5b70da929ee53d8980969b170446d483d8f2e20f22f6cb3b02e217b2535cf6d1ec63dd45358f8b169919de6058b408bf72d0431e84db0bf5070626e867680af079c1bd81c100ad10ce59c843308612fde3ac8b351aea35f45fb4c25831609f204ec01f003202741e48464817f11cc04e8129017d263658487591afa146c4c64c23967a0d6c26989a498432d044ac85f8983f2ccc3d78894926336fc49841ef83de2cca60ec08312fd306e5988ced115224ca4edc6a913b51f6e59f84bd0b82163213bc4d1167d09c646787da846f00341b1822f810e1b82114cd871b1208dc59986ab166a08bc11440b184ee09c408d40938162024c13f46438c9e029c3214ab996822c1c55c4bd994b211bc4cc48b387922662417cb3305c622ca17dcbd9167d09ee12c8a5082732cc42f4882f009e0bec09c827a98332d04333880a982f0b544724421965e023c1718420982323c44d048bf8b4a) (ReplayFast.packedGroup 6 0x2ccc60a8ac10c9e06c41038667098a04242f3836901d230542038a4515a62cd2074c79318121b4c25c8173051e2cc460486d3020a1314038804b0b3603a2084c64f10a103a615780e909fd012e59881ff06e6012c08f407185220a2c14784c5094212a407782af09fe00ec306833f16960f940ff83730212012c03847b58f522cc2170c9c7040e2cc40538b3f05c206f41b4868d138e2cfc17081bd040e0da43338a0e85c32cfc2ce84c50cce161c1038b31014e0e54201868c8363081c59880a70f6a1eec5998b35167e06c42ce830b0cce13142c681210b8e16dc3d4804506d20b843004c5d85fe029c1414bff8cce2faa540c02100320b5424980890d41202e59880c505fe2a020bbcb4106c6202a04acb31018a0252016cb3505fa071c016416182c205dc26f86e691672ce41fb88b284df05bc249826e8fbf3b2459c874f18bd180e59d8ae5140e1f7c1008bff0c0530fe265853090133e047c18a850aa2361c6c48c5b028622b45998809186f21bc59a47518ea22e9a5e0c28f08e62f024eac66713a909c6475896b04e100c633385e10c2a148a014c031005127be4f78c2394b22d02607cb31018a0dcc25b4c0b85d61c941614a27967e199c51349e58c2a199c268860092e31c9459882eb14ed22be3338c0c8e8f2e9c4f286970e8d1ece59c84970f6513ce59f81d109e5173659a80590b9a25c2363cb3b0f061b1c45781f897e30d7c46789a491ff2cbc047849705aa23fa5ecc4d10cce12ea30cc2e30c31203e354880e978b1c945974b2796820f4460a8b268c0b023c3024a4396762a44336402d966a2cf42e0802c935f0b9c43582c68e5f033439744838c9e2c1c24146459a06340409b89e90a9d14d677889af1de512ee1fb8534895b2cd402c84ba884b0bfc2df84ad0c8a109213ccb311486026c13c46bd9682254c4e045218a4209f21f1c33f03fd0f861f183e08bb306ac20944678672176459d43fb87f6256435e8466978706e41624bb3954a2cf25d5cb351ae61aac5c145eb90962ec22bbc64f0bd61afa15ac577056910462fe8bcf082125262d985bd169522de1e48c5d03fd1dbe45b87368d7b11bc59c41ed83da2cca348c64f1515136600b8011168213641b5431b99da2cc459788a90635101646a8aa50d7900b659a8b3d0d22101406e802c8edb258c52c894888bf1db43b786971d2d0d5e25380a706ae117a340cb090d012e9659f85a50b1525c659a818912e12e6609b86a5176619fa5c1cd7d0a352df626584d113252ae65038ab8965b18943c94b0f86fe2c82579cae50c922cf4503817e9243008c00e892095db0084011801d1676183c60744a38122128a385c5c30b822cd43d7870a85e30bc41808b4a9593044c6764abd892e28fa55dc1bd1575090612087ff16652ab65768492917b0de445e4a93961e3b4252dcdcb1bc128fe5718b2c828720540a149d18bc22f3231bcb3907ee185421940439666088c0218636881336ac27a8620804f28ec0138408939727444e5844e8e8b0de43a24a318c822a2a490c3c9067a2e6229ac63d0a6912262448b408d832d041b68bc5090505fe32786410d8101963558b32805b0624016892117e201940bf41ed8086088c0f64a1983122fc413e864f0d7d226651f8b408d9b226459941a9967a281c0d446b196661ac436649d7968218fc241498b85ba2cd2406cc3f1665089e113880d166524de5a08823157108462e182108e7f172449b42a189962d0455c8963054113ae27584f50e7d0f2e14683ca8fa705bc54945dd8c9e1772056c0ad0fa52516599817103d523be548878d11dd1d76435875d156122f62cd88bc925304dc43e8b7d045109ae462816904d51eae24b80450f55235e1e08a3e91331ac43644335866a2b2235dc04313ad05e65188b3e82c7058c0bc454d82d224a22a3ca910d750c5e18b85470a9a2502442c0a71661211e59189e712491f460dd84e08f431e345ec42db860a071c06282db059919be3338ba48cab060c5894643967218a457289450ef5172e55c8b3c85431f5459e429d85420a72207c59b081d072e4ac8a48813f2cd459e81890b82308c04f81cb1131168e59d83390bd915d624d85a281bf15d406f802103dd165e4428b388adb0ce455643a38c7a0e8a2b2c6671705122631e8488833706f41bf819a84a30bf412845039682281c51c438396661ac444e429d908e000c14e81fe86b718a43128611167225643c2432d8b362cfa13cc06d04fd050e43e8af30451049e4b18a3e8013050c09385cb001109b616d866e82230e0c001815e816702cc0858111169505fe056817f03fd047617f811c82cf059c5a0423987822ae20fac3f70bf107965a08953180d059e3d38ae512bd037e2ba80de82932cf425e85c1110e2cc42b2863906e6035602780d481db2a4446b40e589521092035c06b16621fd459e403f8446013c095803f005e01c2070c5b70b8e2d2a035c06b0cce1c94598832d165d02f605e86d4813b193c321809d186d02060f386a902cd01ae035872516620cb4597406b968221844e382bb0cbe199415f87390e761c945988b2f00d6165c2ce85690ada2cec0d68c7116722af407088610e722d0439d83c116621c944e388630316020450c8c728103062c6388b39157a2cbc5a083c1011e0ea40728415040e05240f38a1704da08e41e1808104f1))) (q (q (ReplayFast.packedGroup 6 0x2812403c63f13c90e0e43d838284af095c59f8a071682132c33388070fba081426c891d0a61201e50382570996080c5a08b3f0cce0dac0e785308dcf1a045c5452593ce25944cb4257967e281c12b8b410ccd095e5058a091342095a28ec2930dc5095e59f8a071682147426585250bfe14a459884d90806247452882570dce283441847fb9b7e13d43e6cdc70ab5044e089851b0c1229bc5ac47bb8c1635f43048bab1ac22d623dacb331abe1aac5ee46798da628bc2fdcd610d5630dc6af431b89f60c6a233c72b0e6e1d844258678816f00441a28467016e175431485fa813b2c1c04e41c98c1607223d9ceaf156d1e867578aca8ee73abc3b9478f9d5a2b2a22fca1f08bd1e1e50f8e988ebf24bc22f475d925e3a623accddf16ed0a6614c8db68e8b0a646dc400b8532002a139c2731b6d1cde1398db88e5709cc00546b38f1e1aca37fc78f0e6d1b4e3c78db48d332c2434c46c796121d62089c1130d311a6e45b8b3889d71d7c275409f814a027a337c8d7168108e64078b3e844b1b1c112411784722d02004c11700110b7e3e68b3e83871d7c16f4197942a065a0b0c1c302c1195605380fe87f7258c1fd4643973a2d0231dc745167d188e55d8b3e8bd72ae45a045758c762d022b6c66f167d13de173875c8953310c5a044a395d2190a1bbc3770ad911be6208b2e81cb0c24072441196162d0208ec11d16610ba61748574875725dc59e41cb83962d02093c12716810e9e3278c2c81ef03dc5974391906e2d0201bc0d106fe074401b425d88222d02125c351124103b64a883aa817f244448786c880ef092c03b8b3f1bd635d414c84a904ba2ec432a8bf70226305c6754077817e2cfc03b84d103622cf203bcb3f04962cd403b80bf09960f4459c807c80ef01dc3d48b3080ef05f473b824b167e02fc56480ed103a2cd4264807716762bcc3518b3081db132c6ba829917ee11bc35481e7167600046df865514721bfc4b6899112aa03b4548890d0bd6174a05fcb31049605f459a8b3f09ee0e4459d8e77018a0c140e3881d16ce199c15d84a3017e1c9428183a7133e2cf42e089128bd701ac59a45d3966621ac3d044f7849613dc5648bf689ef092c6f58d75053211bc12e865517610e4659f824b166a0e445d084f704962cd459f83910b822cf440e81b1164e165a27bc2fd05d6176a1c8cb3f0b36092c6ba8299166a05f473b81c7122614c45648bf708de0e446ba829915922fdc32a4391863e2ec46f589b105762cd41c8838f06fa0dfc4ed80830e4a03e218dc7610bd5092e1258b3085db0b645e1424b967e305c18d806b0c462b243ac82731abe092c2378c170d5636fc32a831f05da264427b872516290c6e60b8d730532188c67681130eb22eac23787250636174c37f8ced02261d645d58dbf132119e65d8825c8bd717ac12e46238c46305c59f46559b72212a311c623167d0a4625382908c472ccc58c881d008a167c59c89590e761ce46038439167505f60be8d6104ea09cc254876b1096358413a82731b72298c0898cec82fb05f41398759161105f625483210ed637ac2a1817d1b71182e089875882fb05f40898cec82fb1d641258bab1abe01ac59f40bf92b227bc59c87b3092e023c59d80a714a62bcc0be860b051e02fa2e9cdb91b6a185a2a1cdbf09ea296a274c1290116040a267c33f0d1d12a66df800b09ea1d8a237c00b1b721d820bfc17f0c92277a236c5c30b8215ca1d7caa716650af65e582bd0d5108de0098236832f1e5c4bb4195832a065a1c3c20f13f90a9659a8aa50ff60a9410042e1899e25f215ec343164106c60188b3082e700c4598411f826e1a9434d867e81d303a459c40f182da0dca074c46f133901c62a186dc80971d3c530403181d2271c3208b3f00622cd408f8b390e721c9439d8959165e0f044b384a505c2179c20080710c821ce439d83c105c210042f385f50e4a2cbc4ac8b35154a271c411885510ba11046138c110f9e21343c38345057a2cec4c48a9902d2166c15287fb03ce0e5436e81b104021a3c399820f01e2012a038cad515c62cec3c9807101d21ce439d83c112ce1c9459782e10bce256456a8ae316761e4c20085f5138e23c4426872b068a25cc15e859b139205a436e89710956079c1ca8387009501c64d08207181220f40f3810502e60a3c1ca815b067e124c025803700e21f94599438781e21a3a170c0e90e721cec1e089590cce0e1c56a88230882309c3e7810905c10e1e333862915c60b86236860081031f94040411f967e0fdc32085d31676199c5e684cb13ca00c459a8aa501d21ce43928b2f023e1c945978739167e0fdc32082e10ba62cec3338bcd099618540188b3512c225ac5638c0909720e1c41e411f875e268408f8c26875f0534411862315a90e1e4038b3285c30fdc0188b35167e199c32080e905c22cec262885085c31ce439d83c108d625844bc4031967e03a439c87250e760f045978655006212943da81e68063190439d8667002a0004008840109ba1104300862915aa25640188b3881d303a43928b2e855f2cc402c867885232cc405382ff16e6256a0d8c40306d20e541d740e9966203a459f84a513420004457411f82121f3c59c83f7011e25ea084c6150c222ce44588b3a81d32cc4074898916762b0460a84e9070e062c5898b3481d32cfc4e38b3105c2) (ReplayFast.packedGroup 6 0x1fb231acb3d168219ec3ea864f0a59180e49f8bdf0b0917de5fa82628be32a7c114411d9666357c43e811c8103060c04045e78e8e3b421d7cdbf075d179636988d1145d0b7e26282df08061f1a2e7c2fd059b271c16645cb83161a8a2d4c81d0b5116d651787fa8b27371c196442f974e1e82042cb39092e0214217441797a2105a2c8c87d0cfd161673f80ee875f28bc1d74581945e2dba2afc6830e8d04ee6d987cc82732cc42f4813b027103be3c380ee8a8f2cfc51d8b4c8a7312ac4dd452b826e07fa294cb3f09a21612280c0a70c821fba27bcae10b9d12a65a08a0709510d265c48f91069112c61ca859080f707b403d442f96720d0c307842e860f05440aa81590c05026e598809b025212c20d1cb3903460c1a267c4991391130632785af0cb512fe59981e70fca20ba25ac6ff09ae39dc5b08c6504c1051e59d85e90d3105160a281470e3911de4ac8ad488cb13142688477167510de6df84f50abd04460888f60882f0f7c49f43af9b8e0cb627a8ae08097012c4fb430393de12fa11cc4cb097a172a0eec69f1dba3b920dacb3f0026003c0da823883af0c0c141417383621e120b6cb330b3a05b20adc1370451052e73f875c821f0b8c0b8859d035e2772084c5471675039e599886b183d03962d387da80e71a045c584d71d162d84322826080e33a0434140318062199c0d881c705d612d202ec369074500c659882ff006218fc02e81dd03ae134459a8667000201c45838a8b0caa029c2f9852b0a52283407280730956278c62b8b9101ea02d4087891d072a2c5a039c001141a029c17f8aa5119e199c49281731376016c1d782c3165e12dc073890e80e300c403980310c7e0bfc02e80a7166a134461288cf154a284c536834511620424038407397b22ce2038cb3b065a01c202ec147029605344b74031882e00c402e8b31119e284c59a8aa500620d143338a310c82062c37c885113aa2ce43e786670002179c201815b123a28cc0398690882f051c0a5814d12dd01760ee81d70cce2cec3828bcd167100c65988b3509be17bc5098667000200c41d581b1141a0bfc41884e7184900c617584c5167605340a38667099e10542f785f50f9e2ce413887f30bca017459e87cf167205340a384150982000401880a30dc2105c3998464806300c448e883080bb10dc01885f10bde2dcc41883c90ad60172273c0a11239133e2c084df000217c426784d100622cf2267ca0d136913060a5814d1645128e24b84a2887725744ac85f68097012c3ef43fb87f22b6a1f0c2cb17460b1a1ebc64701c90ebe58f81cf14a10e162e0853887032d6c588435197c2031c3b9434184c62eac6b0430186ba19242538ae685032cec0f384c102d21232135c6ab023b2d645c5410d9ae61eea077c93f0f66031e34b8e9280cf2cc4053802a809b0134333806716722f6c4a68beb16820afc15d865f0cca031c430835b0fa60434540811d021a133c026866700ce2ce45ed894d17d62d04430835b021a30743c282bf018e03bc3548060823b2ccc4808b350f5e133c0ff885b0e721cec59882b7022e0f0425380a700b61f644df8269070a0a0c14089410ffe0f842c985b50da903be0b8859d01dd04363928b2e81df1b6c49a4067809a0afc063806101de2cc4053804d1746031c264816300ce0de42cd8725165e0f5c5b240ef845e263a033c381009a199c5d18b31094e029c06383010992058c5a0894d023a2d941a8806707f60ac2033c04d174613240b180c71662029c3338b41057e0adc15d84a700a20c0403382af166a1ebc08e8b65068209a40968121129a13dc32f866507de140c24a810d020a01cc1d78a8b0ffe18d44a080ef0b6a1554602410d821a18d4579826a821b043414143818b3e2cca086c4ff0a020434077426b81de13fa033c4c902c62534312816904d6019c1a888ab0bd6228a180c04d057e031c15b805b055e01845238ba310ae217c38c81e70d5223140c585730b861e7a030cb3100aa0ada026c04d082220744a68381018e013403083010992073c4628073082220740638b3109f2092462e8af311450e0659c8173164d0c06208881d129a10ec5938b39045e263a030c0610e4a2cba08ec725165d0186008800d181a2cc2026c0c70e4a2cbc16a811d1672291c312822f011e2cb4302891d0d422ac4166828b07021c5c18084e7009a16d403083c910e20d0447e443b898a19045b4411d8e4a2cbc4a6841112b2218449580c705aa2bec1bc859b12aa216c39c873b16620f0405387d9184a129c59a811d00b623a421d495585fe2cc2267cb31094e02521ebc3d7099d24ae59980450871213e0dc82d305991cb60dc8b36845f02941fc822e8db718a4571872d17ca213a356ca97125506665978201111e1ab40cc87690db52546173886b058925364978b3c809b0744026492f897a16fc1bc8c4a92431c94175894d165d243e0e88b1c91af04143c68b3b0c1e2c6a366cb3315221b32464c28f0bd22ab206acb310256035234ccb3b097a1b62304c9fd026a13ba131c6990a361824537868081f3096c13180f88acf159c20648b796de13d4570411193ee044477d48b59716234437f435989a60d6445a485d967a16fc29944ad966a0c14256463d8c7a0d74464484d818e0b32375c6eb16651a9e353888e907b1cdc42548379682199c4eb480f9eae)) (q (ReplayFast.packedGroup 6 0x6242e080430a0e207411186490d15013e4b18739009d00ce5f680430a0e258c01983d301f500ce59f81c70a0e20744358c510086279c59888eb138e1c9459c849701722cec1118b3d0066006400f8021041e022c094879d013607bc07b82bb00b6011c07288630d9207543c083bd13422fc44964033967a062459f85c101722ce40e38c511662271c39284970ab20aec0198b3d0312170404c8b3a8ab32cc459f81c716cd03ee39c804f836219ba019c57f009e00cc07d44458f02111446689a08a9b11d4237c77711220c7423744658f22119222bc2c108ad14d620b821a8a371ddc44884428a0f2cfc2388b38875b23445c1402f808200bc1d64145822623440a2450385623e242818318883b1e6c20e44a38946184a281c613053d13ee41d846e899f111c261c79b07b611247b644a993f2184c7b0888c89473e241ebcf6107ad126e745877117be1d7a239c3591dca2814179846f8f222894232c2c1164a115e10d8f89082d11463ba844b9076110e5028a250f222c9420ec2c11f120c6420bc613057902a63288efd01510c9677d832487df292c3cc43e794963dea1edc5950f310f5e2ca8f7a870b3bac78043599dd21de2179cee91e010b86395876285b71cac3b0400b80161d82168c4fb0ec10b067dd8752857f3eec3ab42bd9f761d52158cfbd0ea50a7e7de8754850b1e1431a40b7802a02da137c4cb08c909b64648b3a847300344d6409f96f6027a111c4c50471082632f82da823312f445e400982320022101c2e1167507c61ac8b3c83930f6c59f41ad925e2cfa0a4c1490d65065e0cb8b3c833706ec61f4191898615320c1c4170e09052613186d280ff01fc0f341458392146a06ec49f0eed00fe0d7830b007d02161b1808481732cfc05c8b310fea2cf205ec87d096902e602185a916822f9c598407b99da2cc432380728087010c3fa8b3080872cf405e881d00862ce4574895902e5010e05c8043167e071c03d40b98e4a2cba04ec343161d010e06e80bd103a2cf402184cb167e199c15f82c1028a027459d8ae50f1a023c254850303ea1c6c4b6896b0f6e193c59880d5014e1a445b98ad103160f24534870f040602e204ecb3f01ba0514021857d167a02f403e82bd11d6071c3548b31035a014c4de8739008e027454882710ba505163928b2e81bb2cfc0358b32817b2d0405e8043167e137426f85e3179e0bf40e3877e817b010c59f8b41098a2cec05e8b2f0c820bf459e84cb01ba2ce43e781450e721edc14281f881bb11c459f40bd96662d0417e8043167e2f3c0e389c7175d01a606e80bc808701a40218b3f038e01ee16a89c70fc501a63928b2e808701a459f866716822b9440e817f1662010c3fa8a8b167a062c28184b912c1010e59880a700d22cfc3338b4115ca20740bf82bb1666169415f81c70fea2cf45938b3900f6140c52c870f1516060c5b982c10246010c117839503ce0d340ff8a890412236a091c053033501a617e8b3b138e2cfc3928b31165e029c19d80d5024201a43928b2f16622cfc59d859b05fa271c06a806b16661cec39c8223103a06c41e08b271672125c1a1812314b2258414f81f11489048e59f8b3b0e4a2cbc111881d03622c9c59c812304da0d0c598859b05fa271c053812101aa0cec0e381730562141c25180ab011607fc2aa8559032101a659e8c530c92062431c89a30b7630a4094853d00d20b4414d412382462cec111881d03622c9c59c83430e4a2cbc24b807d0e721cec1e08b3f0b360bf44e380d500d62ccc59882bb08de052452c8961053e07c4522414996760d0c1e0859b056215dc31681490d4507c62ee85ca8293060c1ca412385fa2cec4e38725165e035459f8b310676088c09188eb0e4a2cbc111809d05e5048e59e89a518a619240c486390b762f8c09484ab02922564557409d8e4a2cbc40e81b1164e2ce403e87390e760f0459f806b16620bf459d89c701aa029c59982bb02461ce439d83c103620bf43928b2f01aa2cc405384ab138a2db435f857703e20e1404e412387ae29644b08207148a062c0f885dd02460fbc094826e87af2cfc40e8b2716720f040538b2f1676133c158857703e22dcc0c187eb0f520fea1c2c18307f50cee2e383d684db166430f849b04d90bce59f8b31038e2d9a137c26f03fd0a7e59d80ab0fd5088e59d8a4f167d06461798c0082472ce41f3833b1332110c225812282932ce459880a70292048423e84730116114422b849b053d05b625e864906aa14fc1c240f18cae14d437986af1272107206ccb331662064430e80d881d3335c60d40e3966222a46768c1b11690366598830b16720fdc5988b33035e16740b6860f01d203c41f3833b11661ee411180d501c603622c9c6c71afa17dc49985e50b2517c643e88150be11d7676e87a3018e3ba20f9cedd0ef21dd477484751d8e1612063c78f018e1e820f6cd030ed2340203dcb330f8607b403d81f30792025c14440b98172079a38ec9f71f023e0c77d8a7f0ac223e238ccd031a021a943b486f28dc32cec30886e108191c5e6af86208deb3a2c25a86950de91c167458bd10c0507d64f781f48df33a0474987508dc32cec3088ab48db72f7c37a46a19cee2d82341c64516c1191e6ea82931ba5008e01180210cd119160a78151128d05660ab8159128d036e00c801b0cd103663bd80d901b6) (ReplayFast.packedGroup 6 0x10ac3d38ced1b7e10dc53c8a8b13e603fc4df85f30df219a41f281e7013600dc5d6865b079207bc002833d06aa3d5c24a83751da6230428c8545112208947b7813f144a39dc18a408d85fe24f41d4891d167618942cd84bd0686064414086dd141a00dc29e853b0bd20b0c1f0826d011a199423c8a20862b0c540ad43ad85fe128a055c0ab0e4a2cba193c6150cce13445c642df944a0b7a072c0e510c90c3641d8a25068e1d341938ee513f20c32032ce8b1cee39fc74984f51b7e36ac37c83e900ca10da186cf6307ce115c22485831eae3dbc1de875a85732e2c27a84d681572cfc0558471167102ae59880ab05a62cbc59f82ff0e520f820d4c2d305fe059450683e081bf2cfc0dc830c81572cc47838b3501562ccc7c88b3f1d921b1c6d582730682212c6f58bb11b6635cc6af86810d5622dc382831b0936127c59c8e8b08ea0ea43bb80df1dba20ec5128347086e0bfc05386f91da23b944fc81a90cce0eb47ab84270b360fac7b68f6f0be608cc3898395122506a651283471f222cfc2678b3d1eda160c1f583f713aa3d5c24540df9d921b1c6d58273068237ac18d884b1762126c24f8db31ae6357c3408b3516661aac45b8705167211d43bb83a91e0e02ac59f8e8b165e10dc17f80a70df23b4444881a917b2195447185f3051a19a41ca80df13c21d3c47586a083533b243638dab04e60d044258deb176236cc6b98d5f0d022cd459986ab116e1c1459c84751d1610dc37c8ed1112213d46df831b0936127c3bb8f0701563e445978b3d1eda2a945038583160e0b7415c81a9031619fc51883eb13f2105c3a744cf814e0bfc1d4893d0be6247450682c2894729441618a0d1066061c121828881bf28941a382ff1f222cfc4fc803f1ede160c05383ef04661c4c16089130436166c06f82bc882f33546768480807f28941a389f910020fac3cd844905823d5c10d84171f12160c01f4495966a2ccc3558d5f1ae63354597848100e619fc73b87890fee2a44358448b9f222cfc1d68f61100e0f9c59e8f6d077a160c5af448787ce115e1f7845689033a2c36d8260877b0f6c3cd85831edd0eb67b083e7075a160c1ed83bc875b2cf47b78bd90f363dd41608f8b0759119633f86fe88b711d44fc42fb9dca0bea213c44914010bee4fc83ea82eb0b4c0ba42659cfe3d6476e81f30eba11d47728a05144a27e411740ab910202aa117cf5916763d841f3888d0c260af4267821a81572ce40558b3f1682199c59d8b410686166c1018b3b16821314240854b07fe074417d40ab967e2ce459d822f165e1c94055422f9666313408acb330b3618943e482650d5102ae08a80ab08b6357a055cec90d8e36ac13983411bd60c6c4258bb10936127c59a8b2f022a1c8c7838ba30d56199c7ac8b3b16723a2c6d98d730d0222dc38280ab1dba11d41ac883b140a28941178f91084e3db4592879b0582086c15e8613111a3d844fc8ee51da210dc37c44279f222cec2cd8b3906863d6425e844903220a5c1ca85150b1503ee1d4839481573c1c5d186650cbe199c59d859b16720d0c4f088f511d623c473b80ab032e1c7c0fc40ab9d1639fc7498f911d921c1459c8b3b0c4a3d6425e84490d3214ec29e80ab0b1614542888513084e3b445d383ed05e203ea154cba70ea20aa426b4115822a2cfa0c7c9f9185e12143a5874c822b2cbc3928465167204541be8b31136a08bc48e411596722cc459d859b05fe029c16183e103a2073c083822f0d51041e59d83430c4a123405586dd1226090c0838283050e04540c74465967208bc59d859b097a24f4140891d06fe161a22dcba31771109e2a68b3886831b1c1a043eb944a0d1c1f78801077b0b047c483ad882e086a14bcec91672126c14b41ef83de07fa181cb4112d616e216fcb3d1ede152423242859f123d847ba8284852f1c1424f8084850b0f6c29b40859dba11d404242338a3e148210fc2bd043507be1aa8994812f025c21340858eea02120eac2c10a6906be26e84df0465056e5928f890c261ddc4fc8a051ec20fbc7ba83ea8223020c58e410f8aaa1b5207dc9ff0cd20a5c5d440f7875a098a078cb8b02b622d2072cf851eae21a206fcf570945013e5928583009d0366379883a818f071c29440b9959a03c204dc78f0136031a04ecbe106a2026e34a8a028117121c2458b4a809f1e44281403f9ede2cf47c48f8b1f023e0c43c8f750aa60442017c043005e253c01f8beb167e00bc021804f129e00fc5ff404f807e02e459d8b3f166206c45e482de807f010c05c802f167e2cc459e8b3b097a013c5a085c1103a0bac57486490312253c14286bd0e2a268c2a08373007d021650284fa809f2cf459880a717f100fe22d847c80672cec2d68566805f00cc021802f12c60f4c07d402f805e02e459d8b39167e03645a04033967a02e459d8033097a2cfa019c033005e02e459d8b3d166600fc59f810f1662010c4b1802f166602e41758b39092e2074392821f167616742e080df03de18a40c48284807f2cf40178b3301722cec59f81af0b3a15b2019c0b916762ce45a0860f005e2ccc59f859d00662d0459e802f16662cfc05c8b3b1672087c02189e715da2cc4475803f06061f02019c7ab013a0d0c1be8495010a079a017c507008600bc1e9804e805f00cc59c849701722cec1a18b3d16620c1459f81c7005e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c145e8831b0936127c0558edd0eba19541ac8ee5048e2f4c054415b9eae056c3338665034e1a7c159874308dd069e59882ff19da04540538bad0a921284015415b9d8e3a2c27a8deb1b560d046d98dbf1b8e2b846b982ff07c20b4c6af8681166a2ccc35584370df23b4417386c704e6212c5d887050636126c24f80ab165e0b0c0dd81d1039e18cc0d3869f14ae234c448849502b5069e74584f51b560d046d98dbf1b8e2b846b982d31abe1a0459a8b330d5610dc37c8ed11d020b9c363827310962ec4382831b0936127c0558edd0caa2a2c1ac8247036e33545978f811f0621e4542850d0cfe069c37a8bd3061906de08a84d117a5056e512874f02b5045676886c704e60d044258bb11b66371c57087051d162f4418d849b093e3b743ae83591dca02a61f58c2f13f21d347788ef313661252046c8d5160e299c536406586be3d5c0728b3d0b06281c59a8aa51eda01ec7638cd50d8e36ac1398341109637ac5d884f51b6636fc6e38ae10e0a0c6c24d849f01563a2c6b98b2f1e0e25644e98b3f0f9e3e44175871f0e4609945988ced03f23b7417f80a7040e1e5c318835907c22a6c48589f30506281417382d30cd209145998d5f092a1aac3d884230d721a0408a874d1cee01940db8ed108e63b943338831047202a40e8836901190d7e7c88b3f01ca2cf42c18a07166a2a947b6807b1d8e1b1c6d582730682212c6f58bb109ea36cc6df8dc715c21c1418d849b093e02ac7458d73165e3c1c4ac89d30f9e0bac38f872303f209945988ced040e1e5c76e82ff014e242c318835907c20a0c17382d3048e12545998d5f0e9a1aac3408437022a1be47688ee5185e0fac33384c5064b20c40e88bd281cb039459f43159dba07cc3a68a05185e0bee7b08486833f28145128b250f36110c1608f811f060c642b08a7f057a23e425440e581ca06e44408bb71661041e7788ef3090a2e52072c07b1d8e1b1c6d582730682212c6f58bb11b662cd459986ab1ae6357c34088b70e0a3a2c5e880e51eda02ac59789d30636126c24f8b31086e0bfc7408e930ea23b4408386671746197c33288811e0e0b2c38f82cf04ca3e4411741079ae6357c3408deb166a2ccc3558dab086e0d046d988b71d023a2c749875109ea36fc676807b1d8e1b1c139884b17621c145e88b2f01ca3db459e80ab16760c6c24d849f1e0e3e440838611098a148c2008403123a269a083ced11eb2335459781070d3e224428d81a11f023e0c3a78a7f14fa067a136c403123909960cb8b23083508be7ac8b3b1dba1d747728473034211ec277419f8cfe1202054cced01522cc2072c0e503722cc44408bb681cb01ec7638cd50d8e36ac1398341109637ac5d88db3166a2ccc3558d731abe1a0445b87051eb20c6c24d849f01563a2c5988ced1f2236fc21b84f505fe3a0474987511da2192405385f316e608bc0cf84810e9e0e147838a2503421a7c76e83590e9a0c74072422f8cce2cec30880a70c9212f42918bd3080207441d641a1944a3d643bb89f9063a08ba08acced16623354597883b05e63b9476881150df1067e59d859b026e1a941f18146822b1c6449840a9864a02a435286f2820f3d6459d8edd0eba0d647728a25140a110c38e822e81cb30bc117407b80f62cfa046c791100210747c48a0f01c901ee3638dab04e60d046f5831b10962ec424d80ab1d1636cc6b98b35165e11d40468b3d1eda2a940838a070b0636fc27a8dc715c22f4404e807b0cce2e8c5ed86310d8a29247838b3119da2a2c76e87cf05fe062c3ba81a112160bac3918193188e22940fc82e71666357c3c184950d561a0436684371f220194740826480f701ec599888102e901ee5988b35020e02340558b2f0d563a2c3638dab04e60d044258deb176236cc6df8dc709ea2b845e8831b0936027423a8d7307520bfc78382351abe1a0421b86f91d02026c3bb819f110202ac046810713aa3a2c66a86c71b5609cc1a0884b1bd62ec46d98dbf1b8e13d45708bd10636126c04e8475166a1aac6b982ff046a357c34084370df2026c3bb8e811e0e0ea47c88b2f0e46256459e8583154a3db41618687037607440e7891d0c660fec35483950f960d7c03d8b2f0d9a1e0c38f88ec80f739dc08a8edd0eba0fac4fc8ee51da601ea0cfcf5705d608d47c88b3d0f9e1c8c2c18a07154a3db416186870376074431989d108861d7446a8197160e225c16e839703f2067c29242658eba3b4c17d411593a6256459e8a0715c60ca451586e8820f023466a86c71b5609cc1a08deb0636212c5d8849b01563a2c6d98d73166a2cbc59d8f59022a1aac27a89d5020e2e8c5ed8f07166233b405382ff05d61c7c4528d5f0d0222dc5e8809d1b7e10dc37c809b1f2209944e9871f05d62cd43918f07167a2a947b6886d11d610f43d881f9137602143cb89b70d7212ca132ce7700e63b4c132826d13c1041e0838b3084db065c59142679f02177c2718225851e099a083cb3b011a166c1d480a705fe08940e881cf0d520e54083888107c1089659d82250585045659d8b33022a3132112c0d10d5207be451816914650236598893d08ea33543638dab04e60d046f5831b10962ec424d80ab1d1636cc6b98b35165e0ea4783891d09ea192405382ff03522ccc6af86ab0e461a0445b8bd1013a02345718f91075a197c33282eb0e3e) (q (ReplayFast.packedGroup 6 0xc05542b99b5633b414742ad85a61762147c1131b66371c3238ae0848b199c44f40af815e2cea083cf590eee28147b68b3d167611bc0ea86830965013e02781071682199c59f406181a201820dacdbf09ea04545de4107820e2cfa0d0c27305b5036606c8a24820f2cbc3928b3b007e06b40da8edd009e0a3c3638dab04e60d0442582db048a39dc3b58deb17621d7c7838ba30cce2cc401f83df167636cc6b98b350342131c2648f91141a09b45db8ec71666357c24f86ab0d0222dc73f8585086e2a4c08341a19662029c17f804f17462cec2cd803f06f2162c44083ce820f3db459e8f5916763b942398385020e06820dacb3b007e06b4598803f051e2cbc4e98b3b166a0bfc0da84c70992283403086a9040a09920dac04f007e2cc417f8ba31676166c1bc858b110206d2133cb3b114605a4133428f807e2cec59c828f099209b2147cb39167600fc451816904d902ae06d80aa83ab3d6459d88910e9e28944fc8b251ec21e6c44681d4834f39fc41d8e93144a2e9c5cd81a6848b00fc12281ad1675091602782451682199c59f4245967e09140278ba316762ccc597803f166201343948bb6848b2cc417f8b35165e013c1478b3917b61c8c5d18667167a00fc05384a7154a23ac394886d0e921c7c4dd842b103206343d881f913da09143cb8709089e2b7c356428f967e2cec01f828f099209b2147cb3b007e09b40b488a284db2cc417f8a47036e099e1d4898e84271ebc0dd82c2831b1c8c0c6404f96620bfc01f8b3f009e2cec523804d0752247416180d1141a1aa40b488a283230e1c133404f967e013c2088b3a809f2cec02783c7007d013e0278b3f007e0de459d84c50c2206440bc418d8e3e0f02069cdab19aa2cbc5b0818d02b2084c52a85d0809f2cfc59d859b007e0de402784cb0b1e2cc417f80d3036b2cc405383ce809f13d46d58cd5068236cc6df8dc7007e2cec59f8b31036a04545de86c704e6212c3fd8ec719da3e441368deb09ae3a0407782db063e117c24f8d5f05fe2cbc1ef804f1eda2cf459a82ad0d5635cc1d580a703161e54520828f051a0ae4783800716fe2cc417f8b390d3e3d6459d851b13fa129c175806685731a9433f8005070109b659f8b3b009a00fa027c03f16762cfc026804e83232cec26281d1039e2f4a027cec70d8e36ac1398341109637ac5d88db31b7e371c27a8ae1167e2cc467682351abe045426b8e8101de3c1c7c884f5167e2cec01f8dab07be0de40278611098a0d5c1368522809f3b747638cd50d8e09cc1a0884b17620c6c6d98dc715c2117c24f83591eda2cf459c8f5916762cbc0c8804e84db09b40bc419183da1a943798190855b0ab459841b5836a204c263872c855b2ccc59f82350e4a2cba11ac2ff0469091656c8afc831b36ac5b0802301b619a4156818c836f283403041159ae6045459a41a78eee27e450282fa831b04dc13040e585fe007c01089f3172e0e02055cb611b5612cc62d82b8809f1b1c139834110962ec418d8db31b8e2b8422f876f09ae3a043c383511eda2cf476e8f59167635cc59a80ef06b2013c5d3800718b6316442c884311f20642027cf6d167a3b747ac80e5167500fe01f8b41009e199c59f404f809e2cc204ec8c30401013e74586c71b5609cc1a0884b034e37ac5d88db31ae600fc5a08b3f0aca357c3408b3516661aac45b8bd10636126c04e80ab036e063434f84370df2026c3bb8f910d3e2d0412284710c823d5c7638ed111220c74027848909b2100c16b404f809e3c1c51242d7923a0c320c6c03f034e06dc1228f571dba1b1c6d58273068237ac18d884b1762126c5a08e8b1b6635cc59a8dbf09ea19046e38ae108b22f4404e8ec70e0a0d647838a0505ae2ccc6af86ab0d0210dc37c8e810eba289459f8f91009e13440c6430d814e0eb20c6cb410c8227ac0c6840108062cc448e80a705fe2944123828285af069c01f8b41167e1594598404f967a3db40274245949e2cfa0dbc03f1676104459f415b94f2056a0d3c725165d067e7458bb1161a180c3238ae0807f2cbc392803e832312cc225415b93e619a208acb331abe1aac37340e58eba3b44772819e81531be4768408d8f4e11da03dc1cf120901960e78190807f019403d8ec70d8e36ac1398341109637ac5d884f51b6636fc6e38ae10e0a02ac0728ae30636126c24f8e8b1ae62cd45978f0712b2274c59f8f9105d62cc4676864905fe27cc1f082e705a60b3c16b8b331abe1aac34084371d021be4768803f1d8e1be47688b3f12b2274c1758b3105fe0f841698b3305ce2b8c391871f0f4e19244f98a790cd23e447838aa50b061f3c05387b103f203fc3898233184a09f431982070f06091c12185190d9a39dc5b0874f070a2894046859b0a12244c19f88f50b5626dc4dd408d9eae023418a8667064900fe7b7815b00f63b1c74584f51bd636ac1a08db31b7e371c5708d7305fe0f841698d5f0d022cd459986ab086e1be47688e8105ce1b1c139884b17621c1405580e515c60c6c24d849f165e109c0548667022a1a7c52b8777112200fc24a874e81530bfc1f082d316660b9c7638deb166a2cbc16181bb03a2073c31980a914ae26a43fb8a5d0e8228b2054c4bd084e3a2c27a8dab068236cc6df8dc715c235cc1698d5f0d022cd459986ab086e1be47688e8105ce1b1c139884b1762) (ReplayFast.packedGroup 6 0x37ac6d5846717621fd427a865911c636cc08a83611b8e1d6426b83d508be3a04028849f01de2d545d6845084bf027c3928259166606e4470837d141a26d212cc87b15d21bb43c6825106e21952128c67d0e4622c440f424d86f222fa052cb31167a02943fa824c806b0de42df84a7123a01ec2c48a0d03ce015401a83a107a90936180803e814b2cc459e893d165e192405382ff0be61c9450680ac804f009c01f4097814a2cc459e80970fea00fa04bcb3f04a21c9459740938302024c04b827e82df029c32488ab00ce1c441aa827d03fe0fe42658279072a149c2c5412381a2048a09ccb3b097a166c1a1893d075204e43128699050224740b7825f04b2093413d803701a22bac23c82cb0cbe212213ec64b03ea1cd2128cb3116722cf449e8649014e0bfc2f98a0d015b0a0c12483e0814b2ce459e83011661027e128803e804f2cfc0e386890135009659e8649166a0bf40c4827d014a2efc2e081c714e2027c05684d51476009c29780bb072a0094561856907650abe59a8b3d0fea2cc2156c9d908790aae62c887d023d01860308b3085533b7423a883a84cb2d0413286be84db2d045838a0715c6254c43f4265982619ea12ac0db0c8a22b2042c0230109090e43d878d06e108be4408826844b226c60541f3954a235416e87950996120c38041ef91020aba0eac16d144906de38f81f883570e0c59941a791de2cca0c8c4271ead06163a78c6082db11d44484169938e2bea09ec2d3138e13e208ec5c30b92262a083c4dd09be041a067c019019d041e48e80fb941a20c2078c2ff179a0ea426e84df036e2742067c0210fc22e4c5ae40af89ae03c4002811c8157013c59d8b3f149d028e17e87e68137283444f404f965e1c940274053967218940f383fb066a1a6a027c04f1662014c0d5830511022292042c0db055627fa029cb3f009e071c5988305165e014c4ac89d311020b0c32f8665048a3c1c59d859b1f221b1c6d581a1019e39dc6f5832104e6212c5d8875f1eb2028c0278b310fea013c5978b31167e014c4e98d5f1102071c20982cf060a0b0c32f8665048a1c7c7838f9119aa1b1c6d581a1019e39dc6f5832104e6212c5d8875f19da3d6459d8f6d01563db40278b2f16622cfc4e98881038e104c16783050586197c33282450e3e3c1c7c88cd50d8e36ac0d080cf1cee37ac190827310962ec43af8ced1eb22cec1d48dbf137e13d40ae826d057227fc1ca8e8b1cfe2c341a88e93174e026c05780fb0d5200a45b68191094202142a68a2104ca3b4c4fa8d7500e502be59d8625167e166c451858b04aa090c0708479091e260a055cec7093e36fc4df84f5055e0ae44ff8e8b1cfe16145868e93174e3b44117869f04ca1ddc2378d75140a3e047c1855703aa04f453f84b481472cf4224831502da06142e084bd1d1639fc443858b161a0d4447a839513c227241d480a31dba07cc4db84131d8e28145aa82cf0b0a069c41d83ed05bd014e59c8b31009e0ea40578b3d1eda2ce423a8b3107522cfc02781ef0cce197c3328cd50d8e36ac0d080cf1cee37ac19082731abe212c5d8875f1d92127c59d83430c4a3c1c0e3859b1f223d64029816902de0e546df84f504da0ae47458e7f0b0a02ac35484e3006e03445b68f8107921c84042825508a610c2057cb3b167e166c49e82810b8212f41bf891281573d643638dab03420c84139884b17621d7c24f8777140a3a4c7b68f91167e33b45988b3b0b161b642db813d06261bfc15484d71da215340ea80ab020d014e59c8b310752199459d83430c4a071c2cd8305091a13f43548571006e014c06880af16da128439089bf044a288411ec55503fd07be59f889f019a07ba09ccb3b097a228a09ac82512d21afa067cb2f0e4a033a07dc3a9038e04d435440f19b5636fc27a80f0819f2cfc07d823d009e033c597413580a626f2067cb31038e170459d859b097a25644758185060a16342c588810cca197c1ca838d0a72033c34c83e1027204d41af429799aa0dea07dcb39167608f40278b31030a2cfc25e859b0b82071c07d858a847b013c5988b2f055a2cf414b886d009e2cc44ac8b2f167e0e1c76e88eb1e0e37ac66a86c71b5609cc6af884b17620c6c7b6830519da1a547ac8b3b1f221c7c39487230a72227c12281f90cca197c6df87e7040e1c8427a80a7055e11f403386b505720b3c745849b0c122d545e88be10eea28143c882c104360af43098f89164a289441d87050f1e3b1c37c83a909ae079c37f823d0a550a5e0278b3116762cfc0ae8b39165e0e1c1d4839506ea0cec4ea83430c4a071c2cd88eb1e0e3db41828cd503de220439082970ae21aa401b8b6d00a614e405789bd14b20bea14bc2cf16622ce41d481ef0cbe3e4459d83430c4a166c6f586c71b5609cc4258bb1063633b47ac88a30dba244c12a85b70ef604f424782d709de0a5a0f7c1c71676227c06886a903dd0e1e4ec843c86f70b5c09b8dab1abe098c6d98b33116e0dec0ab85f0823b357c66a8b2f023a11921bdcdab19aa357c1318db316662cbc16b8591116d05b66f58ced1662013c59d8cd505ae1a9432480a702da19da078c0f109ad0ab639482ac86eb0574136435f8a7614f4510432586f62d1a18acb3f097a24ea0d3c183034d0c3659d859b028d0b5e6d58d5f02920b5a17dc3c907490b5e27a8ae08157))) (q (q (ReplayFast.packedGroup 6 0x190417f82830526009461284a7167e2cbc2318b57000600dc1aa82af05021f5c4478c4886ab02744e8434995c62cbc01f87230dda21ec3c6834905fe0dc41414149966605245974281855e0a041004235965e2cfc392823480632cbc391803086a72cbc4ab8b9e86a32c941284031967e00940188c3286932cfc0128031103d06460c88f5880170c6400543358532002a18cc0f70e8909665128ee5164a27e443482511f0a09641a4831886631604196421d9dba11d418483df04390666185802301b6191433484c10702083c622418f9d8e063a0cac151032a0662170cdbf09ea0b82197cdbf16663584437832a864f0654493432596722be416e8398862b0334161431193ce101211eccd51aea03dc597802712521602030c2ff00c104fe09b86a5047a04fa184ce8b042e087417dcbdf11050b9e7458b8703c90b7e03885e6855736fc66a80f7165e0ebc1558592845f1334200837684230844559822e8513029c3208a9a831f0a240aa818e81533a2c05442d793a62cba144cec7167227e45eb818f9d16063a037c06f05110b2e1bc8ba4804b009459842c1862636fc02883af09d637ac0218d7283cb10bc5ef81f083a7074c5ef81e4857f11d410842b99666223c473820085030a0459c427f944a0d1c3c8824d04fe086a158c00716fd0abe5c28b38850322e44d9868484ff2c94128829e84fb10041974007838624c4740800681ef1b1c07b834084f33e2c5f9425f9f120afa12ccf89088d09467c48bf2849f3a043c3424d9f220ac211ccf91058108de5f08358845f1dcc1ac4221893e0d6210ecbe10ee9085e3b9877484231dcc3bb41f3945e185a0f8c7470f4107963a38ed283a72e9c76941cd98aa2cba0dbc1f3167900263318008809f199c02741498e4a08ba08ec5bf023904d609a8b40828b2c1c110407b80f62cfa09cc0130471009e0288d75126619e40138b3482330c7c24d402796de23440a44025804a2cfc59e8027064d00261848008822b073c48e8a0d046d03963f28ba481bf062c10840b78fea35ca04ec3ff0e5d01960f380b70a15015e04e8b38809f1344126403596722be44ab8b4e804f009459e863f01ca0bfc01380a70caa1fd42f98b3f09a200b401f8667014e0bfc056825301a22f4a016cb3f0cce18f41ab8034804f00940138667167d009e02780ab004a039417f8b3d0c7e2ce45978b3f01be13445998311005a015c0728b3f004a2cf4268802d16720c4402780df166618fc4f98a7901562cbc571802714ae0de42df82b500f61f444e982b3111e093c3c48b53000618cc0ff82e706a62c7c20083310de1015e17585ff0d0e084c12286290c6600fc4e98b53056a2972027c02501ca0bfc59e863f16722cbc59f856509a2199c599831106de00b402b8b3b108a22c403287230f1a21ec59c86ed04a20dc4027871f14f5019617585ff04b60b1a02bc66709a20bfc31f885100ca100407d8a0d00ad03963928b2e817b361c6c4823b0cd500960128725165d02be66a8d5f0d0236fc6d580ae807b3a2c01e4027807e071c2e0853109a6009a02bc4e70159013e17f81bb0f5a084c13d8833141a00040db403d817a120200cc01901c900ae48e8118804b00ac59e8b41165e00944a98b3113c22cfc47a88f111022e7c027802b165e0094598803d16822784478871f11e62cf43d38b710fea00fa027cb3b009e166c25e8aef1226045459981b9176d00f659e8b3f00562cbc0128b31016a0bfc5a081ad16762b8c1bc89d312a627844f3891911e223cc48d891711021c7c5cf803d0f4e079410381cd03662ccc35b8b510cba2c1457f83e105ce04e459e80b50b7e071c0c4838b03e2087402b81e682731c243fb87f90ffa029c2bd851704d1015e57b8056822b21ec5a08ae90dda0ff40e987810c921b641b88aa081df23c43d2402580562cf45a08b2f1672009459f81ad0b3612f44f088f51226170401f8b3102722cbc5a0802b004a2cf40d68b3f097a166c4f088f51226170447988f1007e207c38f8166816b2cd40c484ac804b2cc40158b4116762cbc4f088f311e22cf405280ef1d9237ac5978b4100560ab473b86c7167a2cec4f088f311e22cc40528dab03420c84139854317621d7c24f84f5004a36fc47a8f91167e3c1c59c8f6f007a1ed46d98dc715c2161473f80b51da2157c26b87f5022903be3fa803e816b0bfc7ab8b3b0a9a3e047c18551127a029c1d48661123a17cc5068324807b2cfc2df803d037206a45d28015147502965a0881f0e3e059a012c02b16822cbc1568025167d027e59189e0805700ac59f40978ff21ff43534051828a0d02015cb2f166201445d180ef1682014459882ff014e2cf43248097165e0abc052825f013e029c253898d094e2e8c33282ff014e192459789d312b21c94440871f176e196401582690caa26fc165865b016a03d4510847f0c56085c2eb89850ffe1ec43a0409f814e2cbc12c809e84bf013c3928881015903be599872511022eda028cb3d00a22cbc5988b410e4a013c05382ff0be61924077837d141a02b2077cb3d00a22cec597809716622d044ac804f15de12f42cd82ff0b1e222c34c4051967a2cc405382ff0be6025c0528b41165e097c36382af167a16fc31d87b5107a2ccc0d68f5706f22cc425382ff0c9236fc04b80a51e0e3e447638edd1ede2d04597872504b2) (ReplayFast.packedGroup 6 0x57417e81c70586026c06681d680a72cfc59c83a9072a166c0e382d3024605c435486bb00a5066659f81d7013505ae1578b32829333540408d7500160c642a18deb1762046459f8b31166a3c1c01280031682160c3fa8f6d137e0cec27a80a31b7e03dc76e8b2f1eae05ac32f819916723b2423a8875140a1e440998ced0292068473b8a910472086c15e8251164a289441d870515c220a46d58ae50f16047c2c941a181022cd46ba80a3166237ac59f8f0700060cec4df865f02661fd47b68f571dba002c18c85431762046423a8875140a1e447458b0d127e0aa45128b2504be086c12882bc82933d5c76e8cd500160c642a18bb1023211d443a8a050fea3db407b8e8b00062d040128b2f166635844378681075e1c141548a25029227e47728b7f0152220c19784371cee047c1838daa826719a44ff81331781066659f816b0cbe000c5a08f57010235d400583190a8637ac5d8811916622cd478387f51eda0cec05382fd09ea071c7458edd004a2cbc4ac87cf055e220433a86311666104c1d38b9f015a0b3c0428ced01a2108c0578bd11cee0b9c5c38b61046e074c5028ee5070a28940a4845b031d05ae59f8081166a071c1128b2e81a333b46ba8d5f0d022ccc1558b3481632cfc17e81c7166622044524081965e1c940018b41004a2a9414280ab007e0a3c59880a30fea05ac0cc8f6d09ea33543638dab04e6150c6df81a31e0e2cbc3918583034211d476e8deb01022cfc1d4815d072a166c4df833b038e00940018b41140e2b8c3e780d10cbe220433a84130d220e9c106820b03f602c41f2858b0942139436a8a20810302045d88ec91abe1ed408c887510522b8438282a9144a0d1c3c8823904360af4128880113f23b9405484d719da1bfa0b5c025165e340c68081ed023e1d9c3ca87f70f1229d44e682930dc5020659f83a902ba0e542cd8305038e0b4c452812302e2283404086a90d7605ac1a687c483332cbc3928f57050a00fc0558003166200943fa8f6d09ea1b1c6d582730a8636fc59f81a31e0e0c140e38583034211d476e8deb1762046417086c7050a36ac0d082730a8637ac5d881191eae00fc055800316822cc40518025154a1fd40cc8f6d09ea36fc0d18f07051e2cbc2c184751d163b743e782a50f6a20a45708bd1061228143c8823904360af41288b25144a20ec21788831cee108c5cf42e19d9221d450287910472086c15e8251164a289441d870515c220a43da82eb11490a3e59982af16610a160d1802500062d0459f8b2f050a06e4599840716620ea448e8001173d0a161428b31004a000c5a08407165e1c8c20a8725051d0a4e14983a6851f0bfc0538b3f00062d040128b2f05d602b40c6828e85932d0459f802515d222043c280ad1042193c1df42859666068c5978b31050a1ca45db428f8c9e0e42121c02516822b945038b2f0dda1f3c12142858b3e2cca13dca05050909663c882588347000c5a08b3f004a2cbc59c81a30b362cc413d8b311672000c5a08b3f004a2cbc57489590e4a22043c288210e460efc05382ff0c9e02b213dc0ab007e281c57181c7060a25643e7872301a2199432f8725110219d42098691074e26fc106820b03f60f9443384a10a72288447a86d509ca162a068cb3f038e0a3c06680d10d5214c4519820d1189096e161827b05920334068825b0d5213fa147c2e11681068e0128aa516762cc467682831b5600fc15787b50d8e09cc42580251672000c5a08b3b055e2ccc6af87cf165e06842c18f571d8e3a2c76e8dbf01461fd427a88291eda06642ad81190e4a3c1c6f58b9f051e108c3828e770442220c5028b7f0f223b9411c838503450b8657a8c20855f2cbc39282a485072ce40018b4115c600945038b2f0dda0f4401a80a705fe0a9459987230487207c121828307850a9659f81b911022eda141c64f05050a76001802518b6316443e881507e612cc49f82858f220aa412cc239034728940d1821a84a73b944fc8190848f1c8c597423587de087e128825f043d02061fa83f901020fea117c29d09ed0646400879b0472064410d41d7967e005c37b4191857a094413c819110d1068e1a882bc831f3b1c0548ee5031d05264008b3b1eae160c1424003967e000c3334115967e131430885230806166c117891d0add000e00180fb967e2cbc26286110a46100c200891d134d00b659789d3004a1c8c3ee86e503be175450e82b880072cc40018b3f0c822e3c280802d0e4a2cba016c64111ee026c123840109ba1802001cb31014e2cfc597800316722f3426e84df0e4a045407d4003966205240018b3b005a2cfc1ab81a30e4a2cba0d1c0a70c820bfc14181a30806247452880fb048e137c4f541a38c820db42fe84df048e2c7a016cb3f08e22cbc4e98b35014e1904012803f0f9e1c8c3768af910f61e340eb87af08d6206c1a9837103be068c01641d7814e190417f8283015a094c06880cd0bc227aa016c1d70549000e0018725165d000e66a8d7306320d0442586c705c22cd40a486ab16762cc432080a7069208d46af86810b6a0c7c1ab8b3f06f20f7c0128a0715c611a44ac8b2f13a613d46df85831eae3b746f582ff16e60ebc141845f005a3db4001840307ee17d4783891d1d8e30e4528866d19da092433f88f9065636ac43a824f000e281449f8b7f0f2220ec12c4003814e)) (q (ReplayFast.packedGroup 6 0x21a207dc0fb022904265a0866706da100c200891d05d60b5416240e786fa09f2065c0e716722d040658b3303720fdc0a440cb81ce2ce40848b3b1682235c333802f166a1b0432083f700fa12bc26584dd09be032c48e82ef0bc62544486889c821327545a040e79682199c0ae8b41149e2cec45d8af9139e199c0178b350b8a1e3459e81090c7e09dc0a9843b09e206940f1888f05d6050c357820101ce2cc20aecb3305d60bb204ccb3d0bd212f404c8c4f0a65056659880c505222cc206cc0d90c8a04f2082cb59066103460828428800f3b7458684751106085c7ab8b3b01a2095400341539682134441b41498cce06bc60c414596763d64224800a81970bb40658a4c827f2cf47b6858304fd01c603882df057e04fa073cb1901cd050e548878d0e4e227436781bb12a1039e0178b3501ce031417f8831135e06ec44a40d984223b7409e800b01b6036209fc1d5001504f676e842f046e002c51282a905e63b1c5c041339dba11d45bc4119966203144da4115821a35cc59a8b331abe1aac5ac8b7481f7305c675400b940a002a07ac89103ba0e12070c40f167d034676e88750b0a09ea058c07103e100be0178b3f038e0bf417585da815b2d044ac8a3c8093244447d89c8805b000c0128b39129e00b45a08b0715d2091c33d88210cdd00b659f8667166a2cc40168049015a045459d40ad965e2cfc1bc80ad166621ec33380031672253c4e986ed004a2be452b85d70f1a0acc5338399111e1e5437188410162170c5818aa3153a0e7454782a3033619b2058cb2f1672274c001894f15f22cfc0568b330dda0e64422887b0cce02c459f8379165e2ce437680030b4e28743688324816303441514049966a2cc401680ad00922ce2056cb3f165e1c942b2402d81a22cc459a8b3f0cce00940018311015a2ccc5978b3913a62a9446a89e70dda21ec19380b1005a03ec59d40d1967e199c59781bb134d00b60128aa500062ce44a78b2f13a62be45a98a7505661e5401688a08163000c59c894f165e274c59f8025028a2cec01a8af914ae2d4c3c68a750566223c3ca86e310561c7c3ee81f90f621df2056cb3f165e1c942b240a3967e06e409e408585a606e44264081857e28145bf81d50015014e74580a9170e05b415f805280d31dc43af802302b2050c2da4053940a0962024c2ff165e274c599887b167e199c376814f02a606545e282eb134e0eec13481bb03a2028433981e70f022eea021c6a90fca058a014c4cb1225002e59283db043d001e23a8edd085e0aa4512834716fe094a001cb3f0016001c0268b3f0016001c0018a4716620ea448e82ff014e018435482eb17f5000e00581ef00062cc405382ff00a6009459c800b16621f3c0018b4115c6256459789d3054a2ccc17f80a7094e2cd455281cb0c623094175819310320adc33883cd08c21ae41404007800e1c945974007801607bc5988b3f000e06e41758bb6800f2cd4005804300062cec01280490d5637ac6b983190682212c5d886c708ce2cc41808f6d1e0e11d42c18f571dba2cbc6af8681075e117c0148deb19aa1b1c1a084671ae60c644258bb1166a009402486ab0d020ebc22f800b0086000c5a08b3b165e1c8c59883011eda0bfc05384f51b7e3c1c23a8a070b063d5c76e8ae3048611a46768dab086e093c10e8a050f2208e410d82bd04a22c94512883b03ca01c40038e77148619fa014cec910ea28143c8823904360af41288b25144a20ec3018585049e39dc014843680932cc459f8b2f166606e43948bb68087002c0f78b31137e37ac363800316762ce41528d5f04c61cdc2a18bb105fe029c27a84671b7e00945a08a0715c62ccc2348ec70016129c2c18f57167e0de41ef8edd166a35cc35582830d020ebc6d5845f086e093c49f822119da010c18e8f07144a0f6c11c821b057a09445928f6d0b7e19542128233131a0a2c48988810c5603d455f40439dba3354597883b05e62aac7728b99056100a60d58daa801733540408d7500160c6459f8b35038e3a2c0018edd1b7e150c05182fd16621fd4053833b137e3db40148b3b1eb202ac2cd80431bd62ec4783811900a611d41a180b104b6197c1528d5f00923b2443a8a0519da03445e887050552289459284c3053a064411c89f904363b9415e80a904a20cac09f8f8080932d044ac804880a702ac5a08b3912b2012612382c880532cbc3928081166a2cc43fa8f6d137e2cfc19d80a705fa13d40518d750632150c0058e8b00062d0476e8025165e37ac5d88f07023205240ae8ced010a11d41d48053167e05741d4839502d6166c01280031682281c4df833b05fa071c597895915c61f3c15781a10cbe220446386750c62104c21583a7173e064c16783e50f061b341db83b1091e102c20c804900522a0c070870f120601a426040539d92014c43a80d10e0a0aa45128347031e197c099819113f23b945bf80a9110602bc73b8ae504e2069c175819302fe02b20c7cb3f038e0662042cced01022cd4598814902d635d400583190a8637ac5d88119167e3c1c01280031682281c3fa8f6d0676029c17e84f5038e3a2c76e8b2f16723b1c4ac8ae30f9e0abc06887050442068432f8881118e19d4318841308560e9c5cf8193015a0b3c04287830d9a02bc73b8b610152063c3a68ee5070a2d241a3819080d308c403441a1967e) (ReplayFast.packedGroup 6 0x107c000805b184a283422e811a80532cfc01480350cce01844408af080c300d4597888100522cfc3338b31113e00b45998061004a269c04e81d1039e019c48e81770002101c5cf40678cce041a030cb3f166a071c0148667044a2cba01ac725165d00a6012800316822c1c597896300522cc45a0800312c600945838061006a2cc41d48b4100062cfc4b180250d52318c13340359676281c1c84029967200b40148b3b048e281c01a86c280532cfc2e48379000600942cd80291131011e59982e3008a1fa2020cd73012a2cd201bc25714d900ce4f3894f139100be5c383df16fd00ae0948098800f001c059802b1676032c0178b3508d6258405980cb00562cec572881d02e6001a015c5970166032c003881d015a271c442802b08061a32015c007019602cc40e80ad12b22cfc2628bff0056001c06580b3103a02b4598837d115d00ae0bc81d1039e0da45074007967e02cc065881d0066001c5988b1907a200dc0038045167e00ac21c403796760c0c50889a080672ce4003859f019500ae0038b3f0166032c5988b190056010405980cb167a001c16c802f166a2cc4062881d167e06e4015872512b21f5432482ff16321ebc01b8049008e127401988f517aa038433285b315061952019c49d1662031417f8049014e2cf4399885b157e019c4908819025a0264019894908da042c5b5404196761cec0204047808a252c07c40378166032c39d80408057032c003859f1671002e333802a800f2cf400380cb16621c940058b3f1676039c2cd84d10cce031416a8a77094a1b8448e8c3102f228cc1c482028017002c59e80070166032c5998b310c7e1e345748b3f018a21ac40e8b730caa0dc4048813905aa0b941b98667018a0bfc3bf81cf09a222bc1ca8401069d002e59e800716722f6459f40078166032c59e881d000e0f4400581ad16760c0c50889a080172cf40238b3b08923d64005802f166a032c44280b316662cc417f8edd00ee35cc6af82750d562e0c3a28ced16b207cc003872519ae16d424d89591382193c59f881d0faa2ba406288a91ede3c1c1608069110a2cc417f85f3167e2cec2cd80c5006e050c0498119155d01a676380d90e0a39dc1108aaf0456042425589ed136e02e45124047819602cc00383d1103a0c0c50889a0801702cc03b802f1ae6357c13a8b3516661aac5c18745019633b45ac81f3000e1c9466b85b509363a2c4ac89c10c9e2cc44548f6f167a3c1c5a2873b1cee36fc58684eb1106010459d8f590892002c59f80b301962cf4003873b1662010459d859b168a25644e0864f006d002e0ad800a806f01f401b4041903a1ce46384007967e02cc0178b3501962ccc59880c510d61ebc59e881d1672125c02388f5000e06b42df8b3b011e0c0c405876d0602109457987d51226169c2d0891f0dd605ec3ff80a50082020407e4007808e23ac73b8e8b1d922ce40178d731abe09d459a8b330d562e0c3a280b3019633b45ac81f3166222a47b780771e0e165c6df85b500d2001c02380b30196165c59d881d11e61ce40b34007800e13ac3928cd6806f0bfc59f8885028600da023c0b301962cc459e881d008e06b459d83030eda28e450889a0808f00bc59a859716762ce459f8b3d127a2cc406282ff110a01f42f981e7008e06ac47f40479672011c0178b35019602cc5998b310b2e01dc6b98d5f19da2d6413a86ab17061d140f985b5093636fc7458ec911523dbc7838e77000e13ac3928cd681030c5c0904037967e24f424b80c5027e17cc0e481e7057600ec01b8b7309d21a740ff4047805e2cd405980cb103a1cec39c89e102ce020473b80468103106c4f38b3310d61ebc05f89070889011e059802f166a032c5998b3105fe01dc6b98d5f04ea1aac5c1874519da2d640f98cd70b6a126c59f8b3b0b362cf42248f5913ce207415089631d163b2459c88a910d61ebc7b78f07161a36fc0238b39167e04fc59e404789d6011c38288830e0e0204442864901260fca07ccc3101f200ca090cb3d024a21740c08c028093029c0904047808e01244a1414380fa24f448e413f85fe01f405385f3072904260848b3c823312ac0b7400b9d8e24fc59c821116fe04f4005869f107103667458b0d1d8e2ce4382888301b102e641d8819017104267b7814481972cc460b8b3e81672cfc5a08667016618542574017968218742f08667115e005c381405580aa1d9204acb331abe09aa037cb31014e0bfc31f863d06ba018425384db18ae071404a89ab030e01ba059cb41019618fc59f866709a217fc1cf84d9110a100c48e85310b6616f459889c705fe195427c80b30241032e08480cb167200bc59a8b3d08d61f3c4d04109967e2d0459d86670821032e0658b3e81f72cc4320806106d20562075c4030c4d01060958040819711c407d837901962d04084864109ba137c2f186671662046447282ff16e615ac075890881f700bc5a086670212137426f85e305da2ccc07d84d1167a2ce426584c516762be42348f57019639dc6f5802f166a2cf45528d731abe09d459986ab17061d144258ec7033e3a2c0be8bb10ebe2ce45a08f0702921a7c16e80dd028604fc441889116fe0fcc1448b3082933b74110813f10760bcc7788ef3090a2aac77289b90a9e08ba020c04107ba2c020a1c64715c103ee6df80fa822b094413c85831ede)))) (q (q (ReplayFast.packedGroup 6 0x10041ab8a0f009d0136598805d1672002c59e8c1700d22cc40328c17009a2cea032c05d16722cc417f800b167a199c0328c1716ce01a40e881cf167619042628b6880cb199c5978035007e1c9403a81c706290176598809d00ca199c02e406580ea275459d405d81e22cc2019c0c901d5002e33384d1001612ec59c4031800e00a2005cb310016199c268803311ea00c459d861102f2073c0e8805c809f01d459d40318cce134447a8805007e2f545998075040a2c8c17f8c17150e0e4a005c03311ea199c0058aa91665002e33384d1009e2b8c2df803311ea25645ec800b029e00c4279807b00de07041a289c30349002e032800a80df0444513400b8016199c268804f056a16fc01980c7166a2c8c3d6891b11e62c8c48c87a706ca1e0c07f870880cb199c01988f5040a16fc03d84f317b2256403289c3006501960ce80648017184433383a308061004005404f8066199c59d88f50c2216fc279807b00b900ce0198b31017a031433384a500ea2cec073891d014a1dfa019c66700660f1c59d4033817a02fc0378667009e2ccc26882b5017a0b540568b35166203140848c1700fa214c57f8b0501de00cc4d089cb0f061b2a03ec8610e721cec03e40bf817e2b8c05e8b3101da2a3460b40bf8cce0de42df807b01f602f6597800313a6106a056c667038e14a2036c9fb00d9029617f8b308127007c00d8b3b06720c32046c0ef0881022e2208b40810304ac46e407f96662cd43558d731abe01fc6f58725166233b466b88a9038501fe5998d5f014a33b203ecae3011901b659d8c31105a0482034c7cf07a616c201dc03b1681018e59880c501a900e659c8ae314ad004e0098b350d562ccc01c806900c62cfa034c025167e000c01a86c50cce028c598406380c62cc417586650cbe004c59a86ab16660bfc4df80490179018e0098b350d562ccc0dc8b67166100e659c806300d200e4031806d00262cd43558b33167e06e41698b3105fe311a034cb41167e199c034406d806a000c5838013166a1aac599806d12c60992036cb3f03720b4c333810480c72ce40098b350d562ccc59f81b90b3e248c598403980262cd459c8b3f0d562ccc01280810372001c169860500da023c175807d004a004c59a8b3900c62cfc3558b33167a059401c83fa80fb024c5984063967a018c00c8b3080c7009459c849700262cd46c48d8704821aac5998b39004a001c1698605167e2cf40b28081037208a4047823b00c6199405e808b086a0ccc2f18b3113e22ed4049406d8d562ccc1698d891b0e090405e82f10cca0b32031cb671661004e0098b3e807b258c5a0403b92c6190a009c07d023a2ce401e808f18b631641e486370b2e2cec24b8c3b05aa361c009807f0bc600ec3b2810303fa07dc0368063050d01f608e8b39007a023c62d8c59079218dc2cb8b3b092e2b3c00983fb0f522cc201ec003007a258c5a08667017d00f653780351012316c62c800302be21bc0128b2f023a3b2459c8d871b122ccc40b86ab044e20445988ced023e02fc3338b410c862b7456b839b137600d4012800316822c1c1328a07015a36ac14c8cd510960cd46af8681166608f403e831f024a3c1c59781c711aa0f4c15688f1088239dc6df8deb0ebe13d414b80af029602cc16f80dd112228941a38127030a00f425689190b9a200a093c1c7032208d47b683d70b8203847ab412580062cbc47a89e7137504760e3811d165e009400180350d8a199c11241218b36103208ecd891b0e08b44fa82fd16620bac4df8209067601245a5411b819201d208cc5c9038e199c41f84e109ba297a085cb2f13c2000a067c64f019d01fe2f183fb00fd04260dd87af0589041e0168b391666175c4cd839705722fa408e8a1d14361752082c2eb03620b1203acb3f0cce01d401f81c7044a2cba03acb31167e199c082810700ea2cf451888af0316000426c84b9134101d659f8b31020e0b540628667146213e4457807503a213740d88730820f2cfc60b8b30820b2cfc5988b19166503fe0f0888e81fb0b540b4403f805200fa07cc1c70b9d036626584d117660b72065c88f04021e5428e40bf967e071c1128b2e8173160403e40b1829e00c2020c0411779026627a8dbf1b56182c13985430131004e59882ff01622cc417f8c170026073c5a0820705aa25844d08c470f0a1fcc55e40b1967a061c14a4071816201c2059c93f0f661a5c17d401380262cf459882ff030e0a52009cb4116722b8c0e782d5140e2cc45b382ff12b2311c463400f839e003c009866717f902b60038028815718942bc8a94814b044c59a8d730d56041204cc1130275025659c8497067a294c51f81f4812704bc24881028103197c174407d89ea156a03bcb330b4a01140f4406193f60c3201ac029015500c659c8003129e2cbc4e98029015600b60aa815700ad00a60148061005900a659f8b2f005222043928b3103722eda014c003167e009459780290cce01dc0934029804a018459a8b33006a00a40308b35165e1c7c599803100d100d65a084071682018459a8b2f0e4a2cc438f888100522cfc17f80a718160b1c0e7824901fe00d203bc18d168101a659787250c2a2cc459f89a7013a019c0e881cf06c628da030cb2f0e4a2cc438f87231102000c59f8025048a2d044b1866e806b2cc40018025154a0c4446a81f9108e) (q (ReplayFast.packedGroup 6 0x2435f4033801217e2016c0090071005e59f803f038e170407040118012009400188d5006a013c1dc807d01be1bf2005cced005236ac0088009004a2cbc00581ed006a340c5988d0113d21f5c001804f0772005c46a87f51325005e0148dab021a36fc41440119aea03dc6df8828801700a46d58cd500a236fc414400980122ce40638b3e8013002405280d900650026005800912022cd2005c00b0cce2cfa005c009166a0294005870d02362cfc1bc80d48017002c59c802d0005002e0048b3500162cfc33383790ca620fc26e809b1661002e59f80a500ea0ffc0438615001602f400180d9089a10ca007c5970005002e0048b35014a199c08e400996622cfc08c8009001600b45f3400b967e031c59c400980122cfc06380d9167100260078d5f138e0024005400f96322cfa005c0111d8e003c00b8e77006236ac6b9829919da0434425801316b202e42c2817d0ebe2ce459f8667018a002a008c011167d01065bf80f51449003e676800f1ac2044c01880411ae62d646d58dbf09ea0342020c00f16662cc459f89c70cce0c14427402381d22cba007cb31167e199c05189c7001e008c66a87b51abe00945978b39167e199c6768b31023202940188dab1b7e040c27a82ff013a03e44398835105204140e3821300ea0b3c31983130b921cfc6818d01101a27a40a0811f0cfe1f5c2d781611196193c3178b7d0961008e59c8b3100222cfa007cb3f0cce33b45988119006200b458c802280132cfc3338be7024e015425285e100d2181c1bc8119015a02c400485bf00c610fc48e800f05ea0f62008c09d0021008e6af81131b5636fc27a80fd1052010200bc0171672031c59f4017968a0462005c0dd1e0e3d5c50280ff00162892008c8af0022005a005cb3d167e0464018800b167e008c0908e768047008c745806a80472c3449f83df024d002e07a812900163a2c01f8b45154a235430686671cee1904053888316fe0fb41f8802301b6191424985ab13020be4187818b13fe0c8c0758079041e09ba005c119005a2cfc33384a500aa17840058401115d002e005836c825309d46b98013170600c46d58dbf09ea20a40828680824f029401f84a500e901ae33380d9094a01545b38641039e01aa090cb450231047608d870c80d70da40354119800602940198b3f00062cc42528357115d04561eb83bd022a032a08bc33f0a7e142202dc0110fca009c31188a70ffe016c38540a5967e2cec05240f581ea05b459c40dd84422acc06e41118932274c34940c3965e0b8c00881bd0186261c615410f9eae289418e80ff9eda2cf459d8f570b0603fa084ca2506963d6459d8b3d1ede112407f41079d922ce423a80dc81a320a4082406f90a603440374033806601d2082cbbd00262e2a081cb331abe09d45d58b350d5635cc340858103690366016800280cb1e5446a8a750e02095c4504037804a00d4362802d967e199c0818065167e2cbc333802d03a2269a016c037020a036401a80250f9e2cbc5cf87ad154a1e5c35c803f129e279c01689171375019659982eb15e100b659789d3129e2cfc3338025006a1bec016864100c904165978b3f0cce071c11240d9965e2cfc3338b35038e089201bcb2f167e199c0828035165e2cfc33380d9006e041c0e38224820f2cfc01f8379006a03643fb815102062cbc4e980250f9e253c33382eb173e05d43d68741020d041659a81c7044900de0128795154a00d453a88d5036e120c01b41038e4a2cba07fc79106a2032a029c2e700a500ae095802a81ab046459f40cb81aa032c11c40d38052034a057c029015d03960728b3e805b053c016408181022cba055c61501562d0207dc2cb167d03c6308835b168103be31f864c81db012449b40eb80162992017c02f015102e66d580b881ab035410d4007800e00a2073c0291b561b1c13940e3804a160c01a40d5857a002c14f4005800a2d02046c08d1681025604a8b40802f002c00b40cb80160932064c2ad1681027e04f8b40818f002c23840c58016104205fc197168102f6005825c8163002c26c40ad80161222052c00b149d02162828b4080fb0ca45a0407b96522d02037cb2b168101ae0058a4c80d3002c4f54067930a2d02032c00b0769018e005836a80bb284c5a0405792b22d02027ca071681012650a8b408073208c5a040278fca2362002cb3f10c2002c02b89590f0a2b7c56c804f000e0d6c3c98b31014e009c01c8aa500921ebc17f89c710b61cec39c83c10fb2309422a82a70ae61ff44e5844f00b6158c3a48c0f096e24540028131012e0852024c02716620bfc005804f00ae25644e382d515f60824332859b10c21cec39c83c10d7e018c0248691074e130410681fb15060f94087402789ea002c02780071b5633b430582731aea212c59888a9166a24043928cd7004e156c74580571b7e038c5de8bd115020bfc4ac80a7079619a416d831f09363c1c009886100d61cec39c81cb1abe045c1e08f590c4228645c380631eda27f409e405796762b8c430895902e5013e001826d0069002e0058b3e809b06ec3d78944807322241e2400b8cce2cc4027805d1672013401a806506f22564597803916620b5c05882ff0cce0214599800b167a0bac39289a7106a1a1c0dd8b35111e18cc3a080570fae041c3c480cb0bde2f1c033404f800600cc5b38c0d03a2) (ReplayFast.packedGroup 6 0x17b4030823f00022d0c15381bf1341002e59880170036000c0068b3f0062001459e801102ca0e5439d89c700122cd402e88550002002c02d84be8037000c0068b3f0062001459e801102ca0e5400b81810e721cec4e38009001e007c00d859d166a02740a38093008e002c324897500b5005e59f8011000a2cf40b2800300222cfc2ce8725002a005c04481ff001a0e5406181e706721a3c02f88d90371005e001800d000a2cf4008800f00aa2cfc00b833f00a205941ca87f111be1cec51188b1011500560018011008a2cfc0028b3d097a1c940b882e30b3a1a4c175849d020229ac14d81ff022e186c61a802a801b000c0088045000a2cf40078055167e1c9401882e3040a020c59881110d261cec00e842100a2018c03d800d0116023407780a1002a23c403387330ab900760018083097a05c4171859d05ee003400ac00301822fba006c015001a002a002c0030062003c59f8011003a0004002808312fe03c44304005800605c417187e503d6001200ec003001e015400e8009166a2a9459f80110062009404d8b4312fe020c4e3873913421ef4103879700062cd402285a3072a1f9401381e7097e1b7c3ff8b62804b00b44d0401d8092015c4d04011801e015439d8739002201ec43040119666003c002800305aa2cf459888a900122cd459986ab006236ac6b982991abe09d45c1884b0d0202e4676872519ae01fc4e38b3f002200747638e8b0306009407a8647015236fc310402580062cfc783800f001235cc0188dab066a0a646af8275166a2ccc3558b8310961a0405c831f00fe117c00e8e8b138e1c945988b3d05aa0044763818301ba042200ec1ad1679004625e86250006125c036400f8b2e000a004c86100121fd45984009967a004404d8b39001202ac0678003167a004404d8b39001e0074047873d03fd0026001800f003a2cf4008809b1672023c00480690e7a1a6a004c003167a004404d8b39092e023c3bd8337009e2cfc3ec8b310f522e3c004401d803a2cc2010c2a9021d007618580a707950046008800316761efc59e80048023000c2cb8b3a801f000c59f800f00222cfc2e08189002e008400186490a5a00742658497014a2ce2007cb3d004a008459d859b067e003c001802116761efc002400f801e23f411180f30db1009600184971672026c59d87bf000900460018055158a0042010c0030136013c04a401d800614b405d84cb014a00cc3148075085a03cc06b86d6802f008400e8b3b067e0c32008c06900aa294a005c0030c32020c02181e68013000c0f383fb1125000e0018b2f0e3e00240a6809e80132cbc0018009166a002c0588b9e801300d4001802500f23b2459c803b005236ac07380a31bd6335400b8d5f063601cc4258bb108be004c0058f6d1e0e33b40718b2f001229cc53a8a290cfe3d5c18980bf1cee10dc0a5807080132cc40178059167e0c140e3800b004a00d40278003001223544c98010805f00d4001802500f23b2459c803d009e002401c803b005236ac07380a31bd6005c18d807310962ec422f800b1eda3c1c67680e3165e3a2c0628bd111e213d45cf81b3016213b46ba8a29015e3d5c029401785a62cc41828b3f038e000c01e8025006a013c0048c470071002e0018b2f001602fc73b400b8016028c6f5400b817a005c441800b000600dc76480291b56039c16883211e0e2cc42a1801905fe029c5d883670ebe161414681070cd201041a54017801602f40148dab01ce0b441908f0719da000c74580c7006e357c04c8ec90ebe16140d68107101d002e05e80031e0e33b459880291b56009400480e701c600d459f8cd5165e002c74580371d92004c0d68f57018e357c4258bb10b0a36fc27a82ff016a029c552806506ce0a3408f8313086e0b7c07a8a2507b6032c12883d7009602dc130400b8016039c00b802f0fea2cc2017c03f10962ec45868087065a220a00bc025006a000c00b80791d91005e27a8dbf002e35cc3fa8b30802f3c1c5128003007a2cc459f80171abe01ac7838a25002e17ec0058ae1110600a46d58ced166200d4001802519aa0f7c5bf80c900962d8426b8b8b126604dc3528079005e2ce2064c0e307de032c12883d71eae06b2035c06b007d031e0518b3f1d1616fc1bc8b3103722e9426981a8817b002c3238ae0810f0f7c01a8003004a10bc07a8b7f00f23b22039c00b09ea2b82035c0a305a6048c2ec8125019a151a017cb3f127a16fc0018b31004a00d401d802f0a1e147c1258a7903fd00be59f83791ac2357c01a80fb01ca076c0ec808700d5005e071802f07de032c12883d71eae06b4001803d024a005a017cf0700263354340800b15c233b459880291b562e2c26b802f0096034c03940a3804a00d40278003001202f459780a3013d002600483b8800b0024002404980120122037c00900dd0316004810b16810236004808c8077002401d409580120252038c00900e1014e0048052817f0024064409f8012027a05ec009026902c600480be815b00242f540a5801215d2051c00901d902760048c70813700240e5408b80120862042c00912bd01f6004808480f70024603407980121b1203ac00900f501ae0048a171681019e004806680d300246114063801230f202ec0090115015e004805c807b002401e40558012015a027c009009d01460048a348073))) (q (q (ReplayFast.packedGroup 3 0x7345998d5f175a01bc2048a91049e39dc03840058e0a041c50280a901ea289408a8133015a125c7b78081164a0ef40658251000900361278b3d016602b408380208017004c2cf8716800b00645d6400190c2000c59f801105c6003c02a8725000a2cf40058b31138e1cec39c809d00020e341c78c3100c100060048171001a2cd4026885b002e000c0048b3f0022001459e800d166a271c02d80010006002c007807d0022015459f89cf0b3e00341718009166a013439d8739013a2abc4f68b31000a2cf410381e70126168c00a86291686024437781df037e025c1534001934200040b281e6802f251402380770fca) (ReplayFast.packedGroup 2 0x35cc0038dab09ea36fc3928cd719da2cc44548b39001603dc01180d10532150c414855b066a0c7c22f8ec91e0e271c43080011eae2cec00280031672001c0478ec909ea36ac0048d730e4a335c07b802301a22cc44548ced1e0e271c43080011eae2cec59a8301015a125c0428f6f00260b542cf880b10ee)) (q (ReplayFast.packedGroup 1 0x1c6d582990a8636fc27a833510c2000459d87250e723c1c66b8b3119da008c04e806301ee22a40688b391d9220a42ad831f08be002c00680030012) (ReplayFast.packedGroup 0 0xb3f0006000460b8b3080031cec00180091ae6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400080080000040000048000000000000000480200008a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400080080000040000048000000000000000480200008a4000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400080080000040000048000000000000000480200008a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 59, 77, 87, 90, 155, 158, 182, 207, 219, 234, 250] 0x4000400080080000040000048000000000000000480200008a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
