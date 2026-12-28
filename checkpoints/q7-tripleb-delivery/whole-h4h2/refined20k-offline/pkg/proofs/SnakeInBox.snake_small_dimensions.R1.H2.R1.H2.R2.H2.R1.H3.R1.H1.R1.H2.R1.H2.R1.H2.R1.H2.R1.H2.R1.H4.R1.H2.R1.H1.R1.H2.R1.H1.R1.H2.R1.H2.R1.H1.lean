import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d84f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1171a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43685d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b45588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3ac728e3)) (leaf 0x16a2cc51833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842e851) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1181d3)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x13e26c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d432845) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba344668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5602c)) (.fork (leaf 0x16629c51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c72869)) (.fork (leaf 0x16625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1121d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b23544c859)) (.fork (leaf 0x14622c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1b432863) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744680d) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11a804)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1111c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1722dc5a8b3)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc5388f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x72064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbcd722e2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc29833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc35863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x110197) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21e434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x6604c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16626c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xda1341680d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219c32829) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xea1a432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021e43a859) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1622b45288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10d1cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x14e29451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe619431823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1422741081d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10f19b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10616f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de39c638a7)) (.fork (leaf 0x11318f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233464851)) (.fork (leaf 0x1021c436851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c851) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba354698c5)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5a034)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x14624c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021e43b839) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec5588b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4d62234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1762cc5589b)) (.fork (leaf 0xd619431823) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d639c728e3)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1da394668c5)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd219c32863)) (.fork (leaf 0x15e2ac5382f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x11018f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xee1cc31833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x105163) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d638c5586b)) (.fork (leaf 0x117197) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43282d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1422744c821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xce19431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ea35469855)) (.fork (leaf 0x102175) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d21a432829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846f8d9)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac578ab)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da3346288d)) (.fork (leaf 0xde19c2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842f851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10f1d3)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1111a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1be2844f88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15224444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434859) (leaf 0x132834))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1942a845)) (.fork (leaf 0x1622b45282d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1181cb)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x87)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11718d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd619c31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1b235c6a8d3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d88d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43a86d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x15e29c4782f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x10c15d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437831) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac738e3)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842e821) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10e1f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fa3746689d)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1d432825) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5702e)) (.fork (leaf 0x1662ac51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43b869) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d63346588b)) (.fork (leaf 0x1da1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4561234)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1181c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc34867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20238440861)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3344684d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x73066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x10d18f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbd5732e4)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xf61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d638c6586b)) (.fork (leaf 0x114197) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (leaf 0x1ea2f45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619c32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023846f8dd)) (.fork (leaf 0x15623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1622bc568ab)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45a839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a626c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1101a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0x13224444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a839) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba15426845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x10f1cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10c16f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c53867)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10215d) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466891)) (.fork (leaf 0xee1d439863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3282d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb155b2b4)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62f45d89b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba35469895)) (.fork (leaf 0x1ea1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c456831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x5b036)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d454839)) (.fork (leaf 0xbe15c2781f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a473869)) (.fork (leaf 0x1a625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x18624c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b45582d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1da1b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf616c1d81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x19626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3946a8c5)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x118a2f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x11218f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625449883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x12622c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219431825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c63897)) (.fork (leaf 0x106a0b) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822844e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb355f2bc)) (leaf 0x17a2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xce19431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10f1c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846f8a1)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63ac5d8ab)) (leaf 0x360300588ae1582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6d05a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c638a7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842e859) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1111d3)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea19422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2944682d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1c629451883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae15429843) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f89d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639471863)) (.fork (leaf 0x15a2444688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1d239c728e3)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33847) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3946686d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43a85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437869) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8e378812285430f4c577429f8f761b9214dcf75027e3dda14bcadf10d219a435642958e86297a147c1e5046906de0db8ae2851b215457240d181a203b409142898f0e2eac3c4428787a22bba142c68917321a1a141c3d515dd08466c482111b1509ce1398aec85030c94575427f859a0b1c08e427d825e1ba439f86e484f708fc5a9823883bf0ec41d6812083b3077c57f81d9037a1e220efc1c103be1e220d8c1b115c509e629f850e84e325c4138427795de0fb41e9827586ba0d7c08e4273821e250c138c975024509be21884491536099a135ca9f0a2d09a62a1850e84cf228450689d884c7244c48a811e84bf143c12ec35906ae0472087caed127e043c4a1425986560cc409042579f2e3e9a0b8c1711bd509560b88de8849705c46f3424582e23792116c1711bc5051e0a38cfc8453051c67d4227828e33e2112c14719ed08860a38cf4829b0534677421b829a33b2107c14d19d5081e0a68ce8840b0534673415182a23342100c151199d07ee0a88ccc83f3054466541f782a233220fac00b198107ce0bc8c6a837305e463441af82f2319a0d6c17918c906ae0a98c4882b3056461c41a782b230da0b7c16f185505f60b78c28829f306c0be814f1819068e0be8c0883432b74322419f95ba17b20cec3ef15dd066e1a9811c83331c1c3c741978d8a1b1c58041959bfa37fc0bdc2b515d505c66ef80011bc105ae0d68ae2804b2ba417c80250601055e6208c4302ab18bc572409b8c86026c5734151998a04bc663414d99c633940a1c71515c6050c57387168297334c59f8cd4829333fc680816b02ea2b8439d8ae2828f33c40998cf2814732c46578b391909002e0058cab1931002e0ca80a302f231b40bb8c5f02e2313c0ac8c3f029605240a6815102aa051c0058fa51f462f3a005c00b17b9051e0a38bea82ab05545fa415182a2300a0a6c14d182505260a48c228297055c61840a382f205dc0a9815902de32046418c7118d6316c62e8c53189630e4615817b029e052c6058c0d180e2fec0518bf882f7306c60b817a832b05e40bb8153192a325c642817f18fa31ac62e8c4918822c84621417f990a31bc5978c7082fb05f45fb812517f105f60a58bfa82f71a8456f417998c204c4631417782a605c4626415382ee05e40a9814f0296307460f8c17181630346038bfb01422fe20bcc16f185905de0ac8c3a82e305c40b78157185d05c60ac8c3c82df30940018c2682b330cc0948c3482af05240a98c20829305340a48c10829b05440a68c0082a305540a88bf282ab05540ab8fa31f422f320abc00b17b505560a38be882a705240a78c0e829305340a48bfe829b05440a68bf082a305440a98fa11f3e2f2a0a9c00b17b105460a38be6829f05240a58bfc829305340a48bee829b05340a78f9f1f3a2f220a7c00b17ad05360a38be4829705245f6814b029a3e6c7cc8bc4829b002c5e9414b828e2f820a4c14902963e747cd8bc68297002c5ea414997c6051e56d8bde80172b5c5e8400980122e0c005414580122e04005413f80122dfc005413980122df4005413780122dcc005400780122d640054005800a2c440034133800a2c3c0034131800a2c340034003800a2c2c003400180022c24001412f80022c1c001412980022c14001412580022c0c001412395ba2b6457e412195b62b5c57d411f95b22b7457c411d95ae2b6c57b411b959e002a08ccacd0015045e4d8800a822b26bc0054113935a002a088c8c7000d043e4628006821b230c003410b9182001a084c8bf000d041e45e8006820b22ec0034103911e000a080c88b000503fe444800281fb221c00140fb910a000a07cc883000503de440800281eb21f400540f38e62001a078c72f000d03be395800681db1ca400340eb8e4e001a074c725000d039e391800681cb1c8400340e38e3e001a070c6e30005037e370800281bb1b6c00140db8db2000a06cc661000d035e32f800681a3197400340cf8cb2001a066c657000d032e32a80068193194c00340c78ca2001a05ec64f000d02ee30e80028173182400340b78c0a001a05ac603000d02ce2ff8006816317f400340af8bf6001a056c5b9000502ae2d98002815316c400140a78b5a000a052c5ab0005028e2d480028143169c001409f800e1694002409d800e168c0024099800e16840024097800e167c0024095800e16740024093800e166c002409180061664000408d8006165c000408b8006165400040898006164c00040878006164400040858006163c00040838b160022040c589001101fe2c2800880fb15fc004407b8ab6002203cc559001101de2aa800880eb154c00440738aa20022037c503001101b6280800880d710840044069883a0022033c2c100090196144800080c70a1c0004061850a000202fc2830001017613c800880b309dc004405782ae0012029c153000901460a88004809b052c002404b82920012024c12500010116091800080870484000403d823a000201cc11b000100d60588004806702ac002403181520012017c0a5000900ae0518004805301dc000402780de0012012c0690009008e03380048043018c002401f80c2001200ec02b0001006e0028023000d0066002801d000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x4dc7774245848a0ea476f4245826e3baa113c227048a065470442458762385a113c3ad1c4908961128227032a381a113c3b11c2908961d68e22841f083c11281951c0908961d88e12841f0eb47104207840e083c0ca8e02841f0ec47084207875a387a0b8c171040e0f546e74207800e37720fcc25503f20f546e641f9800e376a0d6c24b035a0f546e541ad800e37620d3c245034e0f546e441a7800e375a0d1c1a3044e05bc66d820e83470524683417d82fa089410381f919b105f60a48d0482af06b41c78157034e05f40d183b287a31be4572425f95ea14f412f438b9d4a3a9c1b283d086372b8c3c9838a86331fa43f389fc85af000416b416d87da0bd209eca0914160c6c18c4127825e05b409e8126854b04a415241f183ca07c21adcaf506b609a2241c68b171e1a4223fcae50fc62e443f040cd819a2b7a23ec78b15c511ee28b8af488ef143c57a44758a322bd2239c7fd15cd11be3fc8ae688db1f7c572446b8fba2b92234c7fb15cd119e3fb8ae688cb1e3c571445f8eda2b821bec37d15d911760008890827304e4548445b827e2b0222cc005119d05160a2858287b70f6c57743d987b22bba1ebc3d715dd115e098866288ab2504576445382862b7438c428b80020a2a0d0c09b034111464a18aec889f04bc093437f86fe2bb21c0c38115d90e161c28aec87070e0c576444982661cca17cc2f915d100b6092802c85ef0bdc574418d831a2b820c3c18715c101c600180708307060c570418983122b820c5c18b15c1110e09786e484130824573420b84162b9a180c30115d10bfe17f8ae8887b1dac57044358eca2b82219c14515950c9e1938aea863b0c74575400980122b52217c7db15c910a62888af4884f1acc56f44258252187a211c6b715bd10863568ade883f1ad456f441d8d5e2b7a20dc6b115bd07ee004858c82df07ec0b78cb9195e32c43618ade82df05bc64c43059d4a0c147534185830a2b8220cc84b0c5a1a3220bc2b515c1104e5718135037606da208cd350f2e34da0cccae30f2606621d9c3b3183105be0b78ca287370e6c7b5440f87363da20abc15718890e3e1c78c548817070c3d08ae2880b2a0c52f440385922baa1fecae50c560fe21fdc78915c50fe657288070fbd0fde7a38a891e910fce72983331ca90fc66c4880b1b150fbe75289771d4d0fa63cf81dd02460f8e002812087ab37141308dc287a7365c6cc8d891b1635f45aa8d7487a3261c58043cf8fea2b9a1e6caef07a22cb41ed42fd85fa2ba21e4cae906022c5417e43c795da077c576833d07ca0e120dac1b515c50f161eb8b6307a10ebe4b9896f160109e613c8af487572bbc1ef840107b505862738161097d0cee39f8745023d09861308ae710e62b7a191c247046d08060f781ed023907d632086ac83732b8c388831283570f144bb8aec82ff0c8c57541798ea61d5408f4177824a16ea0a9c74f0e92047a0a8cae50fc62e8c3ef414d8dda1f6a0a5c3af07562bfa0a3ce5306763952005c14b0402051c0a6815919c205440dc81ab0016054c0bb81791982330c0bf81f518e232c433d8c4283eb312462e81f518e232c4629869515bd07d66358c5918d231fc6488c99194d06ae0d58c7903ea028c64641b983ea028c0dc8c911952002c66142018292342a0a5cd1f1a3a0804686814b1a1d08060ac8cdd043608a40d7c1491a11056610081af02de32a40ac81b9192506be65f816f194632620b7c159191e32340bf814f18e905660a781ab18f5053e0d783c7079205640b783b3029d0f260ab8c46878f0e3c62b43b395d60ecc56f8c170bce30521d9cae3182e016c60a40079ba2001c6e943b19c16001470643ad95d6386457782dd1c350ea676d82b71db90e7e574839f1e7a2a0479f439f95c23cf426b8f3e87373d9c19f8f64872f3e1c0a28f8883e73e3c0048f90837306ac63f81f3071e05dc62d41ab83720e5c0ab81aa872f0e3c62c420384062b9a1c8c6f50fb50e3e628809b18a50e366578cb10da61b3409142d785560b5c145438b8e0e1e321c3c001059e0a4c145437b8c4e1f921bcc7e115c90bd61f783e505ea1a321bbca6f14b90dd60a1809b0fe6080a1b9c6650cce047a1b8c9db176e27721b7c93d15d90db63ec8ae486d72ba426b802486cf023c09043659d4a3a9c166898f15d9066e1a7819a841b0834573435394b22eb4530434d8a2a2bd21a5c8690d590d264dd89bd023d0d163b38ae086870d84577433f953a2b9219ccadf0d62031c19bc6bd02450ca6223844502390c9657582b7064d0c865768943176e2512063cadf0d62031c356431f927e2bb218dc6cf0da22c0218cca0f1416282450681230d921b2c58043179e42284479143159316264409143138f0e2b8a10ccd890432362a188ca1b142a2c02184cf6d0a9a3dba182c98112fa048a0d9cb4103650bee4e189c1023d0bd63148aec85e70c8457542f19a763542172c94715d90b8e45c811e819b02f406686b285c33d4409c8f5285bf096c14742cd9d4a0ecc75342c58682145204dc09b15bd0b0e73b8e8c826f3b9c09b8ee885773dc415d42c195de0d441e842bf96d2145a15ec7ff15cd0a6e14d8f7a85770a6c7bc42b99416282458042b788322baa157c2af0d650ad642786690d150abe5c586b483e32b9c0f88ae5055b20143ff42a9880e2baa152c6650c3d)) (q (ReplayFast.packedGroup 6 0x95c02381568b2b165457445f39da20fd476745f19f0a07ca2f7c16f02b117b60b484df89be12fa2f5c4111a1d00de0b380368bd328c45168a068b7f16fc50245e18566101c1d3458d8b1a2b8a13ec11f05f61c3c13e4037806e00b22eec427016210822edc1550c5a0e0a2eccb8d0d15175e31d85688bab1afc3608b008ba72b7c35d86350845173e57688a90c5a0c7a172cb8f05c9171e2e38b8d08d5173656f86bb0c6a109a2e5c63b054911ae572880508d5171e57288050de60de22e2c6bf10a61a4211cc85910aa08e40ae8ae081db10bc076846c87eb17141fa8ae88b8b268457645c1807600b2144c28915c516fe08589fc8b7b14c428dc51d0a3516ee57782d90b73101c1e6458b9ce63a2c74e858a866b0cd4090459384b6164a2dbc793024516d644a845c8b6718ec0a941cf9a6a073c69b45b19b1220346c5417d8822348c1d8414f8c760f3a051c14f014605f22d7ce5d0b5b38c472345ab9a6a070c69b45a99d4a0f0c75345a795c61c1c50280f108c916967828f168b3b167457145a3835e08a22cdcae303721c442cd43159a6a1e7c69b42db9abe359a16acea5062a3a9a05ec0cb017a11420f1c2db05aa04720f0c1e103c604722d0ce7d1d09167e6c488171b1516763888a870372166e05984648b17133c28884d31d8e136c125858a8b33110c08f45979d3a3aca2cacded053a37ba2c9c1730469164657780c507da0a8416982cf0401163e21a80b70879163654381b88b17139477d85850b133c242c3cf191e5106ae0d581208b0b13ec1d4829b092e06bc15d82288b07201c0914581900e115a2bfc2db05aa08022becaef07ae2d94150457b8002047a2b4c6210849158e4eb80ef13bd08ee11a8b47047503a607980e908e515862118b950835157656f86bb0c6e109a0f8c1e503e22b9a26cc4d9097d156e31688550d1107c638281f08ab32b9c388864115620f3a2abc6bb0c4e1a3228ac51515cd15562a2839c85eb0fb435d82f48aa711dc061c54315cd02fe05f80c302390a76454829d15d9154657484cb00820be20e5c1e50395153e5708187167a06322a5ca9b15c915263a58747023d151e09e852d0b92120a2a2c09b0841150631486bb0d190ab65738709055914be37981228223277408889d688d71bcc23545158c6a201c15e8ba908d1072e0628514838b07140e581de8a5b283450781228a572b9c1058b29041906ce57181b30361057e01b80c302be00b2294c2b1051500e601e803908ed07ae57a854308ee07ac0f4811c8a4f04ec2274519888210fc08e418383062d140c24517837606fc090451584b6091c0ae82408a2719c42124103820603fc4fe45119d663ad4166850f9d3239ec742450d86662ba2122cef71da60912285ceab1d7d081e1038e9a8a133a0474d45059d023a52281ce591cdd14060038e4289ff38b472143ad9c5a39220d3c1a7075908b611683ac89fb363c6d144939b1e36a2248c4851af1123e6b18d78891b358c6bf4221844235420a4c1491a59122e6898d2c87ab052469343b19a26349a103c20709263a0a103c195092239c20cac19507aa396a0cac00707623912003c195034e081c0038df4832b065471741a78916069c2478dba891712242468da48913121c2458d90890f12142448d7a890b12142438d64890b08842428d52844308141108d3c840b05241028d28829307dc0a48d1487d31e640ea83e8853f1d1c4dc812f0e1a1bb414f449d957222c2226cab90e390e7e564864887372b242fa43978a9e11320a7c14f093905f60a78c9f02fa0e7c65b41f7829e07dc1cb8ca085c30b841cd4495892a0e6a24cc2e1093113ee24a849889eb3c7c79744ef9e3a3cba275cf1f1e59139678e8f2c89c33bf478744db9dfa3c32269cecb04a9133e7518eb8899b3a8475c44c99d463ada263cea11d6d130673b8e8e897b39e474644bb9c9e399225cce511cc912b67288e668957089c71c41719b5e05c2254cdb102e1129e6c38d9a894b36146cd44a39b0e3672250cd5b1ae1002e0058d48893f002c6a3449d993e07da0a7c49d029e31da24ecc73191507ce7bf81f284533df40f9421b9efe3e0a0d7cf7d1f0505660ac8d3083470564697400b82b2002c699416f8346345a0acc49d035e08a410d816f02b2337a24ec1a31a35126e0d18d1883e73e040f9429b9ee60a6a1cdcf63073512667b0839a881f3d7c20744979eba103a170cf3b05c1125679c82e087673cdc1d943a99e6a0eca1c7cf33071d095676c825484973b5c12541379daa04dc1d48ee0826f04dc77644939cda124672b83d59c820ec60ca8e2a844f37ec11342259bf20892107cdf7041d0eb66f98206832b001c1d683b11be2065470043b18762383a1d6c3ad1c3905c66e0817083f336fc0fc41ad9b7a06b2116cdb9034d001e247822d000e36dc1ea8dc6800f001c6ea448f9b4212366c6848b9aee12266b084879a9e121669c82219a4a08160a48d1083ef32d40be4149873e0524110820519ae32cc0fb41498292340a1cfcc9d072f31cc6434157980e055a12bcc0502ad07ce12b81f3072e3e320f9c1f31f29095e12b839f072e3e2a1cfc1f31f250b861708f4f073e3d12170c2e11eb10ece1d98f4d073e3d0a1d9c2e11ead0e3e1c78f4b073e3d021c7c2e11ea9095612a83a91dc9095609b8ef08497092c1d48ee28497) (q (ReplayFast.packedGroup 6 0x17e2017c3a7005e0e7225ece311c9a1b842568e75097a3a242638e9d09363acc27286950b12134a370ce4d0bf91b7e334884b10891b764de867e85b7365c1e983f105b51b6e3058ae48b1f34d43d58d36887b36546ae848e81e3163c078843c866b27f45df89fe828f394c72a81470669191e576864704e51b662f286aa868b2bb44b883448daf14b445b8a0682eb05d416f46d589e612bc52f46d389ae29bc57046a98d522e142a0446f95ce2a9c404846e8b2b36d43128db282b316540ac86d11a5505660ac8d428da334d469b8d23169a34821aace6b06aa39a2279c4f315d51b3e4378ade8d9b2b8442484348d9707040de8afe884b188c212444f840209f422746c99d123ca474e8f191d661a5432646c795de0cf420386ac8d8b343c2458ae11a7e35042d58d210761114622886b9833a2ba2356caef05921ab21fec3fd09b303b409144c38986136235bcae302a60c4a35ac8650cd2109a359ceaf1d620fbc748850481672b842e480b28b6f2a1c2db87390f21016e02d8ade8d63055434846858e222a1c4fe417782ee1a121aac35515dd0d1645082e4816702cc1a246af87d62bfa356c3e507b51aae571886f03711aa631486bb0d1d073601e8674838f071c0e681de8d2739741f98aea8d0b011c57444a79526116a251c4a7094636246c58d811aea2d546b94619801e00540cd82ab0aab101c1ce44e195be326430280a289b7150c2aa425584aa1382107c25509b506b60d6820e8347068c6a1459582b23512270c61909c1089e30c8f0a844b08942ca82271c751a0e1128e368cef089471a424b9d92092a33ac0d30d0913ce54384f315c519ae3358ade8c4b2164572460d8cea2b7a22ec0950d050d261a48692811b023422e44338cd210ca2e3c08d0ced164604a860c8aa7171c5724239909608e2216cb530b210d3e334885f0d7e106a0e5c5710395030657a87bf0f66154a048c7bd0c4a144a043c091010d00de0608036829f053c57342b1885a0d3c15883868d4f15cc19f834c8d430a7456c88ac891708b4245469f857204f4429868c8bf317e4573469b80da2bfa2a3c54706e11a661248afe8d2b3b1c12544d589aa0512349c11f02a61c2c3da867e8d0f0354100468581aa04722b5caef081a15ac1ed46838a5a1bcc4ec468195c2170c21a467f8dda110a33ecae704b604ec106467b941a22dc50046798b7e048a33bc089122622e422e467195ea15c41a64655916e1674091427d886e10e408e408b95ca195421740878116021c3da827c8937126c26d45e7840a088417885ab1a41016e02d85e715c5186e75781378c363b0c09b4395872a3a42331c68d170a1a3a2dbc7950b6d19863e287c3023d03c607881228a17181c56f445d8692226c22e42458a16091232fcaf508522db423d464b95c605cc32545738ae62bba32ecae1031a2c640c540c38c6a030a32dc7b70c7e15a232cc16502ce047232bc6f514de275a32acbb106d90b7616e8aea8ca7019c090465195ce35cc1f8864f9afa364a2c4c6190b110f4e6cc83d31ae635f2179caeb02fe2d7c17942af855e2b7a0edcd890c16362a0ebc1d703b62bfa326c6191e11192e273816a8c932d6c1c046478c52048a322c3d113a90e861d18b5f07410a7614e8ae8825b04ac09689d88c8721941e74633940e2e9c500462f909618b4344462b93b22e844ef45f580060ef409045f3808206122f7c18907a1079e2f781e715cd077657a81e504d1075669a8d3703aa077409043378d760cda2c5cadf08362e4c20f443595c21bd4537843480b7016c57545858cd61a321fbc13302450b9657682e508a9095e1fb85f30bea398c73a8e5d0b1505be12b8d2315c62b8468785ab02de34ac69f44d387ee161224ac3f70929126e2f984d2848b17d42f98244871f0fdc1c741378be604da116c2570935055e2ca822c800f095c2ca8157000e3922107c595041d122612b8157091236a2112c595044912ae2ca84aa8347095c0d1461f84ae05ba0a4c15704ae05220acc25702b1069e0ab859504ae069a280c15704ae1654280449184ae055c248448784ae055c243419582ae095c2ca81951cdd0f560ab825707a918760ab82570912368a110c25702ae0882102c25702ae08120fbc25702ae07da051c25702ae028a242c25702ae12146bf44a180161282103c2570b2a055c10344fb87ee13ea170c3f705c112661fb849887670fdc1d943a987ee0ea2270c5f509c1136e2fa84da849717cc12542558be63b3412a461b8bea3be230cc5f51df5185e336866f023d10ce425843280470614011818a8c2b0504105423f847a2cdc11f461395c213440c28041008e0a12308c3d31aba359a307ca6514d62c02306cadf012e178c19c460b9032205c091445f95ca1ecc4038150886721a43a68844877f267c219434595c2117c5d08344876f0edc1df8afe8c130b3c169811c878b0f14577460799621b0c657460598de19ac638460384b608f2300c15704ae081417882210822348a197c32d065e2bfa2ffc04109a2063a2fece3f15d6398473185fb87e6391c7138e308be30a6c24b82bb0be117e62338bb1079d053e43287c5029d17be3dc8ae4893f226c4eb400b84ae127c2fc8d210bee17bc00545f98346002a2fbc5ab1a1917d677989c51de9095e66983d119a9055e2fa81570ba2095a2facae115d2) (ReplayFast.packedGroup 6 0x11c1fa828515bd01760c78af5011212c425b84b315de03540378243047a094c02e825115ce0604095867504ea0b5c575418195c6022425b84b3047a098425784f315ca2a6c0c5862d0e722154217875d08ca1c42037caef0cd62bd425884af096a12cc0378249030201fc1a8871683032bbc3128ae50c5a1c7c0368ae909860f440c082890d5e0be2261caef15ca18b438f8ae915ea01d41a8847080df022457780d515ea12c425784b5096e12cc11e808300de04ac13a842909861474290855080df022425b84b3047a020c57784b1096a19ac5748af5095e01d4572806f0d5e0c042e8852106a211c22e8c4b30962197a1aec4970575063e57a8089096212bc25a84b7096613cc0f3818f02562b9431684bd15de19d4000835d15be10a423b851d0a4201fc26185510ba2090c11f45d184c2094c1288ae315ce1ed43db87110d6e047a2a8caef15d211c43578300898712cc25884b5096e130c575447195de01b423844bd87a208ec11b808300b218940c08249051201ae17c82fd00d61a6a144cae5097a2b9c0458a9a831f079c5748af5011212c425784b5096e12cc2798ae50c5a01d432f852115de15441a8873308ee2b9c03f8ab5176217fc5738aef0aa22ba43358adf00de1d84121823d04c2094c02e8ae30316063c38888550ba20a242338697090517fe11d8237054201643128adf07ea11ec142872705f901be3168ae900de01b4180871f07ea18942ff818b031e17442ad447b80da1802238c6af15fe01a41ed407595ea1474238807508f5180657786af15fe01a414144bd95ea1474299847a870722e434243558e7618146428adf1932181c1c1430986aa0c2425e44f5861213d22f3c73b0c0a179a0b8c355061205c212bc3550612095a2cac73b0c0a1802269c30909a5140e1aa8502800f1cec3028595000d1226302873b091113061aa84c085870d5416141498c0a05220d3c73b0c0a069a3bfc6050e760e0a248c6050e761242243c6050e76121a1eac60507a91876302873b0c390886302873b0441028e30280a285e31cec17844858e761814242400b8e76002c6ac8d70840f0d5439d86050b2a081a14dc30905350aee18482ba8ef70d5473947778e76355a3b6c73b1aa91d9e1aa8e748ec32bbc3578aff07fe0f6a39fc7270ec20612392cae90e7e0c0238fc30107ea2ba42a8872505f902260448aea89bf2ba442584190eda120a044c4af09622b943168af501120d0c25980c11096054425a84b709e6058426f8ae30e9a1c7c25884b30ece2bba38fcae7100a201c43187110b3a048c57784070e3e19ac422822f149211dc55a85be8baf0bec38789fc811302243bb8ae70bae2baa3bccaf50a3a14c423a45d795de12cc25884b5095e0584571874d09e6218c0dc8af506a2101c16b8ae50bae183416045d78f660a1c33a8adf025e17942eb811e8eef2bd425884b315de0d440ee477595c621a435bc5e50d6d1cfe1fa872487fb043c068408d8e0e283c37c408995ea12c425784b509662bac0b08ae30e9a2bbc1a88089116a1d9c57388630b3a2b94425862d01820ff2044c73f011202321fec3fd1535160e40285828ee718b44258ae90cd20cdc34884190edb1c9c3b5c3f505f11cfe25984b1096a12bc4e0816115c62bd407e8aef06a2101c39f822f050d1da63b2836d01de038c37c476795ea0d440ee476581ce03cc501455195d20fb42a841958e760d543028e3f032917c618484990be11d8e0628aee8c8b0f444ec8bc10c891d6e6ca8d5f091d1d5e537874314b117ce57486d314de17cc57047478e7618141ea82f10bee08823a2c48f0943124c0d6441580a614aa1e9c41503f50c261848f6d156a3dba184c30915cd071e39d8d57094107166c183d2829707140e3814a8e83202c10b8ae68e7f1ccc38b8ae70e7b14f455a868481a31f5420c8689016a03420b1c75102c62b8a236c42f01a211b2293c12b0a4d1cee6a581e71a991cde5738d751b02184239acaef018a0fb4150473395ea0d442a187168a1b394c2868e548e2f2bd438b84768e630c2c180472d89ae1cb2397c64d1e311cb6268872b941a277a394c4fd02ad1c9e2e8804715c11c9602386888e47283431543a5874a2ca41d347219b12084c6c5464f842e35746c58d670c9d1c7e1a18286840b181456f8c990c0e08120fbc1f70c0b181456f471d9ad235f421e42c58a860b1238dc6771c951c6641d8d9e8e2f2ddc1a6436986d20e9a38ac7bb0f7a047a389caef0ada1b1a0fbc1f70146181c64d470584e2252c4a985dc8e032a1c4da8a5c8dff2bbc1ed8b3707b1049e28c81268dfb189c1b646fb8ea6110a37cca03177228122accae710de156237bc68f0d1a198c023862503091abe1f086ae87ef0ef44c583f68dd706b46c98da68d93015c09044d98086080a1fcc3d1030907e61fc84d880670df40198384835b16540d641718b2a128c6c181711b2e12ac6d584bb03f20b0c33b84c71c96126c73084e51cea1b2426941578b2a055a374c59503f112a62ca84a88a0316540b843838b2a14020cac5950329077e576812103be0a641c146e58de60cda1fbc3f702411b4e3698ae88dc71b8c30588050a551b8e091860b100e14aa026c04d0096062a27acf11044e3c6427a84d3062e3ca211ac25b0469147e28f85230d95051629181448b132b9c43787110c6a)))) (q (q (ReplayFast.packedGroup 6 0x2a6c0a8808b047a2bd42b88aee847b2bbc1a88a9b15d22bac56f86690c5a212c20382c90d8e16e437f819d07f902265778aeb047a357457a8ae9059215c42038601190a07dc362876d1ace2b941f88e911e622b7c64c86071d7a022211ecaef1e223bfc18b8e291a1e187c0ac81c70eee35746b584a31b3e14042558e3f15d22bac1f984bb15ea0b242b884070c0232140fb86c50eda359c0e28dab0dd219dc7258e610ece13045728f5b07e23a445708f3115be326430385e7091a364c6d381ad1c62391c75e8256835307bc0f6820104fa1ea20c0c625011502267148d0f0c3e05640e387771ad6128c6cf8501095638fc5748aeb07e612ec0e28dab0dd219dc7258e610ece13047ad8af515c2179c2468d931b4e06b42d7877b1d163a7426785110d2a095427a813700ea17fc0ab84fd091e35cc2a181e50e2e0d041ac83571cf6196474281811d323abc7528ea70b520ef404483c103aa121c69081a909e2137434c823c8c7f1ed431f45ff9c522ba45758e3f07e617fa3d4c25d05151e9e18a82f08baf175c34440dd9a1e2b845718d230b561e6a056cae51536022c4e989d101ba298450380ad01fa047a191c0c506451e96723879e87733a9475383b907822bfa0d4cd2303523482329c441087e19d416043f79b561ba21e1c3c307ed009e01386528f4734fc3b6479d8f3a0be23d0ca5b1782295a3cfce5d0ef51e7618382f6832f065c29644b585ba1b4c25a8aee8f370ec41784799805600d41d0479795de0d442dc46798a2e19e436545b98b722bba3c9c55106110b7616e8aee8897018c22541d79d4a3a9c2e883c10772075a3c7ca5d175e2982224c709141e1bcc40284488f1b1b4c1b8478b85e235a23c4c6af0d651e1e56f8c990c0e12121c5c38b06111e0e178848e8f03101c575477f9d5e1dae7528ea70b520fda38fcf111dfe0c5c38f4761871e103c15d43f793220fda3aec62913220c823adc48f0e511d0672e877b1d091cee30c8674817b2b7c35d80bd084519562cd8654826334d469b81d5026212da25cce911b020b6c6d586e90cee35f46c984b91c96369c73081ad0ece38c42608e4704ad1cc66b48d730ca235f43ad471f9d223a2c2f84367874e0e8c15383668e17369c0d6470385e235a46be46fb85560e7235bcae9007e0cc417e4491990a2b7c64c8607092117c674e84cf0a22126c34a84e50c9a3c6479483a90be11ace3598ae885170aac14546b386022c6417f469b94d6183c15c8aa7140919e6298802e8cab169c33c458789ca19342c384d28c8f3c845088f2280eb3a1c74c86b300ea3aba31fc70f0cfd181637387030df5149e0f485268c030d441f680c507b9140e08f80918c7a02421c1c77f032a140c1f98e26829f2b9c55887110ab2053c2f287c3070517fe27f85028b772ac457186550d0916d63da87b7023d12d657483ed05f1113e0a1844e896722844f0439195ca2a6c1c844b19b121d046c5402d805a12cc57a84b50cd62bbc160840715d512be2e486bd0905110e45a85b485af096c573428d8e16110a016c02d15c20a3457a84b1095e12d42598aeb15de0d4420382d70d0e0b02257caef15ea12bc25a84b306a216ec1fa823715d516ee25984b10cbe2bd40168ae115ca18b4577835108ee150c573833f01161804388873909e617fc5758aef06a216ec2ad87590d9e11921c1c11f05f60e0a300cae309ce2baa2ffc4e715d509a61a882688beb0cdc24144258f8a10922f5cae5153603ae37a808a805b00b45774071824614b4075837080d70cc4038404795d2011c035446b9a4211ac57145d7816a1a320a6c62d153605322d7ce3f15d62ba471483f30b5d00b60168aea85430fd415045cb8e921c2c36e449f95ea14f42948481840211da016c4b5096600b457a84070581109631f842488d70f542e5406f8cd22b7a016c02d06a22bd2016c02d00de12c457a85f501aa11ac10082d715d511ae572862d153617ac573846b0d9e2b7c062866b096212cc23b85d715ce2a6c31684af096a13cc4da87110a2a120455a85bf08e60f3c09183370c761674144815314761f3c24f45f595c6139c57545eb896212cc0ee42a58c7a245415245d789ce2baa2e8c5a902420ef675283bd1d4d172e17885eb0bcd00264d480088aa33a9475385a90bea0b52290c8a10e55147624781d505e1146e04684c3868a191a25ec89b063d12de3cc879f02450b9644d82e485130a24574447d8bca047a037c06f0c5a2b9223dc3370b22178c187cb95084501be57a8ae5061e01bc57a81e7096212cc1a8847a80df0d444da84b1095e12d425984f315d601bc1fa830106161bfa037c1e708ee2b8c56f80c50cd6077457386cf0e222ad450285bf0b12283c29683370bc601bc347447b95ea14f423b430f89ce2baa156cd891b2502e619b868c816302c405c847c8513120c39382538ed61a32128c0010ce908de39883da831f14cc28d41818486094411e40899d4a0ee475340838bae047a02ec63b055901661218253047900ee3db85ca805b2bbc57a835100ba016425884af096a12dc5758af5005a0b5c100402d95d200ec016830f05f901d61668e7a80df02dc1fd405d95de12c457a805903da035433a827505ae2baa02cc4b30112017425b82370c4a2b9431684af096212d425e8075049208ec02c808306462ba423d82fd0602) (ReplayFast.packedGroup 6 0x53c56f403781de1be2003caf515de2ba457080df02ba15c40038247018a0c8c13d81ed03de0694304803704ed001e4da8aef0ae22ba457080df02ba0114279800704b6079416f823f00b22b7c06980d50cd62b9431282490c5a0224268827d0a4e19d43048275070e0a240c7817b0d7a02040ce83e5050a011c03f826b0ed209ca044cae115de037c0ae8571000e0b7c56f825b15ca079411f86250c5a3574335804509e62a6c0448d75034e2baa040cae90d66020437f420789e6295c17b82dd05f1069e7148d9f1a1e187c0ac81c70eee32140fb86c50eda35b42518501095601b46b481c51b561ba433b871d1b4e06b47188e4d095a1b843b384c1091e0c5c77f8ebd15de2ba457080df1e2201141f78f3109e2137410b84fd02ae0eb4349877b1d161324269849b1d66139434a864d1e323ca41d482e10536168c15d840f071e3c9478b8f05026e3abc2ff821081132b94558865b096a022c37c85bf13fa1bcc37689cb11720cdc08f8691014e0222003cae51c52367c687861f02b2071c3bb8c8503ee1b143b68d6d094614042558ae71ae6360416d8dab0dd219dc06f8ae915de01146ae8d670ca2369c0d68e311c9a12b4370876709820fc457085ab07de3cc456f8c990c0e0c0c69180070d261dec74584c915d62ba464c8e291b3e19446d381ad1c6232142d58d5d15ce0fc456f86071ae6001c0d386930ef6081a27acadf0c822ac42e684270bba14b437c8a070e1222dc19b4237868e0f9411b42119d0e084428444d39d3e084474242078c0e3af457383f1190a35cc2b88ae90b56367c1f98f5b1c5238fc2ff8e871d3e3acc34a825509ea04dc7578d5d040d12d63f887ef02a111b62be8aea88b3169c2dd444b8c6e115a187cadf066e0c3c19c43ff8ae207b42bf827507990ff624d83d99d661a541ebcf111dfe0c5c2c342f185e212321cbcd5d0c390d961a386ac86231afc19b86c10e0e0c4437c4341878a1bfc0ce858481bf037c57242f78da61b544da42a5954a183a06fc0df15bd038655888b913821a1206fcaf515c62bbc2b883510c5a2a6c15280df080e2baa06fc4f3008a26d40468aef15d22b841b28345066e0e5c17b89b501be038437c83d708aa11444e486ff05ba297217bc2f706e60abc4ab863d08a20d021ebc95112aa0cd21cbc94d15d6114416486fe86cb2ba43638aea86b322dc4508458854b13cc02289b5011a2a6c577862d15d22b845758407054a06741f2845109860bdc4ab894d12a2255435e8335055e1c341b942a58c5a0a941b289b502a60d641a04365863e171a1acc70d0cfd0d060a98373023e179418f870102ee1b4c3ce8aea863f0b7437f430395ce2ac4320886f0e2217e217bc5c701f20b7418f819d0dfd0b4e362876c849f397c3bd424d859216e211ec0d71b2508761f6830284332bbc19e83e507b108463638e7a808b2bd4577804515d62ba410885710592101c32942118ae20b241a88407078a035424f420b8bc6108a0f5c2f1000a193c0ea41e995d63a4412b850c810302042384181830e17bc0c041cb880e15fc160418d956a05c657a83510e2d056e06582ae81af0fc46ba40a59536153c0c683d113ad02260528a5c80eb15ec33a406d990a343c5708adf1932181c2f3404581122b9c57a854315de0d441098ae915de035c1f68ae100822bd41a8807501122b9c27989b502b615cc0b882dd05920b4c167878f03d61b4c17b806d008a03141eb41718e6a2ba20adc9b515d22bbc06b8ae1008201d457a808915ce13cc1ac874d03962b8a08bc15b0a4d011627989b505ba1e3c57a835115ce150c570808107fe13dc27c8397089601140f4803900860d342f9824d049e2bfc03d821d041503d6297837081af2ba403a8aef15ea0d441088573047a3af45628ac31c52343c30f8159038e1ddc6ae8d6b011232140fb86c50eda359c572862d10962b9c2a18f5b1d222bac71f840707e60b2436383db033a1a3434480b5042639ec572862d1e223cc477f89b515360c5c190813d021e045c06b81db08da048c38c86f302e20dc41b6836501ea183a108c07515de084427989b50f42297c36982190cd22b7a10ccae515362ba457582c90c5a212c57a82890592101c572862d10960d442b886ff0d8e2b7c0ce810f063e1af434480f908da029c38a4211811201d45778ae71c52343c30f8159038e1ddc6ae8d6b094632140fb86c50eda1cdc25484ab1aea1d3406e848f1ace35f421e8dad0dd219dc3a68ae315ea0d442a18f5b15d23cc45758e3f080e0fcc16484f109ba392c25d8e610ece130475e83410926084410c86af0dfd0d060d685af0ef6084c38f421795d20b241088219042e1e22109caf503ca15c438b407595ea2ba4577857100ea0d0457540759c52367c0448d0f0c3e05643bb8d5d1ad62b845738aef15ea07942b884e10d8a1db439b8dab0dd219dc39983171dfe326456f81c7094614042558f5b1aea3c445728e911e62321430385e70e3a123c6d381ad1c621b847268767095a13045748aeb0b5e0b243bd8e8b1d3a133c288820f09ca134c7948f190c9a092c03a85ff02ae13f46c48d8b0b3e085c10985510d663abc1f2850e878335d46c9843d0f4e076a10bcd891b16085c109825886b3297c25a87a0844f089c78c4341880e0b24300423d8cd22b7a044cae50c5a02244258af50f66)) (q (ReplayFast.packedGroup 6 0x16621c7ceff1e2238fc0f483d71c8e1a547198eb30e5216a41de851c858b38fc5758e33058a391c71383f30f3d0e1e19f865e86bf18b4425808a86b31234096434f842e19da114c33f085106be0d78228855b2bac71f83f3097107ae0f582ac81632b7c57180b10415053657287bb1096053218cc0a307610c46730823685f30d4417c427b95d20b241b283e504f50c2e0ae8602860f1ecc36f427195d609c217cc53d08ed0b8e5728d5d07e21d6a170c23d0be10b7e74f8eb2858b0eb41278e3f09fd07ae6ba8ae7078207ac21e42c18cda109215dc57115dd0a6e7908a111e450a2669a84b71a6d09e65778407058109c657a800709da2b8c022827115ca09e213dc30b0d6509e6577857108f213b45718adf06060d4413c427183ce07942ac8ade8397048c1388456824f2bbc5a981ca802307b4008812684ef270c3dd8604844b12a4112426b8a020892126c4a90955086e14d821a835f0a6c0d742418ece130211ec7671d1508de3b38e888347068c3bb415982b21dda10bcdad0dd108466a0876c840f2ad42a68ae6838f093457741ad89ae1cfa0d3c2c515e9069635a8ade833f026422e419385ba235a0c7c7b50b9500ee310803a82df1b4c36a4163869e2b7a0afc05b033d055e1cb8156829f178c20d41178e1e02d206dc30706160f32068cab108b102d657386410c85001e4da800715e902b674384c91d3e0ff2052c6f9140e2acc1ba407f9eb602d201bc61d02ad001e5728ae915d601fc57782c9000e15cc3cb400795d22bac03f8aef09e601140038037163e2b8402083ed0f3a1b4c16486b306162b7c3c7815f040e2b840b1809102f2091c07c80a5032615c406283ff048101fe003807f0cd22b7a03fcae509e6001c03f878f14d6299402285c70da62ba45758aef05922b8426f80ad158a04f437c8adf027a2a6c0a785d501ce25cc552845a815b295c0bc809115bd01fe03f8ae48113214442382b880ff001c03f866915bd01fe03f8ade8103036c379845280ff2b8401b8aeb15de0204573807f008a001c57482c909e602b45618ac50ae628d4044884b0c5a2ba41648125014e18bc2e28691033a265415c86bd0d761acc199830b00de0f6c379811706e1022604480f901a22a6c574813d0df2277c4f084d101c6053a068c419033a1acc185835107b502260488ae915d60b24570811f0e2a1bb430280d115d204f4044814e81a310640ce86b306160d441ed40ad800e011454d884b0c5a2ba41648ae109e60bdc26f814f141e1bcc37c80e706d902262688370810301fc5758aef008a001c57084f315be212c3d985710c7e18b457482c910ca21140448ac3158a020405381a5027a0d441a04081909618b4574862f0d22067409e86bd0d761acc37c83330e1201ba03fc007107e28e45708aeb15de3af402280071eb6212c3168ae9059238fc1f98e291a1e187c0ac81c70eee01fc0b7876d1ada128c64281f701ba35a40e284a9095612ec01b84dd09e23c441f784f31e620c5c54d8d5d0102212c5d78a9b077e1d543a9862d15621ecc32d808b015a054408f852101a2200c45c8995140e0c6415c800915bd02065738d75042e1c742478dad09261ba40d686771c6216bc370877b0ece3a2c26084c9034e22e43b480811d661a5412a84e509f60a6c0c782bb092e0ea47948f190c9a3bfc26884df029e2b7a0d3c17901222b7a0d2cab10cb60b8c503414f95d20b243b986bd0d76053c03783e506661aca040caeb15d215c4269407f95d22bac570807f0082001c3a68aef07da0b2410385730f2d01fe5728081008a171c574800715de2bac164829f0c2e01fa040c08115d5063e2d18f850af207ca040caef01022b9208bc35f022d022615b84f481030b74003807f0cd22b7a03fc045000e2ba457084f301121acc185807f0ae60d441ed407f89e60114003874d05ee15c4040807f15bd045e13a827d022d02260ce83e5011100de57a8aeb15d200dc0c78aef0ae60b243cb418f95d62b840038ae30e9a2ba417b803700821e741f68aee806f00dc57a41678e4a0bf2096c23d0e3902d674f8eb30d2a095439983d6811318bc20c80b5011103be4ca860e81032ba4164823680df09c42968359024500de003806f136a2b945778ae1006e059c0b28275000e08c42b88081008a001c5748ae309e62b7c2198ac3158a11b4575818f033a1064188814e81132a6c28d4037806e2b94040c00715c61d345748aef1076100c17b84f30ae201145758ae315be063c03fc08d029e1dca01bcae5006d011e56f809708f500de022800715de212c2b88ae30e9a13cc03f8ac3158a20cc56f8089177200dc0038ae3008e0794577804509e62b843a6807f15862b14419808915660a7c1158adf012203bc06a80d309e62b8c03f80010cea00044198ac515862a6c04685c71136020451a812d0df2113c4ef40ef823e1dd42f2837512d20a5a01bc03715d603bc2f2830f029e063e3638ae881df2b7c048818f01dd00de3b28707006e11fa0c7cae905921c143168a9b1136252422a83470541053e54d834481df2b8c08f829e81bf12240d6408995be169c0488ae3011222dc503808081130c3c2f280891172281c0404089823e0a7a040c84b0c5a2a6c0a8813d141a10bc0688483061e265405782b91026048a03fc43315bd011e022800715c62b9c3a688630b1a) (q (ReplayFast.packedGroup 6 0x4b457243f983aa1c2a09bceb1026d059e1e4816686d30484018c03106d10f760dd8135036900d601a812087a70f4437a818a87832b9c43285f8848f18941238688851b1ed4146433195c60574198438f8d962b821b4caed006a19241b4421d845a2b8c6918d2b04390dfe6b387371b060b6a075cae510aa03aa1b4c03500620dfa1b1c36306d10e0e335828686c3101c159c2b3005d07560fb822d1a561e8c6b48485025a2b920e7cadf0baa069206bc48701ad00de6ba8036839334d469b81d515c2104457181cf039108d633a81e104690c8e1a38af484df132c2f640bf817e0b6457740bf817e2bd2060c259011e1e6410440bf817e10c42738aef0ada05cc25f84c515d102fe56f8aef15ea2b9437a88490ada03044e28445088e09bc57480bf0c5a0e44537832281832bd41a88ae5109203043168390864719a454d86f513ae0c8c44d82bb0b861c521afc8a10e450bde19582f686b329bc4da832286ab0b0c263434185ea0f6a05fc40706a202fa198c6cb03690c8e3788a0f06e109b613681f485ef0a9c19342f39136195a151c52d13ba148415142c581e2277215dc84f0be90ab620f8b9d083907260e4812084e3398411b8e3f1dfe0b8c7238e851d3e133c24d80ac817f02fc1f683dc84af098c281421d82fa086e2fb87a2832f2824505819683eb14e41e941e980b610820a0cae70a7e050410141c795ce14fc30a4161899605820bec48b0f4605f410841b990ca07d2074c04f06620bca068cd5d1ace0d6457240bb95361bb4316884b0fb501661af8ae48083281c5d48a02800f0344279805901762b9c02081b901d2001c489891502f22bac27682f7038e06a208bcae71562045a003c00709da2baa074c04109e603a436980590f1e26d20dcc0e900822bd402c804515d606e45738ae115be2ba457287b305ba0d0c36984d1136a2a6c2908aef0f2e101c425862d07820cdc1a041b981d2010436984f300b21e3c4da41a9956226d456f886509ea256404189fd140e02ac0d441479c9612b41618e310612391c2d4814704ad036e414882514ad010602c8ae715ca1ecc0208a9b07822bbc57a81b906862bac2038ae905920f140f483db012e0fd406d41e98ee62b7a0e3cae7156219bc30b8839105e020c387895f079d010657a81b906862b84575804115d106e605d800709da2baa074c0bb09ce2baa056c3171dfe3c4412b83d71d221a541f78eb280b302ec02c84ed15d5016602c8eff15de2bd4003836115c202ec2d58d0f09c2122c3d18ae71ae6187c0ac8d6d1b020b6c00584a31b3e0fdc11285711d7a05745728d5d07e2359c328870b0d062bac71f84e71c963cc456f8c99095a17f412081b907de0c0c7ad8d2301ba086c7198e4701d232141aa8607049e0e0c11e80ac837317f47988aeb1dfe2bbc1b085711d7a367c5708e9101d201b410d82c5047a3a74267851109361a547ad83d683531c24506830e81d32bbc2b883230afe16e202ccae915c202ec57a8aef000e0d8457584dd09e22bbc164857102ba101c13c86ff01aa034c074827d00b216f435740e18e520fc45724007805a001a068c2bb15e903260dd865c817702ec577857115e902ee0648ae701761ecc57240bb84e21094064802d15ce2b8c0f38f3101762a2c6908ae50f6a3d6c0688ae715ca0fc46b98d0f0c3e05646ae8d6b1b02365c00584a51b3e0fdc1128f5b15c2079c5778ebd01762a2c3888f111a561d440a9832301c2040c642818d03ee3bfc1d883170422359c328870b0d0638fc72584ad0bfa09040f48e471c66086c03640d195ce2b8c36781b915ca0fc46b98d0f0c3e05646ae8d6b1b02365c00584a51b3e0fdc1128f310e2234846958317136a2ba471484e1076208446b381a91562034431c85f883533af45778ae315ce1c447888d7315be0ab42f28eff023e0634081419d8db22b8a064caef15ea15c45748aef01922b8c3a68ae704e2218c3c08af5068616741e28aeb038e0b241ed819d01b718344da8ae115ca2a6c425862d0c5e08c411181f901161c9c450872d07f1032657a80c90ae22bba064cae904e22bd406d8ae3084a2a2c0168f3115c62b9c064886f15bd03261a18d2115ce26d40648ab11eb62bac0e3821c81d307b40f7827f035103265718ae70e22166c1e780c908e5036e5718425151609c46908ae10ea22bd41a1802d1e621d3c3a482631eb62ba456f80e901b608760368d0f0c3e34ac64c80a3076208445738d7302b235b46c082db0016128c6cf83f7044a2bbc2b88e911d7a2b845728d5d07e2359c328870b0d06086c71986e11c9a12b41208aeb05921b1c13c8e7b01aa08dc74e84cf043a3bfc18b849b071d08762b881a90319036e573886f0e22040c06d40e995de15c4216832281b716cc1e740c9819203a2020caef0592010406d821c887b2bbc17c843d04f110961388af515de2bac1a18ae9059215c413c80d301aa1464212443d888219d2212c53d08ee127c0f781ed04fd103e2b8853d02e21a1c09342e395d638fc1f987a4839718a40e540e9940a16fc0748122843735cc1718ae683e7086c0f943c187822b9206bc4a101ae037a201c17b12a20e9a138c02d04e1011e04a804684973a142888e99041e0f5c3bf824a87ff211c34643fd954a129a1e6c6831c950f06316884b01d90efe57188630e9617940dc43978a92) (ReplayFast.packedGroup 6 0x17543388a83080a081c3c786f9105a1d543a18a0701f2047c570863d0ad22bac4ac81d503d20b5a052ca930de620541bc4009955621b4542800880d3081c50340678a5a2bb457789c515ea1cac4ee8111068e2ba414e83d115c20f9432e83db0d6606ec03480270812147a001caef15be034c06a89c501be08c4117822315862b1457a851900ce06c451f8003027a0da45768347014a22dc5038207154a1a9c2ea872b13ba0444574810d07a22b841b58138814b04f41b486f90d821af419b86f301ca27744ed8a9301f2175409c827b0d421274488400380ce06c45778ac5158620cc56f80c51096271406f860d0006004420c8483132a029c17e80f90176047a001c067036228fc57780d301aa2bd428c883310822b7c0a0884b138a08cc118822f04561834576834700060f94574400387b6029415b805f0aba109c27a841b0cea026c31e8ae700b602ac09780430092047c10682070a0e2ba445c80310532281c2968003008e038c05940a595de2bb41a380d301aa146456f80c50282212c4e28233045e08ac30683db056e157421384f50836026c31e8ae7015601d4101820d0a0e0df42278155015e14b40a880a5116e182a1b5c40b0cb90da654d85210dca0dc217eca9b0a4218b456f89df0ac60ae418780af0a5a204c22540e38826048203ac14300861b7403a406795de034c06a8af50a322b14561883315be03140a0884b138a08cc118822f045618341118a2d0da629bc5708ae900ce2994516813d0baa1be45498aa50bd222dc071833680cf0f2c576834707ca0f6c15b842709ea026c148836b05fa00d612985db00ce05541be850704060824026803485232bb41a38231045e08ac1118291053219d401e80430092008c0c5820d0a0e015c1b443cb95d20314118860d0446137c241805f039a06b20d8caef01a6035457a8519158a2b0c419884115be05044e280df046608c4115878f0e0213cc5418aeb15d2108c06980d515ea14645628ac310662b7c0a089c501be08bc115860d01362e54320863d086e2bac5718af510822b7c062884b138a08c4115860d00b61a5c235816b036208741e5840d0802010c33a800100be047c34080a10906113c28f8aec886f106c09e85d515262a944ee86f3061e19ec4bd8143086d108e21186bb0d7a04f42ea8a93154a27744ef86f50de60a7457081230a4219ec576814307ca0c1c0b5830d0d6510de22d881b0419108e118822b0c1a109c21182b7072b016c235421d8cfe0a7c10e414195de2ba41648aea80531464014814081bf037c57a8437087219d4577439395ca1c741608d748337101c1ed819b072a0e4c02444c5809219d223ccaeb059211e200ec063003a04721f1c72107c6076a20ac74d150e295a06fcaef15d2037c1648aea81bf037c5768233045e2bd4292865e879304d420a4051898a139c25f404b80a2012c25a42fd86020fd417e42538912094a17ecae905fa1c9c1e4868a809f2b8c0df804e89b31b1c57440df81be2b7a225c6bb12ea112a06fc23301be2bbc117873281bf2b9c3b18af501be08cc5778ae5109618b41a88231045e088c26c812b15d2197c19f808b09ba0fd40e483da89b32bd457780d301aa136226ec2850ebe184a26ccae905262baa0e4c40715d505f637b8ae881bf08bc1198ae1109e1364577839115ca1ecc3998ae681a3032c6ae848f03ee05f40688ae50942037c25881db000a072226cc62d15c9135e20383da88f70bbc0c240e79a462b8c64286070e8d038e07180e687d334dc69a8d891b1612c440c83e881cf039c1bc429384fa047412e828b85260a2a233c2bd08f6119a260c40715d512e64da8656896b2b8c0da8b1f036d12ae2b381f486772a6c4048989144a116a162cae10dea29bc088833b058912a657382070e2217e2253c207057d12965728d5d15ce35cc1f8874488bf2b94313845e84eb111c13a449795de0b6413c41118dea29bc08840bf817e058457042d795c6050c38482d702d5124e103853d0669122634884258e4e2ba21fcc40903f5072e2a1836681b307dc21240cb8b2a179c570409d81b2032c2334093813a024c04c81ca835304040d441a3834634d40ac861f1a1e34345a58d3686672bac5748333121909ee5758ae90666243a05dc7bb017508865e0869a81af035c57241d584f62bba06fc0df044207521eec22107f10d961ee8ae285ef0bdc57541b983722b7a0b0c2cb02c103a60748aea85f30be457a430786ca2bba160c865060d0afe57a82bf08ed0ab61568ade812324541604011922a0242006c00d002106ae0d58ea4885b10b4019417d82fa0b4a00bc019002e07221bbc73906ed0986130886504050ffe35f83fe80430c9c010831c8307060c570447f866604e2024c04909b111ee0f3820708ed11ae18e816b00c2010c33a442588d6109223cc25908d911ce0da801f0d9111b65758281163e0c9a22eca6f05450a961528a0688b30cdc22c43df87ce0f7c36541ab9d4e16a40d5445992b2257c20f4457813a025c54386d6886b189c348434b95be1794339834a809f013c0d8438595c2215421a401f836a007c0b5421d828605aa019c21d05a5009e01980270709114e57a835104250c9657582b7064a2c7c140444f89061a44345815507ea0df2216c7a308220b4a212cd2115c62b8468684110f3510761038476825b))))) (q (q (q (ReplayFast.packedGroup 6 0xfd419183da827308bc119800315ea150c15f41358e222b8c03f89b5140d04964da867a821b2bbc203830680eb120c050807481cb2b7c19b830f0142120a071c7b315c9029e0538ade81671c24056ca0f136a2802053c0a715ce1904558870907822b92053caef15ea000c119822f04d1029602d81430efa192a001c00315c9020656f886509e901de021816a80df18a4225406780860072023c2c907b500a61648ae8804f13cc543801e80472b7c36089a7084d000e4e280df046608bc3068003107620ac41b87b315ea2b9c6ba80671e62020400180770e2a000457a8023088219d45774023800620ec0338adf00123264051822d02b2002c01480df138a20dc03b87151c522ba400080270b563cc43d98d7515ce208c4158233046208bc115860d04462bbc0628675190a00f4021860702921e8c6b684a30e6e09345758e3f07e612ec03f8a5f0da629bc53581ad0316008c687806d037606ac38e82170cee392c0378e310022348c023877d0df214b409e843481032b8c69081a315d638fc0058081088210fc33a8aee81032a1c5748e2914be02341f98aef14de0314687806d190a2b7c64c861f040a181c0238d2b04220c146b6871d09461cdc10b824d0cee12ec725806f01a238c2037caeb07e639841208e3f1d7a2bbc7ad8eff05c6391c11e806e80ff016c279878502d500a606f8067138a000c41b883b00ee1c5457487b315ea20ac119822f0456183457780d500522b7c03a86bb0d7a1afc3608009117214b403f808115d628bc2e386c715d9020652c80f913be2e8c4ed407f854a297a03bc0270b56019c79880030f662b9c57a8837105620ec4e2822f0456183409280290102000c033882b1076271406f860d150a2a0c03b86f514de1d5c0558adf00ea1aec35e852d00fe277203bc067045608bc00187b315ea04940148a8715ce009c11884f306ca2bac02781ab1a46068c2d58f31106e20ec687861f1a561e8c6b6873700ed020652b8a5f015629bc5358aef1a1e031430f8c8515be326403a81590c0e1aec35e86bf0d8208140048149032e183c10886f915262a946b68a070e6e22dc0918707102a348c22d807712fe3a9203fca971526175203bc1a30016343c30f8d2b0f4635b42518e3f15d63d6c06f8eff046608bc5778ebd018a32140368adf19320e4c303821715d238a400882250cee0fcc7188e4b09760b8c72386e1047a0904037c4c909a6126c03f80ad0b41019e57a8447088a19d457740318dea1dba013caf5004e111c222867515dd009e06f8ae10dea000c57a8837107627143ab86cd14de0b740538a5f0e2a03e456f865713b62a6c5078a0d150e0cdc037402595be22dc22c40119aba035a001caef01aa034c001832915e9000e5778adf01a603540a0884b01be08cc118822f04561834111800308662bd428c80670022009c3698a6f006a1884012803104a205e2012c23301be000c57a8aef04461834115822f0462050456f80d301aa1464033801115da0d1c0138ae907ca0f6c3698a6f05820e6401240758ac22b7a02fc95f12b2109a01ac0c504621834111848904a6061402f81cc804b2bb457483e5068e03144258231045e08ac306822305220c040128034804f037c0018af515de088c306822b045e08c4119814115be10cc06980d50a32019c0088aed068e2ba41f283db056e01bc013882d00ea05e2013c14100062bbc56f843301be2bd4111860d045608bc1188233018a034c06a851900ce00440378aed068e2ba41f283db056e212c4e282c114b2297c57584f3075615ac01382ad00b602ac10e8193023e236c310839b0d2202bc0af40758c7a109a013caeb15ce2bb457483e5068e2b8c56f80c50282212c1198231045e08ac3068223013618f40138ae7025e010c024811f0a0e14cc03b8680804f19d402f8061010201d43408135004e1acc18681b281032ba40b58203061a141c04082fe804f2bb40c8817f0a3e009a040c727089d01de26a833080df08cc5778aed068e2ba41f283db056e031464281f7045a05640058c9915be181c0a4842d1ada128c0738d69038a38a41268e7d01a6035428c8ae31e623af44e280df1dfe08c4117822b0c1a088c0008675008600c4160839314be2bac71f821709e6066c25a83f3097619dc00f816b0586392c02d8e61083e08dc04d8e9d0cfa133c02b849b03563d6c1ec4031808600f45778aed068e2ba41f283db056e2b8c56f882d0e86109c20d8ae10cba026c320805b037a19f40248ae702d601dc283853b09aa00c4238851705321aca008cadf01be002406281411096271430680110832120c4cf899500d201bc15c885f0dbe0bf444d817880df2a6c008837113be1bb444d825702f2029c52c40698da629bc1e58ae080cf002421989c50d761af435f86c100ce14b454d836914d6299430783af154a116c4048815066e01bc133867b06660204226891080cf2bb436086bf0d7a1aec2198aef10962714296800900ce1b4c537860f15c22ba409f8aa507ca2bd41918145014a0cdc45b867b140e2bac0a184f3075615ac198406780121af435d852d08662b8c4e28069152e277403386e480d31af435d852d15da10cc5718aef138a02cc35e86bb0a5a2bb457789c5116e019c19f8a9315ea17541a38a8300d219c2059c33704ee1bcc4ee89db15ea0cfc549829d068e) (ReplayFast.packedGroup 6 0x2bd406a8519140e283c5068337066a050c306822b045e000c0398ae306520d4411882230ce2024402d81b702d6006404d86a306ea080c0e4812507462bac05784f10e7600f405580b515d90066306822f018a283c5068337012227141158223034a109c2958203105a20ac40f8833005602943d0816f15c22ba416e80350a2e006424186290101031e0a583e707b502d6291814a81570cdc24182bb104a20a406d800702de0c7c23d8ae8810302bc2964073950e1a14319833515ce283c5068543066e0dd4157406d95ea015c4e280031d22037c119822f0456183457780d501a6031428c83290156130454388690b2204945738c8503ee3264303822d029210b40ac8d6d0e6e002c2518af506a2081c3388f5b1c52093406780ed1c5232140fb8c990c0e08b40a4842d02b235b454388690b22049439b8d75040e01cc08c8aad1aea01b2039c06d10522b0c2a08073140602043be80d90e3a0d3c0768e291e6202d44148ac310d216445438ebd067e15040398a0315d21c1c0918aeb06be1b1c6878e7b01d102d620a82dd0dfe0fd4543874d14be29ac43480b507fe1afc06682af00e6039205ac41505ba1bfc1fa874d15d2031c5438a5f14d6029468788691e220cfc05a80e300e60ae44e480cd130a0dba067caed02722baa055caef018a32140fb822d02b2002c64c8607029210b46b684a301aa2bd402b80d306521464788800306a23d6c74880df0466348c0738d69038a04f4416882b103e20cc4328393042e08940558e290cee04fc57480c7016a35d40628c851932183457582c90dfe2b941fa862d0bae0e44067413f95da031c574413d95de04f42038aea827b2bbc02b8af5045e0d441038671067e271406f8ae900c204f453789dd0dea2b9209ec23315d204f43638aea827b015c5778af506a203540698329045e081c338851915d238a47988f5b00d62baa09cc6c715d104962e681178a5a0102076c3f515d20f6c1648aea80db32140fb8c990c0e08b40a4842d02b235b46c08611067e38a44348591150e1d3475e8f31082a029452f82dd15d2343c03686ff018e1c741fa8e7b042e19dc0748a0f141a14b44e48337019a056c1b740e990d2164478883171dfe280c071870705aa0c22072c3751405038e43485911932280c040877d0ee2348469b80a6819f343c06840c78d8e2baa05ace7b1d7a3cc418b8eff1c5238c43708e4d095a0b0c17182e08157101c57540a9880e2baa035ce7b15da031464281f7045a056464c8607029210b46b680e71ad207146918d0f15c62b842d58485025a085c33b805700c2002c251824d1d7a3c4406f831700063a4477f82330c1a0b2437f83f507c20fac05486bd0d8602ac04d81e9014e0c242d483bd0ed6145c01f806a81572b844e28003046608c4115822307461cec03c803d0092197402086cb09e607ea054caed018a183420c8ae4814f181c6428d5d01ad018657180c5000608cc118822b0c1a283c5068339066e016c213809b073a0e8c03080790cea010c024816b036e17342968aeb015e0b2436384f10dfe2bb41f083eb05760e3a052ca6f05290286001822f0c1a024420f804301361cea049caeb046208ac30680d3080e078c1ca858a80cf2b8c00f806701d1024656f841b083e026c13040898c321312040c71115ce031c210852d06ea081c319405780ae2b8c5438233045e2bd403a835115dd01d657a81dd08ee2b9c388849280af015c577407395be14b40cb814e80af015c574405f86a22bd202bc05706a22bd202bcaeb00be08bc11982c900ae101c118822307b60fac1f0838715c22bd432f81dd08ee01cc57385390d9619741e8805880bf2bac119840715da0cf4356405795be0314575840701be08cc117860d15d2006c576833d0d59006e16489b5109e29bc2038387095e0a8c17a86ff06a22bd200cc00500360064576833d07ca0a640ef83c715ca055419f884b01da10bc19b83d10912060a029c26915e9009600883088047014c02b818a8007008c0018233045e2bbc573826915e9008e577808915da029c0018233045e18340628adf01221904012805f00ea0cdc0d28387004602040a68aec8103047c4a682e480472b7c3208337034a26a443280230152177c07280ab024620a442388510126203c5808a8314ca26d45314075870e0d1202fcadf10ca0c3c1c38344804b038c56f822f0466000c0448aed122e11dc20e80a101be08a44898865018a0244053823104561834111817915d600941198003045e0be2012c025136a2b7c22b8685066e017a012cae3004a016c32589b512262b7c432809100fe02040d489590d3a036c03a8082804b26d4489830f004a04944508521141a0d7c38786d3140e1914570811f030a28bc0bb40a1828607fc05a4089845e08cc001808905f22bba044c9b5011204e411782330006129c07182310456183456f80b50ab2050c57180a1116e010403f81b915d60adc09e40a181c604e45778adf0ab22b8c11782330006129c05a814310ca19042348117018a022405382310456183419b830f15d60694052807f026a256445c813f015602842ef80db0246033c348413f823e196c572413d95ea0c1c5744089827208bc1198003094e038c053860d141a2b7c4328641016a27a457780c515d60cdc187802309ea101c4d480290112117c09180af0d16)) (q (ReplayFast.packedGroup 6 0x8c43068223018a32140738d69038a09340108ae11a1e16ac3c3812d042e19dc75e8ae315c216ac6878adf0c0e326427989b51e623d6c18b8d231d223bfc012882d106621b442f8a5f14d62994008838a804b2bd42a1817b004a1774575809b0aa900965718ae10b56343c56f8607193226d47988f5b062e348c7488eff006a2b7c3038c9901320b5401240358a5a00d40088308806b2b842d483bd0ed6145c01f865d030e0f443c6402195be26d44278a6f095e1e3c15182dd01520d0200fce291a46068c0058aed1932028c0198d6d09462b7c73d80df1e6200ac7888f5b062e000c7488eff046618345738d731b020b6c1268aef018a039c39882170cee007c4278359095e0b5475e84a50611007e7148ae715da326405180331a46068c6b68d731b020b6c56f8223046208cc06f80031d223d6c0158f11003a39ec57780c501ce1cc410b86770016128c12689b51e620c5c5718eff15c2001c14e8ae5094a2a6c0cf80591d7a0f44184865d0376154200ec02b1eb608cc00f801d15dd007e0ee801f1cf62bb46b98ae71e62348c0d1800b000a05ec0018e9101be3bfc119860d15be3264051803315d638fc6b684a31b020b6c5748e2907e6093425d82c300420314577402181ce1cc410b86771c96398411b8e9d099e2bbc20382c9063a008402d84a50b1638c435e82e30495007e5748aeb04661b1a00ec003003e2bb41668e7d1e6200ac7888f5b01be0c5c69181a300163a4477f8233045e03146428adf193207dc07380331ad235b40e284a3006a034c00f8aed15ea2b8c002817b000608cc118822b0a0e148c1fc801d080e2baa00ec3a706c6052c0da8043003a1bfa01ac1a70e62085c1128aeb1d7a1b1c7138677094a0c2200fc01f15d208cc3638aea803f00ac7ad8af5046608bc73d8057136a00ac7ad8af5000a141c00f89e715de2b7c5748035014a20cc0548060806b348c0d1800b1e222bbc0628c8503ee00cc6b684a301be283c002810b071a2b8c64c87471ad2071457085ab1a1e1e1c0968217044a3cc418b80031d223bfc119823104562ba471486771d7a00d456f88650392018201acae706ca00443c9401f95de007c05d8ae4803f0cfc06f8e291a46068c00580c5190a07dc0198d6d09462b7c64c80e71ad2071412682330456000c7ad802b1e22007c01a80630002004c5748f31062e2b8c7488eff046218340268ae11a1e16ac3c3812d042e19dc5728ebd00d21af4033876b014e0c22034c0df136a2b7c062833f15c6212c7148d23034632140fb80331ada32640738d69038a18340268ae10b56343c3c3812d042e19dc00584a3049a181c0158f11083201a44ef892f1d4e326457185ab018a32147148f311eb6037c18b8d2300063a4477f82331d7a0c246ae80d680af0d342a18aef1ae62b9c73d80c5190a2b7c64c81f701ce00cc3988d230346002c0628c8503ee00cc6b684a315be32640738d69038a085c11280d301be3cc4788831715c6000c7488eff046608c41158ae91c5219dc02b809506b216c45708d0f0b56019c248876b09423af418440579a46068c0628c8503ee00cc6b68adf1932039c6b481c5042e38a433b800b09460894798800500063a4406f8eff0466015c04b810705aa38fc72a8e4b097639841618237098e3a74759820f07ae3af434a40578c1a2b7c432823104560cdc19c809300b601da026cadf136a213c315835906be12bc15d83370246170c31486a9023e249431885131056109a00fcaf50a0e0cfc06f89b5046208bc115860d008605ac02d8aef15be024400f86bb0d7a117200fcae315c216ac6918d0f0c3e34ac3d180c5190a00ac7888adf1932028c06e8d690f0e04b406f8e291a46068c5718ae10b56343c30f8d2b0f4635b405180dd1ad2071410b86770016128c1268003046208ac00f81b50376174406282331e623d6c18b8e911dfe3af40538308806b19d4577402b95ea08cc1178027088210fc33a8aee804f0be45774023800608ac044401980460134295400595be2bbc0368af500ae2714118822f0456183406a80d30a3201cc00c84f315d6101c01a8005004e050c02180ad003a0cdc235805b0141009e002822f15ea000c1a8803500322bac203860d0456015c4e2806d01a6035428c807315c608c403f802701420cdc09980b315ce14ac101836700562ba41c48478800b00d400c84f30c1a08ac1178057138a2bd403680d301aa14640398231000a2834500814300d621941308ae70a56023c239406b8456006427982310c1a08bc06f800300ae271457a806d01a6035428c8073141a28040a181b515c601fc5758351006a19c419f8ae9059238a4255840706523cc47ad82330842026c1d080c715da0d7c0354035803208ac57a8aeb150a183411780df00ae271403680d301aa146403982330462150c57380b3006a28345008143026a058c2c586c101062b9419d808081072bb43638ae88103183c1b4403590ca13cc57182310456183419b83390126010c03f40198c1a08ac1178057138a2bd403680d301aa1464062807315c60ca41a882330462088c5038335141e28340a183370032141c29885390a862b9c4328125034a162c31d81c915d602bc2ef805b005212d4041816b000219d401e80ab15da031c01a83f507be105a01ac31f0702036c3584019818a01b402b89c501a6) (q (ReplayFast.packedGroup 6 0x37c56f80c5000a0adc0018231045e088c11582330c1a2bd4029835100ea05ec0148aed15d20b2400d83db064a0b9c003402984662bd40868ae8804708cc01186c715d1008e5748e3f04662bbc0018d230346002c0628c8503ee00cc6b684a319322b7c0738d69038a006411780530e62085c112822b15c63d6c06f8aed1cf6018475e83171e223bfc74882310446183405f801b1e6238a40178677094a051a010c0d9091d00660108ae30e9a2b7c00c803d0c1a08cc00280df00c227140108ae3150e2bbc0628af501aa034c1948adf056e0d4401483db10d21d3400c871108ca1aac34e802315c206742cd83f50462088c41d88290d161a3402186d315d21b1c17a8727035a2bb4296802b07a2188c02084b7116a0e5a021c005105200845718061150e2bbc56f88690e9a0adc1198af506a2037c01483db138a08bc3068ae915c61c44232859b15de0d4436382f515da195403882070d4e019a01ec2c115c9008e1fa8aef109e29bc05282b502362b0c57487590d8e0bd42a38aec8033001415b823315ea2bbc1a8802907b62b7c4e2822f15ce150c1a6833f003229bc01e8ae8803300845718a8715de2b7c434874d0c1a2bd457385430046026c0588233045e0d441a6833f000a0adc06f80d501a60ca401483db07ea181c06289c50462088c1158043026600643698a5f00ce20a4091855715c9010e0108d2103462bbc0628c8503ee08b464c8149085a35b406c8d69038a35d438e821700c2037c56f823315ea000c06a80d306522b9c2a18e290cee2b8c54388690e9a1834011809b0162002c25182251e22343c7988c851d7a3d6c18b8eff1d222ba43638e3f1cf603440a3402195be00840628aee805f2b8402580c8804308cc57486c71c52010c687861f02b2002c64281f705a635b42518aed005e03746b481c5049a348c73d860700c63cc41198ae115d20fcc2d58f5b00c2037c75e8c990f0e04b410b867700b20b0c71f8e4b1aba0084138402f84662ba401789c500c2037c00282b70c1a1c44543874d008e0fd457287b310962a6c316841905820ffc2eb81f9022a046c110806680c72bd422284470cea2bba021cae90086001415b8233008f2bbc02f8046808708cc4e28a6f0d8e2b7c576803d15362b9201ec0df0466183457786c7018a0fd457686a9109e01aa017caf5138a037c00282b7045e08cc3068ae70a862b7c57780c506a20d3419f802907b600bc4278a6f15d21b1c17a806b15d900be5748ae1046608bc57a8ae70a862bbc1a8834d000a0adc01483db00fa08ac031823104460f8401e80030466001415b8af515de0d4401483db07c22b841178ae70a860d3403e822b00c608c4111806900f21b2c32e8065005d00f633a8043007a14ac32e807b0d9501ae25782a280cb0f24573406389e207d2017c2b705560194031802f04b20c92034c2ab00ca0e92033c52115da1362030c06100cd005600a800f15ea10fc12f4067845e08cc57a806708820be457740678cea2bba030c061087e2bd2030caef046608bc17c405b813e026425b81c315c501662568e3f1c95015e08e825d0df501360fb83b0809307ac385403f9a561e8a015c5ef15ca2a6c02c402783ca0c2a012c56504d9008606b8e30803f1bcc07988151022183c4ee40119b02365a002c00500222bd4306801f15be21a435d85cd055e026c0618aeb00462bba00fc005002208cc117860d15de014c56f8ae710d21732002c011046608bc3068adf10d216440138ae9138a00443068adf10d2164400f8af5000a000c06f8233046208bc1158223005611040108adf10d21644296812f15ea05ec3888025040e2a9c556803f10762b0c57783510d4e012453289df020a154c0914049839e026c154839c807f2a1c56f88690e9a105452f80fd14d629940e785d50c7611f420d402195ce150c024854500b62bac57a8ae702f62bbc1a884c105921bfc010402b807e00ac4e28adf002218344348591003e1d3457a800502f6000c0328063087e2a1c2968711004a081c5538aad009a2bbc561822f04660d3419f80110c1a2b7c434859101be14b4543800502f6000c57584070e761ab404d8aed052e073c02d8a6505021484038847e809b297c5358a65039e026c1ce8aeb080e2bba01fc67515dd009e013852d15de00d657a805306a22b9c23b8711040e0092015c9c50022183456f88690b222bd4002817b0006037c1198231045e08ac1118ae7005601940318aef15d6101c26d86ff00b60082015c67515dd008614082e90041007e57a801f088a111c33a8aee80432bd42a1834d067e2ba406081330032048c1af8ae70a5a2bb40d38ae5067e0a7c31580f7020a1a8409188af00420e7c08f81a10695007e57a8011046608bc306801f15de014c1a88adf15ce11dc43487110b9a081c2c8852d004b26d45438a0480430214572884b0e2a1884379842e803f08bc1198026800f2b841a88aeb080e1b1c1648aed08da0f6c00382e905d60cac19683eb095619e40c3401d880e0bda008caf515c600140bd82330462004400e8aef01aa034c1948aeb09ce0b6420384bf07b60c9c1748ae8803b2bd41a88aee80232bd4008835115dd0046008823315d21b1c575401195d22bbc57682330006007c06f854b1c52348c0d1800b1932028c0198d6d09462b7c73d801d09e600ac7888ae3000a) (ReplayFast.packedGroup 6 0x3214035806d00e6181c037800b1b3e0fdc1128eff1d223c44576862d1cf611442e7810f1c5201e403b8c8500d601b4039860700de002c1fb822500f20c541ee809d01b6126c01f87411c7e16b203bc13f013204e416a83a7054e04c41ee807701410376642806b00da01cc3038c9900de002c1fb822500f20d5424d84e501ae06bc06381350e5e1a542cb83111c7e1c6a024cc8500d601b40398c9900de002c1fb82251dfe3c445438aed0c5a39ec714807901ba027c45082d506de042408b804902850376642806b00da01cc037800b07ee08945768e2900f20c5c77f8e7b0512048c1ee819f013a248c06d8ea701b9050e03b80a082833484642806b00da01cc303806f00160fdc1128a871cf60c5435e85e307ba00647148059013a02dc06d849b007e1d0405281571aea1c4443783fa827f2a1c09180cf0a5a1c1c3698a030d6e0f0c201413d95d219ac5778351078a101c575412f880e2ba416484d106a209e437f867507ea04ac0be412d95de07945748aeb05920052050c3550142126c2cb86950e5e13bc06b81af018e04d4323412590aa12ba061c239047605d4570838514de1bd408885c9018502c642a86f50161039e09780e7024a06bc0968f25062d00ae1328537081a00aa071c4e501c504e63ae8aec81bb126c06e40f1893600fa033caef0562019a058c11101610376272859701ae1a540d7872f026a031a01fce9901ba1a5439780f101ae06bc063813505350016035803f0009039e79580e681a33ca406841359e52039a097cf071e2d01ee719807a825b3cc43b040d79e62035a092cf310929036e16180da80df01bc0e2410d8f160712017c02f1d0d02f62b7810c802702f4577400f801e004a08ecae10d522154162411995da2a6c25e410d88760432038cd5d190a343c0368d6715c201c4572402382d2008a018c855006104562e1855a8087010c002410d859609ba018c7950b9200c2029cae31a46014a085caef01131b1c59b8088806f2b8457185ab1a462b7c3038c991a1e367c6428d5d006d041e31a810681fb079457a4071990a01c2050c311014101c6038850a809335d4642806d19320814037804880eb01bc6be405380a61e2c6cf807507ba34342d580fc820f189c35d8580820b01840b840c181a60ca2038c0c108220fa4687807081fb357417840f79aba03ca024cd7d009103d633586690b2501560ae82c900aa03542e0401b8ade10c400d40f3990a2b7c64c80f28123321404840f38c0e0652078c0e1062d0016035800481db195c44d82c4819306fc0dd81c1037a0322071c72f1e62038a074c0e90d2903ae37a8a6f012503a63a082de80e301c4375403f807e01b2073cf310751039679483b281171bbc045403f8bee00fa021c0430bee014a071c0d71e5206bc1d480c681bf3c1406f40e18c9a13aa06fc64d1e35037674f8eb481b73a7426640d99d3a3ad2005c00b0945035e7ad84fa81a33d6c24c40c79eb60d7205ec571017900360068af4800715bc00140af815e2bd2009c357002501c6037807080fb01f4575406f80da01ba029c0530f45031657a8aef0ae22bbc0628ae907da2bac1648407050502ee16184c88007000c24b401780d634ac06383d50176005a067ca9b0a4214b407a40cd91420dba065caef07d6157c1ed40a381463c42064c1cb076e0212063c21b00d9030e4ee86db0dfa03c2006c039001903061788074817f00bc74240ab9aea02aa05ec2c9000609e205dc06f0bee1e2a058c583016102d64da845c816708040c640179afa005a058c37b024501f61e6807c802f1bac00b8074813b38c404e40ab8f1602aa057c53d085611d204ec07b0139029e07d80a6815b043c05e812280fb0c442fd807c815735f403a40118022357c1bf40779c6201da028c43100a102a6577856d092d023e5738259011e0cba053c9b713b1029671983ac8047132c01140a38a7a0aca050cae907e62baa002c06d000a343a044c08915dd027603e8e3f1c8d023e0478535042a082204dcaf50a86114a036c06d0f460844368804c80eb357457286eb00ea0fc46ba87828127048c29684b281232b7c64c860707a9022620382c90431007657582c90039021628b83b507761b2a041c0730e6d0206572862d153603aa021c0430f460844368831880bf002c03984a30022017a03fc00b00e6128c39b805e80a7014c0a4407d9cc608da02cc68300b101ee3418e4c80f319dc02c40778cee393203acd950e1501ce0ac8d6c80170564005407181961232037c0cb1ad101b60fb848a80d707dc11640438146122a00ac015087a2bd2009c01300850146165805080d309fc149406795de103c57a402589e20092031c2c7051501862a184a880132b14004405f87ee09aa029c0a3045900465738d7307e2004200bc4b1002e163c1f1404b900e01ba023c1d703a2074c1dc40438a3214a2020c3f50b0900de24380e1006d00f64e28052806b120457a403395ea0d44338402f849e38fc27f402b89d207ea014c019015e107a011c2d10ada12fa00dc2cb02e6014200cc5d90d1d001e0d7857703e500165718d21082200fa001caef003208bc119805300460184543874d00062b7c4348019045e00141198ae70e221aac1df805f0b36197c01a80290d4a01d419f89ed0a5a2bb41e78629013a198444d810308a9000e0118019150e)))) (q (q (ReplayFast.packedGroup 6 0x3657a800d0d722bbc574835100ca2baa006caef15ce00045718ae102ba096c14780d501a600dc0f28d9f190a348c002806b00fe020c1fb85ab1a1e013405580591d223af473d800d06b6026c28c8eff1e2238a404e80a501b602fc078400d80022b8c5708ae7004e1894576862d02ba096c147866b0bae2ba456f8aef006e367c6428d23000a01ac03f808307ee16ac687804d015601646ae8d751d223af473d8a9b0b9e043c0068e29008a076c379809d01e6029400880db0a0a00bc167800f1d323c4406c81370d2a089c12a84ef01ce0914575804f0ed500060008ade803307b40f780688003000457a401184b6035433a81e102761b8c1b6400d821e02e2000caed00922b9c0008035010e1ce454389b515360ddc537865701f200c406783730d5224bc0834001800215c4577400180922b9c4378019007200741a18d9f190a343c036806b00e600441fb805f06063a441f887111ae6181c5438ae915de326403a86eb00b20464006803f0076179417d8aeb01c6019c1648279023e040c06a8001016500ee00e834315d200ec35c806515d500ee570804915ce21bc3888a87062605743c881c306060064576801d06863a446cf8c851a1e01b4035807300220fdc01c83f11ae6181c5748c9900ea1bac02f8059023200342688aef0c5a2bac164805504f2034c034812b016d00d6573808715da2ba4577857106a200d401d8aef06a215c44378ae9025218ec2608105078a07b406a806915d500ee02e805b05f6047c00080ff0e7a05c40f6867503920f1201acaef0ae202341a88ae710de1c44576862d15d2017401d809f006a16dc34b8aeb0cc61ae4032403b80762bbc1a88571010e2bb4092812300b60bec08f844315d6000445a82dd04f21cf406a820102e101765778ae90cd60f142038aea80b72ba408a86b900ca2baa01fcaef0e9e054c17d800101fe1cf40b881ed0cea049c575400d9d7a2bbc04c809515da0d0c5708a870c5a39ec77f89b515361bcc507818f089238a4067819f014e047c02d809d0da60a7449181530bca067406d8ea702ba126c2cb81810d2a05dc01982dd1e22003c575853d001a19d413c403995ce1edc02e4019803a0d0c5748aef003219ac26083c480330074574834300321ae40328aea803301245738303003a0d0c01f8d9f190a343c036806b00e600441fb83f11ae6181c5748c9900ea1bac02f805900720184577808d10de1c44543801900c6048c2f282fb15d6019c16484070b7e0a1c0c680d301aa07b4034406395de02345708ae710de1c44543801906261e4409181c302ba2b8457484d115da18b44da8a9b114206041b784250212091c08b865d08c602ba030caef15d21d3c0a982fb000203fc39e817103da19d40e483c480732bbc1a18ae9007219ac26083c480733a441a180391dfe3af45778e7b15da2ba42f185e505aa0d245758e3f06aa0004164840700fa126c143859701aa1a541008033002a3c4201ccae900721ae40328aea80732bb454d89b515de0d0c570886f0e222a1c31685d300c21d440a98001020203ec07f836f092600e404b898b022e17845754039866e0ce401c868d02261b4c42b835313be046c34f403995de2ba419b81c902fa0f1401c867480c32a6c4da8ae110de1c44543862d00320c4c3c88123019e070c0ae82670da6060405083d2807f01245738ae915de00741a1886f0e2204a433287b70c76145423785f909820af455683c510060354030803f020a07b40348aea807f2bb431689b5019e03bc01f40618d7a082a01fcaed153626d409180cf1142183c4c1836e803b00742b88aee806b07c40308716803b2ba45778351003a1ae40328aea803b0124573808f06062bbc1a88119190a01ac6cf8d0f00da017c039801107ee0fc46b9860715d2326403a86eb00b23af44028133013202545708e9110de1c445438aed0c5a39ec5758e3f00ca0b24203807d07c20fac14380db01a6035400e84d104fa01a40318779006a119c0958165025e14e434b80dc803b2bac2038ae905920fcc71f835115c23a4473d8aed1dfe26d454d849b1c52033c2e785ad0da6011435b8741003a00fc051812082332bbc574866b078a101c57540e38dce0a3206ec1d9016f1974056c18901431094123408f811e15c4577408f95d22bbc1a8808f0cd613041e2408f80922bbc1a88ae915ce2bac03283f5007621bc3888a8715da18b454d818f0232054c08f80190bca02b2046cae710de14542c481e7031901960328aee809301242b88aee80331af42f18019016e1e4203bc31b17160662024c13d009204b401440339dfe0c5c071402995de07945438ae90a860d4401e8033067e023403b80290d720194575407792ba25944b182af08ae0cda014caed0c5a0d1419084c3066e25344ab802880932bbc0248ae906a201dc33583c5080e2baa03bc1e5007a0d442a18aed0426049442a8a8715d20d6454d8377022202d416e833702da0f6c2038aea80cb0b2426b404995de0794096854315c204f41a88aeb080e2ba41648033067e026c01e8d0f15da18b437f80cb07ea012412d830b02ba00943128243048e032417a85d7084a033c29686d3031206040328645011e0a740b340499d7a2ba41f983171dfe32647488f110c0e2bb473d8d9f1a4201dc0a0804901320b5406e8e2880ef1bfc75e8ae907e6) (ReplayFast.packedGroup 5 0x33c296801f07fa183a00ac9b500122bb4316884b0832175c2ab83ff06421b0406789730c1d004e577835100c900060008ae900262baa008caed15360332006c12500190006577800115d20224575400d953602d2000cadf136a000400a808715de2bd42b88ae915d60034576804b0022005c1a1891304c60dcc08a86b900c900461ac8011153603ac3338124802f00545778af50ae22ba457582c90002003413c801d01a6035419f827d002d00765778af50ae22ba442a8aed0c5a0d4400780650d7a0fd40458272802f006432f401595de2bd42b88ae703ca00f45768a9b15de2b9c04d8aed00022bac5778af50ae22b7c42a862d06b2044419b800f95d22bbc164835104f201040324005953626d442a80ed016a1994092400195da0004571862d15d600145708ae909a22bbc57a857100aa0b240ae8351080e09e400c817100ca032c1c180d30a7214c41f083f500d21b2c09580ad0315001600a83f115da00341f78e7b0002348c6428d0f009a0014035807315c62b842d5810d0016367c1fb822515de2ba45758af50ae22b7c3038c9900a601641f9803700f60c4405d8ebd1dfe0c5c24d8e29014a1d0416f869501c2035c0d780c7026a037c30d8509001e35cc07b401595da00341f78e7b0002348c6428d0f009a0014035807315c62b842d5810d0016367c1fb822515d22bac56f86071932014c02c83f3006e01ec18880bb15ce003e57a81e515de15c457482c907e62bb41f78ebd1cf6026c00a8eff1e22126c7148033014a03a2006caed0c5a003400788550bd500460438359136a2a6c17983730b6a0494058400f95ea00045718ae10b563214691800500d601cc687804d021a002c6cf83f7044a00341f8800f1ae61c0c375805902ba3a4475e8aef15da18b473d8ae90ae20d4401b807b15d60fcc164840700aa019418882790706032c1f083f501b6034c0088aef0ae20b2413c80d306a2101c065806515c201540ae853d002a00ac2f083610a32127c10f808505da0bbc0c340119e220044268801900d209f40b8842902561de429c833f0d960604050818a802339ec77f849b00661a5406c8e990e820294714400f80022b8c570815d001a2bbc574825b15d6015407e823f04922bd42038ae304b605742b883510a860a3c01280d3019212d40fe813b00ad003657789b5001a15c457a400d95ea2bbc1a88ae915d601941fa8ae70a8607945778171001a2b7c42a8aed0c5a0a142e48a9b1d2239ec6cf8c850002348c002806b00fe020c1fb8ae3193235d45738607002e0164714809d01b6079412d8ebd1dfe0d64088849b066e0b542c285970d2a00cc78880c3038d)) (q (ReplayFast.packedGroup 4 0x2bb4006800102e62ba42b7805115de2bb4316800b15c2215400286bb001d0036573808115c2058422284470cea09e2005c0010ade079407a817315d20144168800302c20154222844704ea08d433a82a1002900260b08055088a111c11a86750011001e5768ae515be002c5708ae30c5a21545758001150e2bbc00385750d76003c57a400b95ca2b8c5758af500022bbc2ba800a80130a84004400b95d2000405e800315be0c0c09e8028800f1bd454d8ae3136a29bc39c803100ee024a001caf5000e00040018aea800f2bbc000856d15d22b7c003800b15d6006c389801301522bb41fa866b0d520034572400b800e0004577856d15d22b84575816101520154060400795d22bbc1a880010ada001c575871301522bb406980d5065207740408ae6800f0c5c5748d2101222b8c642806b19322b7c303804300e6002c6cf8aef06a200042b68ebd1d222b8468784cb02d201bc1fb822515d602f4389801301523c445768e7b07d6034c06a83290046138c01682ef1c5201e45728d5d00e218b454d809d01b607745738d7307e2060401080470e52165c05280bf0d2a3a6412a861b09ca089c0688007018e039479285a51dfe0064230842880032b940008af480132bb400a8bbd15da2a6c4da80090c5a212c20c85d70aae0ffc00883370d82) (q (ReplayFast.packedGroup 2 0x2ba2000caf515ca00040038ae90ade2bac5778adf05a22bb4002800b15da000c48a8917122600040b98ae90ade01444da8a9b03ca03d400680010ade079407a817315d20144168800900050036570811d124a12e2005cae701022b840b08445088e19d413c400595ca00040038ae90ade2bac5778adf05a2) (ReplayFast.packedGroup 0 0x31457580010216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a004005000000000002000000000000000008000000810000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a004005000000000002000000000000000008000000810000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a004005000000000002000000000000000008000000810000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 59, 87, 157, 204, 206, 218, 229, 231, 235, 242] 0x408a004005000000000002000000000000000008000000810000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
