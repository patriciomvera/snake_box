import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc35867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12581a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x1a224446889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10e615266)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xbc5712e0)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12964b276)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e61ec39833) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe6dc638a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17e2ec5b8b3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1378be)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0x13623445883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x102dfe260)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xcb58f240)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x136e664ca)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x108a0f) (leaf 0x144858))) (.fork (.fork (leaf 0x107147) (leaf 0xe05b9370)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f44087d)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x113e2043e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc60881)) (.fork (leaf 0x2022043f841) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfcdf23e2)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc3d802fe)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13165b27a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1d439835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb355f2bc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x121e3c272)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e27c4788b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10960b264)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xd2d9e33a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x13be70280)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 28 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 39 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1de1bc35867) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdd5b324a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x110e1a432)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x112a23)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12e8ac)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc05792f0)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12d653278)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14785e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11de34270)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0x19a2b44888d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x105603262)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcf597242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1408d0)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61dc39833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe3dc024e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c5b897)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1368bc)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x5702e)) (.fork (leaf 0x18628c41803) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xffdf825e)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xc758730c)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13466127c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ea1d432855) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11b806)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643484)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xee19c1b827)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x133836)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd65a5348)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13ee76282)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239464869)) (.fork (leaf 0xe21bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdbdb035e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x340580a012223846010) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10fe18268)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e434839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf85e925a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x11d80a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13c8c8)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1121ef)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x129822)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac668cb)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11be3026e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2444688b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x103e00260)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xcd593242)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x137e684ce)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be33c4f88f)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x114e22442)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x7)) (.fork (leaf 0x14622c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfedf625e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11f88e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x13365f27c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12b8a6)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5563234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a844)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10a60d264)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd4da2246)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13d673282)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdf5b724c)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x111e1c436)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x110a1f)) (.fork (leaf 0x102a03) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfbdf025c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11e88c)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f65727a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e638c59873)) (.fork (leaf 0xf21d439855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12a8a4)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb155b2b4)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11fe38270)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19222424809)) (.fork (leaf 0x13e2444788b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x106e06262)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd159b244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13ae6e280)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 7 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61dc39833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2dc578a7)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x117e2826c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x6a054)) (.fork (leaf 0x15226444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1308b0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x120890)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13f84e)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf21dc33837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf3de0258)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb956b236)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13b846)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x720dc1a833)) (.fork (leaf 0x16224447889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd85a9248)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x140e7a284)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 41 3 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4728c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1942a845)) (.fork (leaf 0x1a228448889) (leaf 0x15787e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x134838)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf75e725a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbd5732e4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12a64d276)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61cc31833) (leaf 0x14685c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe7dc8250)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11ae2e26e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x19626c45883) (leaf 0x150870))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1035ff260)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x121812)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1376674cc)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689288))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12781e)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3345688d)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x114621440)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x5)) (.fork (leaf 0x20220430841) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12f8ae)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc4d82302)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13e8cc)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xea1cc32835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xeedd63aa)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4561234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122e3e272)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e23c4580f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x109e0c264)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x123896)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x141852)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xde1ac2782f) (leaf 0x145683286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12689c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x20238440861)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b9))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11161b434)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfb5ef25c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc157b2f4)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13d84a)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeb5cf252)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc728e3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11ee36270)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1322240c809)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x105e04406)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x122894)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13a66d280)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc29833) (leaf 0x1458da))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17a2d4568a5)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11762726c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x6604c)) (.fork (leaf 0x15224444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1005f93f0)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc8589310)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134e6227c)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf21dc39867) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c828)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb8569236)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x126645274)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1622b41882d)) (.fork (leaf 0x12223c46889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10ce12266)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x124898)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x142854)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de3b47586b)) (.fork (leaf 0xde1ac3384f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0xdc5b1360)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x110619430)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf95eb25a)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbf57723a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda19422825) (leaf 0x12c651278)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x2023c4768d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe95cb252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a8d3)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x138840)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44688b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x131832)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xce595242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1386694d0)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe2dbe37a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3545a895)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x115623444)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x4f01e)) (.fork (leaf 0x14624c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xff5f725e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc6d8623e)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x133e6027c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1d432835) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf0dda256)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xb6565234)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x124e42274)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xea1941a825)) (.fork (leaf 0x19e27c4780f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10ae0e264)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xd5da4246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13de744e6)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x146685286))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xdfdb824c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c440871)) (.fork (leaf 0x1ae27c4c897) (leaf 0x63e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11361f26a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023fc778df)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfc5f13e0)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc357f23c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13065927a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xed5d3254)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb255d2b8)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1398c2)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4888f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1328b4)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xd1d9c336)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13b66f280)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(finish h)⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 36 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61ec39863) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe65c5250)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2ec5a8b3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x118e2a26c)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x1922a444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1025fd260)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xca58d240)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13666527e)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfe1dc39837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xba56d236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x128649276)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xee1cc1b833)) (.fork (leaf 0x14224446889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14167b4f4)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21bc3584f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12589a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda19426845)) (.fork (leaf 0x16228448889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12d8aa)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbcd722e2)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x129e4c276)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1e61cc31853) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe75c738c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2402803004003004)) (.fork (leaf 0x19623c45883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x102dfe3fa)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xcbd9031e)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13766727e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021c434851) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba24c)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023fc4087f)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11462126a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c460881)) (.fork (leaf 0x20220438841) (leaf 0x14d86a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12f82e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc4581300)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13e84c)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xea1cc32855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xee5d53a8)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11a804)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12263d272)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1540e815)) (.fork (leaf 0x19e27c4788b) (leaf 0x153876))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10960b414)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x123816)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13be704de)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b3364)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf61cc2d853)) (.fork (leaf 0x1aa25449815) (leaf 0x2b7))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11161b268)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023e47a8b9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfadee25c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc0d7a2f2)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12de54278)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1478de))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeadce252)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac728e3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11e635270)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x105e04262)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x139e6c280)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x116e2626c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x5d03a)) (.fork (leaf 0x13224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xffdf83ee)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xc7d8830e)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1346614c0)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ea1d432835) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf25dd256)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb7d68236)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x125e44274)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x620bc1682b)) (.fork (leaf 0x11018f) (leaf 0x15587a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10c611266)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x124818)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13f677282)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239454869)) (.fork (leaf 0xe21bc2782f) (leaf 0x143856))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdc5b124a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe16c2784b)) (.fork (leaf 0x13625c49883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x110619268)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x11d88a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12be50278)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1298a2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac678cb)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11c63126e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x11620c05803)) (.fork (leaf 0x19a2444688b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x103e003fe)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcdd94242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13866927e)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3ac728cd)) (.fork (leaf 0xea1cc29833) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe2dbe24e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de33c5788f)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11562326a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x87)) (.fork (leaf 0x18622c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfedf63ea)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc658523e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13365f4bc)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21d432835) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf05d9256)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xb5d64234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a8c4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x154878))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10a60d418)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd55a3246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13de74282)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde19c2782f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdf5b736c)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xee1cc33863)) (.fork (leaf 0x16e27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13583a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfbdf03de)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xc2d7e23c)) (leaf 0x1111a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12fe5827a)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d439835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xecdd2254)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb1d5c2b6)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x139842)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x107607262)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xd1d9c244)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x13ae6e4da)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 21 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 36 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc31833) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe5dc4250)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1722dc5a8b3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11862926c)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x6b056)) (.fork (leaf 0x19226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x101dfc260)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13f8ce)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xf45e1258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb9d6c236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13b8c6)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1a224447889) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10d613424)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14167b284)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe21bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdbdb024a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c27847)) (.fork (leaf 0x1a22c448889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1348b8)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e43b859) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xf7de825a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xbdd742e6)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13c848)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1e61cc29833) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe7dc838e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x10815f) (leaf 0x11b62f26e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1035ff3fc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x121892)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x137e6827e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee1d439853) (leaf 0x148689510))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12789e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x17e2bc4f88f)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x114e2226a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x85)) (.fork (leaf 0x12622c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfe5f525e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11f80e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x132e5e27c)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12b826)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb4d62234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12363f272)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7a0d416825)) (.fork (leaf 0x19e2bc4788b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd45a1246)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1418d2)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x145683504))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdedb624c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd219c32863)) (.fork (leaf 0x1aa2d44a815) (leaf 0x2bb))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x111e1c268)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10ea1b)) (.fork (leaf 0xf61cc3585b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfb5ef3dc)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11e80c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13d8ca)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d439865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a824)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11f637270)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15222414809)) (.fork (leaf 0x10f18d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x106605262)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13a66d4d8)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x128820)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da394568a5)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11762744c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x6704e)) (.fork (leaf 0x19224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x130830)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x120810)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x134e624c2)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf21dc39837) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12c8a8)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb8d6a236)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x126e46274)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1622bc1882f)) (.fork (leaf 0x14224447889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10ce12422)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd7da8248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1428d4)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3ac6586b)) (.fork (leaf 0xde1ac3382f) (leaf 0x144681286))) (.fork (.fork (leaf 0x103145) (leaf 0xdcdb2362)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1aa2644a893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x110e1a268)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12e82c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbfd782ee)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12ce52278)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc6a8d3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1388c0)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0x19a2344580d) (leaf 0x151872))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1318b2)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xced96242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x140850)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61d439833) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe35bf24e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c4f897)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13683c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xff5f73ec)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc758723e)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133e604be)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xea1942a835) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf15db256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb6d66234)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x125643274)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xde19c17827)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10ae0e41a)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4346)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13e675282)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x146685508))) (.fork (.fork (leaf 0x101147) (leaf 0xe05b924c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e440879)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x113e2026a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfcdf225c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc357f2fc)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x130e5a27a)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d439855) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xeddd4254)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb2d5e2ba)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12163b272)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xda1341680d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x108e0a264)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0xd259d338)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13b66f4dc)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 36 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe65c5388)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13783e)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x11e23445883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1025fd3f8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcad8e240)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x136e6627e)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xbbd702de)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x128e4a276)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16224446889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x10de14426)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x141e7c284)) (leaf 0x1ea39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ee3b684fa89ff22ec3b284b7111608bc31b81eb05b913f6307860d050513ee3b5828289f31ccc39a88c889ef077c16e44f59106221c46444f38d5e1c8a278c39d120a0e7a277c8b70e4a251c39144d78cc622ca119c2331171135641884d39086133e366881a852f22dc14b890705250a5e14b88b6898b182445e44c38a5222ea260c609096d12fe22688bc897b22dc16e84b30d5a1caa040c0810a2e22e225dc3990742022c1de829a897322c407d840f027908be3c9822f0f3112de4458630896b03ec1d544b38e6e1cc416e44ad8f4612b2258c32d062a12be16982d504d508ce119878b095b1e9c16e44ab916220342e7448188fe120431b44a98eaa1d6414144a78e5222da119c8b90f0e08cc3c544a5916a128c19a826b03ee09ba165c2cb058e09aa251c335094301d405c42d185a20b3c135449f853a0a8c14d449d9a1a34721bcc37916cd12561bc8b6489230de45b1448d86f22d821a3c3471501122e1a38a7e89130d1c53e4487868e29ea241c34714f10d2e1a58a7288fb0d2c5384479869629ba23bc34b14d911b61a58a6a869b0d3452a4427869a294a211c34d14a110861a68a4e88270d345264411879a27f2205c3cd13f510161e689f888070f344fb440186e6276a1bdc37b13950fb61bd89c887030e044de43d1870226ea1a7c9ad07a20d3c4cf43e787a2266a1f2c8ab0d690f7e4558598843b22a410e43d3864e0c521e7c8b10baa24ac2e943858aca159c464437996b600045ae43758c7e1904321864505ba1d243a688c8827b04f445843658fe21fcc141402d916a09bc0168276869b292417b8a4a8697299c53480fd8b2e03f4458434994ae23ac52c434794ea0bf453b400b8016289451a400b87a60d2c1e689ff075227c41c289e106f627441bc8349069a0d941ba83470016346c68c89608017002c4b74347868e25f21bac375130d0d961b28994869b0d344d24349869226d21bcc37913850d2e1e683a906e60dec1c08a111426280c4fe89ed13de27944ee89cb137a0f3c1a7834b133a267c4cc898d02a2262a1e7c9ad079e26a21e9ca1514450f461e8898905e2262a1e8c34b13190f3e2a788ac879b27cc17c89f487530dcc1c289de86e70ea41e68373069e0d2c4d789b1135226744cf8999131a050c4c543cd870226fa1d4c37b13990e161c2838106f227021c2c37b139d0e064db800313710dee4e282f3138d0de61a4837313650d261a6834913450d361b2834d13250d961ba836513090dd61ba83791a32345c4af4379801625b21bac34712f50dce1a4834f13410d261a6834913210d361b2834d13050d961b283731a2e34544ae4373801625aa1b2c34712f10d3e1a4834b131d0d261a6834913010d361a6834f1a2a344c4ad434f801625a21a6c34712ed0d2e1a4897f06960d346888d0f12ad0d36005896486970d1c4b9434986920d2c6898d1112b10d2e0058966869325d41a3c8a912e1002e452896280130024491800a868b0024490800a866f002448f800a863f002448e800a860f002448a800a800f0024480800a800b001446c800685fb001446b800685f3001446a800680070014469800680030004468800285ef0004467800285e70004466800285e30004465800285bb22ac45388c4853722a445288c28507229c45588c084d7229445488be84d3002c451800884cf002c450800884c72274005425d9126002a12dc84d00150966425800a849b1f8c00542498fc2002a11bc6c5000d08d6361800684671b0400342318d7e001a117c6bd000d08b635d800684571a5c00142298d2a000a113c69300050896347800a84471a3400542218b56001a10cc5a7000d083e2d1800683db168400341eb8b3e001a0f4c59d000d079e2bc800283cb15dc00141e38aea000a0f0c539000d077e29b800683bb14d400341db8a66001a0ecc531000d075e2978006838714ac00341c18a16000a0cfc507000d067628280068337140c003416d8a02001a0b5c4fd000d057627d800682b713e4003415989ee001a0abc4f5000d054e262800282a313040014143897e000a09dc007097a0012095c00709760012088c00709720012087c007096a0012086c00709660012085c00309620002084c003095e0002083c003095a0002082c00309560002081c00309520002080c003094e000207fc009094a002a06fc0090946002a06dc0090942002a06cc34d0011035e1a5800881ab0d2400440b5846a0012059c233000902c61188004815f08bc00240a9845a001204ec22b0009026e11480048133088c002409783da000204ac1e90001024e0f2800881230444002408f821e0012046c10d0009022e0858004811304240024087820e0012042c105000901de081800480db0404002406b81fe0012034c0db0001019606b800080c7027400240618136001202fc0990009017604b800480b7025400240598126001202bc09100090156046800480a701b4000405180d60002027c069000101360328004808b018c002404180c20012016c05f000900ae02d800480530164002402780ae0012012c0550009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x26004889e8f1b125c40d47238bce058c51c8a370ac6032435e40b3813a02cc1ce411385fa0efc078814501d2044a228c13111ce04ca226c8bd08a2244c226422f845e22ea04fc2f9013d173e2e788b08bab1754458469188a222f2224c4491179114e22988bc800f001c34845d18ba222c22e9c5d311610b7e16f88b88d37000434d4337866e2252363c0050d8d126e39188b6868b0d1424d46618cc222ca32ec65d11651e2e3c688b88f131e6c45d47878f2a22ea3c2c79d11751dfe3c488b887bf03f41ef477d800207ba3bdc78b1171142600185088e071c0c45a47018e0222d2396c72d116d1cae39588b68e4f1c9c45b477785ee0372170c2e111710b9617288b88eeb0bcc037426f84de22d2017c2f1005d05060a088b084db09b445a442585fa044a18fc31f084904fe09f88b080cf000c033457b85ee15ea148c291116d09de13b88b484eb09d445a427184e222d237cc6f911691bee37d88b48ec30d1444d46ff8dfe22d214cc299116d0a3e14788b68ea31e6445d474d8f2622ea3a4c86111791d1e004889e8e7f216c45e46638cc622ca39ec86311791ce642f88bc8ccb217445e444b889622f22abc55711591436179850c8aa3154445645598ab222b22a9c5531159197e33288b28847197c45943c58cb622ca1e1c3c3078a231a202c1a9037218ea1c0c423080a290450a8a25145628641c08a01014a280a202ca2508091ca6610857d18451c9655b85e115710d761ae826a8e3b011414d4713903e252440b46758cea26aa202c405145d119e2338ce08e23119c66f461d8c3a275a2f9c5f313cd1bf645a803b009a09c2347c243048e08ec34788168ddf1bf445a46e59976107465e4417916e086c20d85a8880f105c20388c68db303ac0488194854b2f3c1528bd08da72c143238b068d8b30843d48c228d872c143268b068d831f5445646bf916a09bc04e82708d7b17ac0b482dd000a0a6a35dcb4108162cfa35ccb13160a23fc58346b5979e1ce45e846b18626239418e469f8d06196a34cc5430cb51a5e07d83b284e722d413b88dd04e513b627688ac8d2b20b42f2469390de21cc45c820307311a3e42188b68d1b080c23783988d131e943d088c88d0b07fc1de839c8cf7030446e80bc8a1f217c3ab88b886430c8419f831c896f149c25b4415882a04641f144c78db6133437d440b91661a144564343868622b4200c5270aa10f3628788bc875303bc0c84373916a05ac0ce86f885db0bb43d488b8852b0a5445b434d86b20fa41cc434b85e2131a1a4c8b50d9a20ac3814347979e0ad45e8400b869219ec1a3834b06f629941a6840b0802002c1b983a9079a29145238a150d12280451b80a713a51a264ed89ef0d12280c51c89e50a9222b2344c9fd13d627ec5078a1f144a28c2200c4011416285450e440b942a102c50f8a330016291a33dca8315190d265508a9f0cf60d24548467b86f6298423e848b084f2a0c545437b884e19ec2028a3306f6102c510467b948610145128a2e880b0dec50a8a1c87030d3c503437b869e1004506434f880a19ec344837b070219d41a746898c3a276233dc5f313d119d633a88ad134e13b44d44675916e19d445689a909d6269a33ac8b11352012c4d34673969a001c5a74659970e00145c4462f972a18bc5ca8247172d18be45a862f172a094c5cb462f916e1b445cb4629915a314428b8c5288e332c41fe8cb288cf11c466e846719b511c623888bc8c3f33f41a28cfe882334140048d068817100450784110be60ea44f644018816187c30e84008c3f17cc4f5461d93a601fc4ea461b9176186c5bd821b16f1186e45b8b790d662dea307cb05037e2c1a2f9c9e3098627922f7c7cd0f9623222f4c6430c8212ca118c8b70e5a1c9c11884dd05b9179640f894b1031178e366882b10390b0e16187391169067e45885cf03d2067c16e41d7915a075c0ef8552858b1e1445c41e9916216640f485ce85770b1415d829a8bbf22c434385950b31176e0b4812c8b9b22f442d894f10c1113e22788bc8b9322b42a185c58d0615422e1c7e90fd60a0a0b8c16f02e209aa2e0c8b504ee00b41d083990166022c14d45bd8cde00f405d45bb8352039c0cb45b98dbe1b9414145b786aa0e6c2dac3bd077e0a6a2d5c37106de09aa2d4c8b70532145c45645558e8e1d4416e41c3915a15540e185508b4f01dc04883b08b4b1e1c45c45a383560a6a2d0c07d0171167e3da87b705b9167641586d5103106460c888e103290ff61fe8833116913c607484f08b3317344584597877e03a41cf4589876a23bc1d7458797ea1de45fb447199b6337423888711171160e3278649119115f63d887ad05b915e636a87f1103115de23782de8aeb194c46445738f2e22ea149c293116d15c655e8ad2835f2c140d78b068acf146c31b455b9252156a2b2c79d125e1e5a2b0c6651165153e3c788b88a270d4c28945418f3a24c43cd453b8b0615ea29cccc5063e331a29bc35908a514d616e86a30f1d14ce5f98c068a63210c366881a8a5f31741838c5e8a5b210c411451999ce1462295c91108a114a61ac844a8a07140c67845198a0633ba171c2e31171145e3ef88ba8a27118c229450f88a623ec224450b88d2113a171c2e1120a0b8a283c8431035141664983c1192911c666d847119b9140e675833719d9140630986110505) (ReplayFast.packedGroup 6 0x14c6418853092cf2adc2f38ab89247321428287e51916326c491496596d208245b5492b925622ea4b1c1fb04d52586000826a92bf311419d8c4692bb2da41038b6a83c3147c3a881e10c6d24861dd892092b7222c29384b703d618da4a3c63f128d256627488ac8103020405c4957947228dc4a7c0c9019e0a6a4a5c57b050515fe141857f0af5251e32288c88eeb3064616407180e21dd249bcc2d18790126024889a926b05ac0ab8552925724ac497c4ad0ea124b645b84b305ba1ab4396492b917624c428f88ea924f0ca418a4905920a22da176c2ed0535249665d841f1979248e40286290a061e542138519091524861dc88c6923f05740ce8552923b190c16e491789f21bfa48ac31912160c52488cae515f1241648289451229134645a84d11221245645b84df1086129a488c8310ddf1bbc4a186fe920b22dc26f88430e4d13de45d88ad0a4e1d4411784f70aad1a963218636869322d425982dd0d4a0d22480c4cd050510261dc8409076523be321851f0c6d239e45687db11cd23ae45d84ad05ba1ab43c248e7915a149c274855091c7132c1a54385905e0e1246ec5930c8218e246cc22103da18e229ac8b510561a9c0b6c6fb02da1c0a119c8b9046612b428a853491af11a422548d587d61052469c8b90d4e21fc2d248d18a4614322b0c66b0ac1233e05080a304d5081610382051171233645a83ef007a09ba465c0a10146220a462c34b0505230e0bd817910711d1e41f874691830d2c1b2425b84b2096c40d48bf806e033c05d48af826223a409b464f8d7e21c409846498966193c32448ab81a6034446348a982ee05d441c48a7823609aa451c49b0e4e08b40cf48a1899a0d2a1abc35706aa09aa3fac0330b410db63fa836d1179227e07080f70eed224e0508892913b038408a87768d1b210c40b435d84e2240c13a435b86b60d722d0c1cb0b410e5e07683fb04061a3448b8396913700cc0518117005d144e28988bc913322f42348177089d225e0bd817904d5225645e846502ea112a449c1cb00e602e2448c0f50eed220e1b5836904d522061fd80ed10e704b4479812e90e305140a4829a90c701f416f4861916a080c1fd826e90bf20c42f2485d88c6115242dc03b029204ca426c1cb01c204ba425c53d0a190cee19d87cf117120e612a825704d51fb63f687ef0505192627c864909651aa6357869a840f081c35488b4906722cc3358662903b06f40c648158182238c05d4813819201ee03d80bc901f2f545f5480d97522efa23ccba91789100e201847890132c2c58f479796162c9235ec59b15e91aee5708af48ceb2b8457d448389062b4a209c413155d19ce54a8aae8cb3104c554462f952a2aa230fc61d0cea2c3230ec59b0ce62bda2cdc59b0cb22b8a2cdc4830c5e2b52241c46d0c3e2afa236c41309062aaa209c46d08262a5a2b7c5e702c61af229cc8b30d0614fc32d44999122166a1f3c8970add083624c820c869f0d3c51583e70c3a28fa236c34f08da14e451644678d76119a238c4710f2d201635d87968fff324465047fd991e32823fccc91193d1f966478c9e8fc731cc64147e198e632023efcc4109291f2660f8c328f8f307461947c5983e30c23ddcc1d18611ee65f98c088f6f2f2c5f047b5979a2f823d9cbcd17c51ec62468bb486f32cac1bc47af965a0de23d6cb03162d1eae5808b168f3f2c0c58c479d95b62bb2005c00b15951e6e0058ac8869f1e6c1a78a088f37281450d441199ea1042245ccf3082111f667a8cf8884f33cc67c437b86f62aca1f6c37b1561002e1bd800b15690e061f68a9886f71e6c213848b08fa0e041bd8a628f370fb454e479987da2a6a208ccf70821140e674850288cf3364233479799ae119a388ccd50e211e56669871088e332bc23846bb995a11c230dccab0c3518a6654861a8be732942f94495989e1252248cc4d092114be625852f0c52315a297c52f18c512365bb848c89132dd4244448796e6121a23ccb6f08f10de659e837888ef2cec23b442196721082201cb35080519d6579867395be1966568862f9576187e553848388262a4a236ca3d07cd104e30e861f090611b452d8a3b0825187e5418a848c3b28a429cca05142d0f464cc83d0893b265c1e84411893a104430f8d0288231044685449d893a14e430f8d008a73104468444718a72330c2388cb88a7314e4666461b8c3633042388cb68c3714e466545f38be632fc2388cb48be714e46644495892a18a462d44958a5e319a248c4910c523162248c52f18c9123624684910c362e12248c659172512363178ba089131224246861b1705123632c8b90891318bc5cf4487890e122430d8b80891319645c744878c5e2e7223cc479090e186c5bf44878cb22e3223cc62f17350de61bc84790d762d2a23cc67316b111de24a84770d762d2223bc67316ad108624884210d762d1a210c67316a9100e24684030d762d12201c67316a50fb61f684890702297c23c43ed95062a221f3c3e7090e11dc2108a5c87cf2a0c54343d1880617cc30e83ed07a20f9c33a4517988e0cbc622450f8a2e22b2179c46508e611bc28740dd85ee047c07a80dc80df0bcc039806e8f2722cc34186988f230bdc1ab80e301b91a4e43686928a6f22f423185368bb700ec2ed453b85ee14ea278c3bf09e107be00081f906aa07ba3c7c7db1159))) (q (ReplayFast.packedGroup 6 0x290e45d875711161d4251fc757147d29063ab88bc90fb16142bd45d18bba17423b0c87d0ec128fe1b289fd90de17e44fe435f86be0d841354a3d8b86206251dc5170fc128d636b88b489d70abc15988c685df11b42418571029a2a8a02bc2ef11761b1445c404b809613ac458405580aa015c0c94a3380f219ea4efcc290a5f277c61c852e946328b41e24a2f80ba018c0c9405f80b2017c0c94a2d8c0e181414142ef98420bbc6114a2b8042007c4ab4a298cfe22b20e7c8b3039e288e21189410cb924de60c893709210ace5e782b317a10afe2e186a10d350abe5e88bcf055e0afc487c8b70d6a22d2161cbcf121e2f42159c2c3056622da510c8b3143f19f433147698ed222ea393c4e90e4d1b4645687d70aa104de09b88df0269094e1df80f3075d091e1298247116e1b4445a4a1d9242031c06685b4816302c414d405b831e016c0ca4a1b95e21b4c50ccaf9161d0666237807d03311a2e01b81490271002634580088b4706a42d14a17859211a422a409b8756026c1d94a138652028c3fa4a11907a21043444a0f917a11fc0b9844c8ecf26ac0f584f68ec71d8c3b382828d872c1458386c30cae2322167c2cf03ee08e44d146b9962a1ae45788af8941b26644bc82dc9417038409c46fd8d7e1bf414d4a09987a322c2488a07841231f24fbc11b13ed20d633688350ec1281620783aa8a8f103c1d945458a8e151414149ff8c1227f64458864813b0274156829a93f719fc31849f787de27da4fcc5ff10de21924fbc03d025d27d6072818e93e703844f8c1cb031d02fe01c8335017d27be418882293db074c0c749eb80720a6a4f4c8b30cfa20ca337c66f006e02ea4f3c0e9077e0e8a4f2cbb9116e2f645ed86b5174a203211ac329059a24520b6c70302da08d416e49e38172016405d4131956e2ae40b181690535021e0978087026114a60c78089032502d605a829a89db22f423185288097012c27688b69133017c02c818c8d6722f444c83710d6616aa44cc8bd08d21a44229817505a11ace168889884371acc10d88b6932328941a7492388ca020a3efc53f09c622823ccc46905bd050645880f1028a0502102c20511691b2610386c90d350e064c88aa511622a440a68381155a2b02372c6e51245119e37284668a2f145c3ef45f38dca17ca297c5170a5d187e4c8879888072574201448792ba121a1e8c99107a2187c592448992ba12223d8c95d0f610fb64c883ec93c326441c0441387a22644209437b93220dea35ec99107a21af230ec99107a2187232cc3d113221962492c3d11322187c58f448393220f44241446d93220f44236434f93220f441a7459b93220f442cd8afa8f3b002c3ce48058dca2012238c6e508e1186e372861a8c531b9431447e3924a1f8a3f0c9250fc1124628b8490892b145c621849493bf24946374209924a31c2103c207041222e24eec0f90eed276e45985390d060a0c29e83c493b30a6c2da820107351a7e34f88b290530a6c2da81ff0735209641288291191275e05f88db0179250e3bf89430ef52756054829a910300f40e5888093a70cb401a80b893a322d401a835c939f2c140de8b06939b182426b478584361e124e5c23f048a09aa4e4c8bd0c12222c39f42e391720ca4171465b91661824459867f0cb5271e45886830ba90a8614f82a1118d271624f82150531169603e807f0b49238605d88e1017d263e4c788ba89931364264834a832f01e40d58196938303b44e049c3807a0cd42d0499b88de266a4e0c03d07f604e24d4c8b30846198c29f850092cb0a945e18ba31759257e28187950a32270249dc633127618c2364c6c90d9e0a0a3cdc31d122a092c467400b93221e6c0058aa30299002e1f6800a924b31a41b68c6a8dcb1b9445b8cbd124a26a24aec95d12ca22e228bc51712be22d24e0ccfb082126fe20683e2937b12cc2aa829693771c9454849b980660fac4dbc0ed025d0b6e45885930bce174a16cc2db05b202e220fc41f081e206a4dac41f081e2082116c235045a1e1a4d9c7e710c926c6445888f08a500be019802e935f056c0cd8552935b05440a185509357155c0ac85508d4b22f444587388087146c35240318062010c017498b881e0f8a4bac82b1315222644489749353210c45849a783f6268a4d2c8b7108613a424d457f8506163c2bf49a3842e1df22ecc8b10bb2164c1e749a185560a6a041c47f08a901c60418070933f221c4ba499d9176222c293874c933701f44bf4999960a1944583456797fe3054614449d896617a42b3434f942a0d3a1c4c38907650f4624e803f07a1265e5ec8995975a2f0a2f6cab70bda2ae2015c0bd005602e20a6cab7029a2ae24c9c29b10e200dc45741e183c222ea482c8b70e6e24124c8ca5901de295a2bfc3650afd241e07e83ae8acb159445d4485890a11fc39c43af875e241c1d9498f8f4e14743a848a598f23222105c8b9040e2294105498d90a220624c5c3fd12ed26263e888c8930f2b7457249859162164c2e982190c75260e45885930c7208642e94981806622ba4bfc0ed031d25f6232845492f71cdc26849718fe225c24bccb050caa2c1a2cfcc210b3e308a4bbc0ed073d07ae31b81eb0c6125d641f800892e720c440c41db8a9e076c2d249718d3a1a6a4b7c41f116125b6128824b04d525ae45b8727128a129a4b4c4dd0e4d) (q (ReplayFast.packedGroup 6 0x108a59fc2a517452cf62c28abc9677116c3484b398b162002407c80d101d2cde3d38942966b22d4196826e94a722f44378a52966722b43ed85270aad1dde072877693df1b344f74b318c1a2cbe2ca857a91d722ec3ed88ea965b143c3ea86b096571a9c16245eb954617ac4584997977622dc45a8ba5054a265a592c595153517ae32c85ea8d531d4c49546a18d421aa2577c0610535208e41586cd104517ae2b889bb05dd179e2f385eb05b90d9e070836695b72c140de8b0695a71f543df4acd81c21dda0cdc1590336173a46bc8bd0592235a500c2f905b91cb645884e90bbd129e45b84a712521cb2469c8d3129b2534162473b8e760b723cac7950a31115e22b845d118d1b96569848d0dc90bbe5668a0105dd2b4656986e4901f2b4440743d194022b341e847b995a21ee2299cad10a65104e50084128d7b280456686bc8c3b2804566861c8cb3280432c492594022b34492448394022b34241446d940211b21a7ca01069d15c656685708b372b34500859a8f3b2b343ce400b959a002c56d8aee8a072b4c281451995a61462590cad117dd2b665668ad895af2b3456b4b1f95a22fc2296c82b0fce1b342964b1d81da11941d1455b8ab6155a58cc8bd08a623f4225491d8c82247258bc0e30eed2c560768465073126963ed89a4919b22d419688cc92bf2b4c238895e961b06bc5784b0b8cfe0f12584cb1115ba1aea581c86b00fa22e2580c4e90386228a57dc1b5118d2bde45884e91086173a3cbc79708412bd601e80e315e70fec0974aed90561f9c40c4ae3893e0d721c5c38b071e0b7a136c8b507f609b2570c0ed07912b7e1b683aa95ab2ee41618bba95a7338c4228ce495a32f945688be511761d6c5f34ad191720b345f346b995fe1ae21f2c21b04560f92567c0fd108a0eba4a4c831103d0dce45a8373033a252438041bd837a06e414d489181c62242566cacd0c162b3a48cc8bd08c60b24225460b8c1622ca276c8bd092e0b2427648ed917a2464224439d874223b41ce433b867622d2565c041053526a634189a88dc7281c64546dd8dba1b8c14148a7823a229a564c80908052b1e101846307412b162328194940703b40e58196921b0c6c486831893232644500ca01014a280a397c4e90fb61cba55fc96f178d25de1f58976957b1b5436d8282957701fc0c749199232113a2fec5fb0bfa0a0a55ac49f03660a82559c11f024212ba558c33f064a0c5a557c11d023612ba555c1ff0d0a23b41d04aa9806e009c0964aa7807e00f438042bb979e0aec5e8493f88422c3c591473d8e7a1cfa3f1c0e30731017616f805d05c910863f1842088071f8c20144778fc611da3d7c7e30f5d0de63f183788e7b24fc39e445f8d06173a22cc45908be052a550c45f0689205601b8814953f03f42ca8a0511612a7645e87650e7d2a6e3f5887c953303ac1df839e952f1b14606498796261ae43698986930b1fac34a43c988de063a1e3c3c707920a6a2e8c8b109be17424c1c9851262260a54ac67d145a0a0c2ca863a8be32adc2f88ab8952722ec35687a30a8107a645884e90d0607a23a0cbcf0e822f42473c8e70d0e22b2230c46106892a3e2fa89e8951b2f3c5e88347134123ae4c788ea951719a433888c88bbb137c2ee85ce87532a041d44a89800a0b7202fc05f1465021604283b4950f022c1d04a858a461542541c8b30c1229aa540c1ad034e231a33cc017002212ba301c6670cf2198a300c6010c060a0a53fcbcf0aaa2f4253ec0fd0b2a22c420d83aa94f7106c25a47e39662074c597437b8fc60dec47b8aac86f70dec56248f7956e2ae455288f7154529e624b8a778592249a53ac47310d60b824eec5630ad20b721b3c16f06ce2772539c07d0396063c47cc8f9031929c6293876694df1abc271828294db149c4d54a6b916619f41e244a184d6233c250421384261df225ac47f096928be29e853f0505052e0a58147118d027e45d874d129a1e1a02ac05f145e015404f402d916a0c9c101802c94d330646458c2d1496281a533ca910ce62b04561814d154618ba532c77b12860cbe19788b491ff08ec47f4a639086208a530c7d50a1e0c5a025c04b1159086e10d88ba8edf1dbc45d44e589ca138c14748ff864e0c7243bcb0503722c1a3d6c67f07890cde43b83368f3f1eb43cf8b05160e2bf447f8af092bb1f0c3ae87be8fc314f429f83648e9f138c4b54517979e2f44152874f1169082628b8208892b12541044487892a1f82210c421090d0fb61f68ac48fc70dec563420984121f8a246c20918fd1226244895d091a2eda52fc489176525be2448bb0892330fc2484845911e22ea20ec41d116e21144b74a47802a291a15fc109057d081608587f10b721b24102869a934f092c16389a693fb1d5c4fe4863917211bc4314009908200224e6c9cd116527060e589c094bb0d544d349718daa25c24cfc3e907fa17922b0c561116514462fe85111095227e08a889e898f131c45a469788fe1a5a167c369059d250e4a188b88fb31f644cf46ef8dde22d21aec35d116919ce30f867294b71ba4373828294b31a9c41586fa87e30fdc1f888c694af21bc39c4a5591161ce2529c5ff0cc9294645e85ab0895293e43588bc8a83150445d4a4d8d4e22d2525cc3d092129262748598948f220c4d14a4587e60ee41d046a5917a1d5c43785f90d49) (ReplayFast.packedGroup 6 0x3ac0c8414f829e055414d4c058bfe19ac32e4c038eae22ea32ec65d1266198a5fecb0f08ed2a263288a8903792fee1b6881697f32d942d04b4592de2d12212c1b108492fce41586cd10412fc6287809e97df016c14d4bed8fd6170c4d6c8ad0cfe26b25f5c03d065a02ea5f4c6770c712f9e293863697cb006c00c801d13252f865ee87b88d7b249435e8be097c71ad45d24be18da62b2258ac6a71629293652686fa8e0b1a9c382480f916e2ee435a880e97b725e44e7856e97b32d9406042f9951a0be453f45df916213a42ef87ac97af26443174bd58d5e26925e9c5270ea12c2e45b8bbb054a2e024dbc24b161525660e589b68da325643684bcd806e04b25e5ca0d00062b6a5e2c66d0cc511f628d863a87f322b451283f8882311f420849458b2a15122b9c751128a15ca5e0c54317192efe30585ff08912e1633e85f511b92cde45888ad09d2239c2ef8a2e8e03055c3804a1782e6285a0edc87f03b5070e27481c28dcb00f437241db8a2a2cda0b6c1db02da153a248cc2909212a8652f8bc692d72e1453f41d583aa2a8246ec5930c82237226fc8b7096624b426f896a926324c431d436782360d9a5decbbb116e2ebc55a8bc317460a945b648cd916a090c466448b8a8622b2213c42709152ede45985f50cfa197a0cdc19b05b9237631d893111b9286e50d8b5293bb28e44ee8a36935b22b429387db135a0d2a285c8d71236142a5dac91b08952ece44d84b08d431fa43504bb193960c525b7c34f0c5d2d165e38b3b97ba2b5a285c2c90a1523a64748bfe965300f419680b8915728e44558a36963f11d459d45918fd618142c085910af52c2656e8ae50cea2c223a7c6af0ebd1bc645b86cd083a1c4c3f887f306ca1664378874e95f7306c6164599916e22c434189a509d21abc2cc81e50c012ad623c8b6d0ef61ad45dd880c941f0d4c2328a0e924b2b7430e8ac9161a249222dc469141d0af623a845b08990ade54082bd056d26ce55a81b10541265e5828b070c1e2bea2b7c56f156d1ffe44589b289470b3c251826a891b1234645850519361ffc4cb4b0b85a6268a034c60b00d11ebe052860b161512263d7848886f30de424447b18f5e1ec2281c3790f6111f6281847c884f140c21347b9963e1ee256ccb1f18092b5e58f8c0287db0fb456c437b86f62b6223bcb2908ed2b0e5618ad68f5b1eb44594b41971222ca300cb45116515fe300857e964b2e4445946998d3222ca547c6cd16dd291e5a088b28d431d5435049a5934a22da22fc45f11610afe08282be934f0044523420582120812364c10902161b224b8c35102320fac4c5489186c22242198c48f066107361ff81cc86e717dc592416b82d60dca404ca8f11650d561aa89a68fbf1b3c3ef475f8ebe25c210ec21b0439100e40484029757272c2584ba9957a206a5d3c46914e52e860bb8073031d09f613e82810d61001651c8a37000a255a5cfc2c906522452514ca290cc127ee29389fa973b11942254b9b985a302c60c421184221df25ccc67f13552e5e08b811504d524964928402972b130c31b4b9385aa12bc1af8890972319f42fa83c4856f0adc2d14421981630521e9c2c907a50f461e88420971f11941af844a971b1f545a3497f88ca25fa5c5c5710ce92dae35d85e70ae1202635e81af101123fe16488fe91b7277447046f1883622dc366834b0de2107a099c13511b604ca1c0c38115ad299e5338ad69643198c499865c8ef72f6c5904069814a233c32f80690ef516f62de866295a3281c56844579242115a529c36d06a6294a474cbad17011c8e3698b0e8dcb0cb413c45678a5e1254372445d985a2f0c5258bd9092a159c372445788ae0d121fcc5710e462ae21d0ca39146e2dac4ab4345874223a41cd433187f2117419881d506892e262fa87ad945e1eb25c3c86f11792e1617e8a8c8e472a4439147418e82100a002c00513b9224608a88908acf2c842b3852e95eb1b845b9477b83a62bd2310c6210c461dea34cc67f0d312e0e2468c8a8e8317cc404473b979e2f443a0873a96d32a444588aa5029a2da2284c9af0a11279659082c313c92e065e18b6c81a728e40698a3696ff28a45bec0a507892c2658481af161d2dee2208429031d2de605283c480db01b41d74af3807a2bca5bbc0cb14392c9e0dc84248e4715c41778723156d0f1e59384768657324c1e38c94839b123c19581cc963b0d4c2da8b1c958b03b45624b75916a00f459a4ac195822b5a5b9c81b12a6205a5b8c353162915be2b78ab896df091c59a4b6d97b22c825b5c2fd13b90ade15b8a8096d318bc2b84b6782ea05dc1354b65807e00f437d47118ae22b9a2f9c5710d7514662f987110a312d8e412881e96c32ebc5e14b5f8d762b225aecc1516b72f645908bfe85572f3c1558bd096b32b6c5abc0051419179e55b8ab902620be42f34b0995ce2c22591c42115ce2c8c584caf114362be45844b55982a277a5a9cb2308412d462b88ae715f1265e314895e84ef09dc45a41cd839a118246fc997164109de13b88df04e92d3e23280ed07f60d7c1cc4b4d87f62c52351c8b7095a24b416e84b3128a1a8c3634b4b916219f42ec45dd8bba22c21a5ca2f0506138c1a54b398d4e20ac59c489182f222425a4c60b07892d1e3e186d70f7d2d165178b4096870a0c288c5230a212d06341869f127a)))) (q (q (ReplayFast.packedGroup 6 0x27fa11ec3ef047914ae422888b0a5508f611e89be8fdb1fb4640c86d0cc924b6477892c9047170c411435b84ae09541ad8838982f13c460b4c5986ca22f21adc0f706b52c5e1218c50810b021414d435b84d60d6c58b496988e610a43a44737916e1cdc4b44c3d917a118c1a9874498471dfc03f80b889fb22ec27e888b0ecd2ed623f835304a527164e2829a843b182c2ff899a84170254105821c8d431b7c350444f917a2ed42274c2186a6305e14d85b51845303e07e80fb0c612c561038b148eef0d5c3bb46cb8fae1b2a5f6c04b09d205024cdc1cb13352e7608c898a94cb2a644818c4a91eb2e7445e426f94ca081c1374111825604444ee88ac85e7119417988bc918b0a0c27088c48de31bc445943ed87da2adc1bd89e1152223d455c45998b3222ca0b6c32d02d92f4e3f48bec942f19fc5e9492382e6248a241c363142d0f4624183d085570aac45b4c05987a22f24a9c953182d2e3e5c788bc971b1d4c5c647ff8eca1ffa514c0a514512ce643f8b38978b099c62c422183da08825c8cc051165236646c88b2882b303c456411f86d6047a19cc23d0829075619c81d48a17142c45e4b1f963e22f2511cbc51165076e0ed88b892a32e4445942bd857a22f222dc45b1179211e20e88468a5722f429584488ccb22f43a489510cc924f649e88b283df08e40f74931926218e22acc5591159094651188b2809309440244a898caa2a2232ec65d1165283e50788bc936f0da44db45118eb21442176c2ed1841309e6138afe8e4f1c9c45b4c7f803a00640984c7d8046007c0984c7b86a61a5a4d6c9ad05051bce5d286f3174531de4f1887095a331d45684b09807e02e2301c1d300550a6630188b2851f20c440d4029853200a414741f783ee22e243ccb09117921d643a8879119131ce20e881e8aef22e41018576946b31cc1238415146931ce37088b693df22f45b388d6935326a4459458f908627ba2c0c58f0b02252a638c207068923c61da88f1076131be41c8a7898d303146344c6d86b22352635c283157a28bc4504c2384020d125bbcaef01792b860d4811291f303b423788f915c1285e24b847f142d0bb6611805705d9171645684e10a7e171250ec8b90406218a0fbc1f705bd03be077818c818b28745bb80c50b6931a640a807b0b69275645c832900ea2f044eb82e100c227525e0c8b9065201d416f49598ea62f0249ec423127a0f12479c1cb01da2564479812c827f23cc09f49c9939222f2633c82b007a22d2632c8cf13a609aa4e4ca5512aa2722631c7ed117907be10b81ee989f306c3e48a3b0fca201420887950c52326c6458a07149631362108c2e986311cc2348748984f2b043928a66810b02141d5488f911e222c2244213989a0a6a0f8c1f1042512ee14d81ff09752a0645985ff10650f461e88b52869b273c09842c183f20d3215cc1d301790ade0d481ab056e0ae4160829a854f0a9c5404b2f80ea275a535c67f1275071653588b0832b07140ca495d8396168c02a80e703211b2e365895c8e8b313c45e474381c206dc0ca43758e8a1d0c1ba45f78bee2cba57fc61f11622a945568c268f9f2b9457f89868e47080c173432f8f9e0cba327c5b906950166594805917d5166e45a803d13c6193a235c46b18610f464c8861f155a2b04573859b0e460f424afc62912bd3186416881898bf22f423283530895256e33f895a82db1f3c194816c98bb01cc4f84c5b86a216d44bb4c598c961922407cba3101d28161b18a0497a717d41e24b0d91761f545e94b098c121cfa043c8af010e2b2a4dcc1cb13711e5e1ab85888c3b1d5c45d448d990a12322b8c60b14410f464c8861f155a2b04317857116122b7430e83d1161a1e5a62bc60b0789315655e82bf0505314e43b800498a3229c1f783e2925f22ec0f5892e9343093c4d040078cee001a526c48118111d164a3874506e920de45a88371499313e23f84be989b16d410a83b4989703ac1df839a934326844564c4582aa01524d0c9a1188a196c45e49f181da27c24d0c8ad1342311430488bc9343311445e87e10b9a222c45d42b5856a2682624c0e504d52b4e3a98ad2950f2a1c1cc43b7842a0eda623c0fd096d0df61be8190988b125c1ac88d49887085c5b3488f911e22ea40ec079103913de3ea84f69883072c5944bbd82e62bc24d9c5330f7526ae32982dc836f0a7415181b691b319fc4d944f7935613da156c5a3055a2a02110c221126223624d9c60707890d1e4678314836f06dc4d942ab96da2ef4155834715b62b2261fc6770d1130e60e98c38846721bc1194c3d96ce2e7261dca2d13f524ce4428a8a80ab168c02a829a8ab31564499855294ab22f43048a548a8f03ec2a34b5d8436027a149c0470525031e06380cd0535295e45e85ff14ad08362978b5d1851082e106820a987323e44f64c37919e0c6a619c08b031930c60db818c968712a45a1465f8bea19fc32f4c078242301a615c66b0cc506de0dd81b705350c7e1e5831e913f05d444f4c27829a2b0231ac633128218d2037c17700dd087e03c80c0841b083410f4c25837a064260fc341062d307651687ac982f131c2e1405580f20152609c04b0aa130460e980b88187071c0614a1995ca28645a9441587de1052607c67f0801047e08f817501ee1dda604c0f1077e0eba0aac1a902a9301e08f826a82ab) (q (ReplayFast.packedGroup 6 0x202658d8503197a002c57e879f15d22b7440488b30cfe26446158a669013289c1a78a6710122bfa65ec37b1322187a65dcaf10da62d7a65cc217052909ce0ff827295fb002c575879e930f2bac57e8986996f0c5c65ac343117532ce1f68add00162ba43cf4c5d95e2002c3d5879f0da62b745744c3f91720b242604c3b86aa233a568c757117524de0e9865c8f2303dc3c8480f901e22d233dcc750f8a28ec49b8ad087b310741ec881a867719ec19d80bc98070fac45383e297d301f423489f382ea27ca21fc31b087e0c5a221c43d08860c525f3c24309612f1e00a800d16ce317231cc04904d5185630a86388267038c0994b99812206425b4c0af07312d3e4568a2f17312cae43f8b2a965f081c35388cc8d97150c3654b0b8a4e1f543a64a9f81d6168c0cc4a7d919e2cba52cc14d1161279658589e516d90f2603e83c8943b1dbc45e480d917a11941a981730e891dee234849706c61152373cb6d0ef62b5440645f180fa14a227ecc7f0be22d62260c8b9066a28721e9c8b914b22d9a189c8ad11660c4c29e810902021b9c2208447048e1ac428788bb0a461db40b984fc86271b9c21c84450c16091c45983d311720c4c4598441088e182c1968b7f06290c4e45a8abd115a0c4c2878c0302e622ec33f899d14fa12da1e9c4c111661b9c220860b048e0f4c2208447048e2af417b841887a722d41e98b270cfe22b2260c8b30982005c00886e70882091c45d88ad153e10e4222860b0db60d94389841d042e0eac07e81730cfe12da54fc8b50f5e12c2343c6870b2a12da260c8ad0dce22ec12383130a1e22cc2208439088a182c0b987af046a149c33f899d078a130410d8229153e28ba189c8b30882111c3d783128dd3085c53d46e78dce1ba449c88ac939322f43b689c8959b01cc6204575802a07e45a742eb8a4e1e1a174c57517d213e20a5c2eb05d2052a49cc8b3145a1a622eec243092e0f8a1b8c371159917462ee89390ba12c9e05283c4962b10742078b72827f22f43ab8a56827b04fc09e4b0f86c620622f4c3eb0bd12b7e5dd88b7041e1edc59f896e952b07fc14d4a59866a07da154c2a9054d266652c88b48df7081c37d455d89d2157244fc88b17cd1ed63f385e48c27184c42547b3916a00f41f7832d04861afa393c8b115461c9464846918f9e0f1a31ec333122917ae4988681187d17a61ac8b148b030bdc55e454b8bd61aea2a4c215077a23c21b5c36b113d13be0a280e7164d10661948346878711941a98690841f1ecc3da8ad5178d068654888ad144a0d3c5338581041e28941a78a670b0222cc5b481a1115a1a0c30583c4841f2b740b98ae516362bc457c8b53161e266443b8005142a0bba0d0c1a1144a0d3c5488a670b022da44598a1507f218bc55182ef147222b4341853d0a9214fc0248b67000222cc3058a950cc50686512834f1522299c2c08b6906a622cc6598a1507f218bc55182ef115a1a0c305866316f225440e981a1116a00f4594832d07f6013c43989cb01d212920d0c8b70d9a210c2748a39146e034406981110d06182c29e85490a7e152c27787270e6212cc2f483310742164c31e85d70c76083c0d08c3b108a086c56f858908320f0a61dc94b0d5e22ea5dec59518752c4e5898bbd15f92f164c8862e952b05cc30c8a948e6b149c2aec7db0ab91cce2478493118d192628885b909e515d639a8733178a15d43244cb3801e005c5b344df916e1b3426f4cb1876a0ec445d81a5908a0692657c2c90a2532b641c86b099232ab45604b2393960cb41a3477d96360f1a2c0c17316362c8a083c103020e042c3088580848309043be4c239172153c1978c228b370084011801d08c63082252c0bb0d7e32420b1c873025a058c57b41178b36045408b84a4979b05a45e644f3916e1f6c2798b4297032aac2d14661916619fc3304af590862bd249dc6870a4e24ea5afcafd162527162e18c60913b17ac5af45ed916e2ee435a8b808b97210c52444f78be217b2239c6090e91077e2398b0305bd04d6456851d0aae077c3c340898112023409a44b981f6012c2e584b916e5069607e81a513f508be456867f0a4e13da108c5270faa08ba0f5c67f0a4e07aa05bc0cf016d03d607a889c83e707cc1084293916e127c20d8293138932ae24f8215052907f614e81fc83ef22e403e846903ed32a645b8bbb151a1eda2e5c04b083a172c09e4c81990222f2653c0ed15e5292652488b091a31fcc1b284fb11a113f633f84fc90c322d419a803d10c1329630489fa93eb07d41084815908a222c34846d18eae1d6c47a45a988ca27d211ec363047914be45b829b056a08542d4448d9176302c3628c15185a30a4525852f092a12320cdc1e90335126e45686830a861b42079c0f3076509d645985430cb507f60fe827484b3126c12c872a810f006400e8037010e2052650c0e5002e2d9c232805a993f22b43ed8414946319f45184c9786a624841cf4a7d843629f242ec2c910b920de26688369597197445642358eae08d445c408f811e2b2a64ac8b30cfe30ae2fa8c2a940322b429387d50cfe150c2ab45ed8bda28040984c93915a13a43ed86870a4e154a60fc23b183d32464f1871d06b9323e2ca867d123a24c2640c7e71901322645d86ad013d15ce2b988ba990f22c442185dc8e531ca400182ec8fdb1fb445e4c8389f6) (ReplayFast.packedGroup 6 0x237400243e1800e22d41f0854f115a24a426e803d065a012c2fa867f1176335c293815b05ee112444989ca88932ecc44d88cb095e11244478481191224722a7c54f1159177638889910cb22a444f48aa48a9f150c50b452d94da22b222ecc7d00090cd645a803d066a080c430890904d90f8645c8007116a118c10188610e7a0b245e089ca83ef22e4164833506d601f40fb88cf18810f6620783630bb905662fa8a2882832f14388400791760d4c0a0815b12320f6400387eb0fd20f6445d81410e7a12bc1788b431159001e16b81db06a6012c39e84af009233ac45b8bf3000e107459c880b0d2e05621ecc8bb0282056c62f41ed8bea19ac51486a7105626840f689150c7a0cb40a1870310fa091c3158bf10d6108c645b85f50cfe062c4948043093a1c54118416d975a1edc2998abf15ae1eec60c845c82870cb4353887f10562af44cc8143095205b40ac8b3883db20ac36b881882b71f9c4fe414186a617d445d882b009622e4164891906521ffc3f38b7f14ee245412383d9116e206429683e1117229dc194846305920d6c0a088ad00ea275449b802a82b307b440388030c821a9c43f85f5044219dc34085ef0a9e1fbc2f5400790561b342598821107620fc38a871b0a821e843d284ad02b2056c0ab87050f9a17bc4a38667000d335e3508cd68bbb04642ee4ceb84ae226a674c51f09012e4e257879091db2e4c4764ce797163332373c6e717fd29ce5568a7299cb182c2ff891898db17fc45e4ab5916a08ec1518ab4950f01245c946c7849e125c636414b91720c9c0a542e59172118c1fd8203064e0b9466e823b150e127c05a803b04f1116635686c688a7332c22c845299c71b345764ce197ee2cea66fcb6d15b108ce45c8757046509de41585c31031017602e8c1681633024109402d916a0c9c1018cdd05ca00b405882768fff21b43ff4cdd8406118c02e4cdb91720cd403a82de99b32a8456b4ad5975a2b5266bc4e31685052e45c820308c60b9402e814a99ab1c445c5413d81f6106c09e4ad595d62b52413c83b104e206a3f1c3610fc50b9645c820308c60b9216fc8b90406118c16f47618cda1d821eec36d07ba205a669c3fd0bc9133e1fd83fd099e22d24dcc26b114e26e2391c46f0e4520ce3418833152219ca432cad110c92b5e59d896515ad33360d7893e999711ec23a88c6981b1b146068c14999322cc2a18a468f3301f43cc4233846622e2619cabd133105261848c3480cf0524023806695d332ec56e87ce90a32eb4574474f917a2d9c285468b839603b41f581190d151b2641c8970840b22dc10288b511761d3c3f888b7040a1b2445d876b13fe22ca364c8bb0ed61abc45c82c9116a21443648bdd97ba22e2102c8b71866080c45c8ad111761abc1024c33987e22dc466874f11750376007889701b911e65d78478951b215c32e43ad875a246c1d841fd83fa22d253fc8ad0faa150c536c67f14d902460488c32921f1aec2f98a2b0add0c7e0b0831e8bbb0fbc2ee473b94fe1cec45a82a5116d0aee54682bb121d331e4658442997b22d414d849f1569304e339872715212ad61968c128def11e455a8ad717fe32f237ac6f50dee1692661c8b5039600f41fd84a496172a8c5854cbd990a313a27bc4f70be52b5659d8ad7053b2b545e14291852a242c1484273916a0a741394ca1878e2afa2e0c4a50b8200e454a4c8f86ca1a3262ec3290b412e060d585b5170123de305840b078919ce3398ac1158623dc5e2418b9176149c5e44185830a062c05c4c2b8b2e12ea09ec13d1161052e0a58870984f17d44f44c1380720d725efcb8b127e2b9c0d78b2a97bb0ca44314a739582053241bc46f14e51b0641b88b485631b0460942a7854e0ac42d142ad878e2b7a153c2a705591dee23f81730ef52f2645d87db013d2d4e5e285f296572bc42f949038cfa18c21cdc39f12060e6a563c609078902d65638a8701692c4657c8bfc869f0d3c5608ac311ee2dba585ccbf155a2b0c3938a9116dd29664c8871115221c9452c46918f3a1a4257ec67514621e7c65d8cc2882732fc2094ad797be2b5a56ccbdf15b11ee65ef87b894bf2f7456c420f94be083a575ca5f179125be4b7820e95d325bc5e44477962211da573cb1116a50fb61f68ae894fb0fb4575400b87da002a1bdc37b15d128c61bd8aea8ceb0dec00542ef85de19d235dc2ef0d7526461778ae68ce72644339461f9322187a1a7c34f0ce512e625c88b0845f08bc45d435b82320d6a00ac01514f90bae28782ea826b04d445d4923985622ca462ca3111651dde00987768bf717ec647487b945e2312425cb2b117120d658588ba8ba31744458437182360dc21e1c3c31179084610888ba83bf21ac0ef47ef90f620d211ac76504691e461a9892285570aac46f473d822a1e421ecc24707b1156e2ad88ac8aeb1cf445e4521802215d2083c7ef020d05be2908607109503d60b780f48c5f003c650420b8132082a1fcc8ad0bea0fe4335865c87f3220450a89910c3e0dec4588aa3155a309c57e8b1b06f217d41e389e9197a2a4431783f895ff22ec3d186ab0a81261e58d8aa507da2bc462e899106f22bfc4c346918f3e1a42662c6cd0d19330e1e383788d231a441bc4987930e0f1a2f1c8430bc5172e2e588b0998321c409c4cbf869e187a65ecaeb15ce1ae2533c7e70d29))) (q (ReplayFast.packedGroup 6 0x13e02788bb116e037409b8ce308fe32bc45c404f8666037445b8bf31086013c003c0071175013e45d80dd026e22e423182c9116e338c22781a117ee2a444f08381146232ec3be81590cea1e7c244820f0a6630d46518927009e2e8c5d685ed02f222b2003c0a5000e327a1bfc8ad0a4e1562199c0dd0d2a22da193c8450ac90c86199832d0d81096645a8ba309b9088645c82c9047e336c59140dd9176037424b813683b704a463b413f8092159a06ec0dd026e22ea06ec359027e103c63d80dd03b62acc1bf898a83b705cc0ed40dd881e11fc07d88c304ae09540ed84af064203720edc40f18f611fc1c18454827f22ec09f8497026d04fe09f832682871e9c28a81db10961d6c31e413f917622dc0a1813f115a1f6c288867f0a4e21fc2fa8b2f07b222d441586cd02ae154c0ce8259115a19fc2fa88bb0b1608845e9880084b312f4021855f08fa2114446888501fa281410d872b04b213e42f78760827f22f4445813e828722ec45c8143115a12743ea81570a25050e45b88bb115a050c45d88b7115a22e419483d9116a1b3436b8543014a29e40ab825704aa1d3c45685f51116256c34046d79176055c64f41438286138c29f8c9e863b0ca41648a77063a02941a1449d917604dc194867f049e22ec1648a77063a02940ab8342833b067436b4043916a22b429388b70fb6010c24e84bd0daf24d43774681915a22dc64f853d014a1f6c29385590cfe17d4021849d097a1cac49a85690d5e0d2c4eb82f700ea31ba33bc5ed17fd19b62a1867f0789159e44186e904d5123645c8bf517fe1232289c8ad0a861052193c8bb0d8e04da16fc6810fb105e65fb8cd117fe306c62687c91496159c33f88bb0a4e17d445e8513181621142408c1503d6191c61481130e5100b645e802d009f08fc45c83fb04060c9c45e82c908c60d4c48c82df19ba013c4e58b9701c605e41d1464395e21b4c588464191da22f2016c2c907f6118c101835313ce00b2315c8bd06aa225c61e45eb9636283c50d4591878220022c6cba3116a22dc5dc86b5168913de27b8ac889bb2eb42f644b990660e02236caf10e81117650d8ad488a70a841ae442f86e618041ffc7e90b390a7652f829d15b10fd6081810516810f861a98b1507061a5a1eac84316e50d2611f834887a711940ea84ba82b32ee445b8aa102b10e2624f806705350d2601e83fb03f22cd2190c377071109263f987f1171108de57c899108ba1c42118cbaf178627920f6c46514c907562328a98830700f419681f901d2233c252417b98d21a5a0bcc85b0b6904ee58386511609043e011802105750436086810f0e7504ae095813b0e7505b600c801b057505760a68a91142a0f4410785330cf62b544408ba2800f001c09b88ba82b32cec5f18ad482af001c09b88ba828722f42ff89c90fd904de45e85ff190104be568888b125d021e0ae870080a322e40ba82d107a5001e0038087116e0124028817b07c10146003846d010e22dc30588ad0cfe014445c8b27173d014645680070cfe182c59388ad000e11b404388bb0a22014445a86a70da622dc024841b029a187c5cf812f122a18f409b88b50d4e21fc415860b034216344a983531002050c1e08a9b01fa0ec410b8b66826f04dc0a3867315822a445568953154a0dcc0a1413788da021c02888b50d4e22dc097863d105604dc363846d010e22dc097863d122a001c30588bb115a19fc0288511173e22d4353887f0a4e20ac20d8157152216344a983531002050c11083c1153603f456783b111de18dc10d82dd046e07b20abcca3025e021c45b846d173e2fd400388bb02b6334436288ad00a22e8c33f861f0cea2bc436987ab00922eec61a860b0ce628c458987b102ee23ec44189b1181607ac477873b02d9051e5188b130ef904de0ae81570df104be0038087116e01241698b6680d31aac16e806584422ce2028c1f7009611b404388b7117608ec01e83f9115a1b4c02480070c3e1b140ad8cd102f20144465815903a619ac548867314622c4c3be806917ea0b240ea82cf11fe10641908b9706820194097813707ea051a0bcc23b02ea12c20a3c14708a501a645b8c0b054a2eec0d083d9194619fc61a816d174a01a402888b7047600f416985eb05f62e5c032829704c204ba034c1ef00d1021e0038183117222b427483ff116a021c47e8179014a32bc3668ce311ee046425c417983060ffc003808702f205ec47e88b508da22e46378ce3195d021e04380070c162dfa043c183115a0ffc003846d11720b2445d8b9f14ee0d241ea82490232103c5f684e311720b24305886d085e1f9c5c88c83126e021c17b82308693001c23688bb030622e445683ff116a2e7c1648ce30493149c33f88b50d9a24a426e860b06a6118c28989b1090207ac2a788ef06921c5441d883f0f0e09244a3866d0cb90ffe0c181f68463275463741d587fe07520c1c00702e621fc45d80070c16060c45a882b0d9a1a9c45684e319ae14442c287eb0b222a6c1a9880101fa0f04411841d0e420ecc4228230830722ec0ad80070c16012c4568cd70cfe149c17b85eb030631044658159079a186424045eb85aa12bc4e5889a8a9f07ac496447d8c8611f2236c007115a182c34c43e191061ba444b40078a9e0f8400388b506d622dc11d8049065a12bc0f78346889328545b7846d154a) (q (ReplayFast.packedGroup 6 0x4f61a983cc826f138c4714043916a22dc36687db0a4e010c1c285528267220464a88ac822b22d4366811505b9045e66886d315e219d43d58a3119761ec43db85330cf62cec55f8147078502c620d80b0822b12cc268407585aa0d4c1f58b9d081e01d41ad80f7085610d41d5820b0fc501d61f58839173901966688c35181619ea016c02d187e22d2016c065117222b402482c906520d4c1aa81150c5611fc44888970bfe217409f8c3b005a01d4301865c822b22b445c80651176149c33f85f506a60cc41948b7f126e2e7c2498115111610cc6078132822b001c45c88ad00ca32542fa867f1176149c5bf8a25173e124c49b8bf71522278458d817915fa0b241a982e5174628c465d83c712de14cc50a859b0a0a32143638ca3029a118c61a8c7519a204dc51289e115fa28c465d83c712de14cc50a8af108361414651814d065230d463a814b022a2a945b7871114362eb457586f7022e1af209bcbbb026e2a945c2813d142a22ec293867f0bea22e41aa835300920cc40a68b1b08c60ca40d08a1b0e7a11342ee826b0942069451b8037044104f656a8bad189e2f0c5ff8b6d05f2007c1a9810d02560aec48e8a4c826f27845188cbb078e2afc57e896f0a662bc46428b6f0e22286c56a8bad189e1bdc5e182de822f255c034c5a70225019645c8065092e124c03488ad0cfe17d41988353065222ec5bf83c5126e14f422d86f102f501a65fb88b70d6a2ee430f8065163617d4456801509722bf43db8533146232ec1e388bb0a4e19fc24b8ca30926001c1988353190a22e4231832916fe24dc1e2853d022a01a4219888b0de2303c63483b2822b324c4218813117e133c60b406995220534552814100d1037639b854e80d314145fb8c3518ea33442f5815903ee19dc627406591720b243c883531172118c45d82c913623394456867f0a4e18dc30c865c809f104c56040158cd61972003c8bb000e037409b83190092106c02788b51056019400a8897115a1444034811512262064576836d07c21d1208ac0dd117604dc00383190836013c45a8065115a14440348aed117604dc18c80650092005444b847f0c8101a636d8abd0b8616141454065800e013c45a86a701ba20ac5d183190c3e22ec362887f029a04dc65185f502b63344456851112b219fc61a806906522fd464a842f07ea2c6c4c38a9102f22a942e18bc5146201943888cbb0c86286c4b78bad15aa14cc3e288190d9a2af45dd85850af62f0c1a9880107822b3c60588ef18321cec5b6848c80d322ec45685270cfe013c45a800712b2144408b85f50d4e20ac18c841b10fe04dc034891307ea170c08a8abd0b0a15ec5938353100203f418d83c10a1e0eb45678b5c822b22ec06e804f116a22b40038511022901a6456867f009e22d445d800712b2144408b8319009204dc0ab831d00d2045c45d81370632013c45a8007115a256433f8157009202941a186b106d612ba034c315027a149c33f88b512b214442fa882b026e0c5c18a8143196e143c3ad84af0a7e0dfc17b8b430b8606740348c54827b16042574117915a037402788b51176001c288824707ea09da08ac3f504ed013e18c804f115a045c08a85430cfe24f208bc8bb026e005444888ce822b22ec00380dd06320cb401e823b009e04dc456811512260c6c20d8511027a045c20d818504fe0d720c2c353096904f645d813706da1fa43f58a7b145e1804144893d081604f208bc82b05162cf440c4115917604dc1968a871229013e456804f0a8619fc49e404f8bea2dfc45d80dd026e0ccc4898319181608ec196831b1636187c4568c9502f228c465d83c7000e14441fa85c3186a149c33f815b19a217d401e82a507f201243628ca3126e2c84040828517762b7c0278ba5157e2f843dd811517ea2cec60c848d11be06844498619030a220c240844c822b24dc01e8115022e07f40ed88ae809f14442e1887f026e1a9c1b4803d1056167440c893d0db628bc2fe82f7009d0da613b86ed11a50a162f2828507fa20ac1384333915a19fc19980a512790cce18c823b117604dc024836b09610c6600388bb01ba22dc45685110cfe149c3ed8319115a17d400388bb01ba22dc28889370cfe2df401e8b29031232541fa88730b86334a18cc8b50d9a09dc29f84e30aa10a2e353882b10fe164463d42878a661f12003c007115a17d434c41f7975a07dc5d1414b85160a1c18d413398d20eba003c0070fd61fa45a088ac802b0da43744007917604dc00388b905920ca41b5879903f6233a003c00711720cd445d80dd026e22e40038b9f0bea22b44158493091e149c33f804905920ca440c859d048e2d0417b85850af603f40a5813304d600dc110801485bf2ffc35e8b6d02560e82110c8b90592118c1a980c513aa0ebc08986470901052e1b481fb134504ce194859d126e2d0417b84a0822b00f408a804f926e128a016c47f083601241648891176a18ac1a9813f0426110403840079176037409b8007091e124c45b8695005a22d445c82c910c20fec66d814b047e272c5cb8132805b037445b882b0d9a2062003c8bb026e013c00388b5117222441108860800f013c45a8333116e22ec06e813711720b2419485f5000e0c6428788ad0cfe149c016888b05be18dc0ab86450c7e0dfc3da85bd0ad62092016c8b5005a22e20bcca910ce5) (ReplayFast.packedGroup 6 0x61664d81848b07326c1c04581975e2baa28ccca30a310676651819c83ef328c0fb44679946119a133cbe104cd15d63dc82668a6714cc133456d97c21eea2b5c7b90f75159e3dc87c480eb01d435c45658e221ae22a7cb6d180113ce18e84f28857153c215455f921e13aa137c94304dd055e011815687330e6445e45538cfa22ca2a8c66d116500263ee800885230a4445b4349869222d22a7c04f14b114ee0278aa50cb2296429d88b0854f0f1c34882a68a772e2c0a64515914e08f226fc4df0505144e56887e710d627fa286c353016114260ff8b1c893b16e4531432384760c8c24e426f84de1dfa22ec5e70d79013e027840a8807117420144eb91622a9427544f9881a300a279cc170b6a0ff437d834489d705345a944df8b2a14ea26cc8bd09b21cfa26ecc33116905065e78bd10a2e05042c189ab119113664aa873887a3187c3398a3100ea1ae41e38ad5167611741e844d180ea2be2267c7eb1031132e43a82c488431b6c40c43cb884209a2155c0ed08ca016c1558b4c83e307c41354399892e0d6458c40af87e60e641cf80af07960a6a25eca2b022d12e600c801b052512d61418a2d0b2a24c211cc8b7042e08e414a44b1916e32ac14d44a38e660fcc64b43b78b6a0edc14d44498c121a620cac2bb09d606c40ca42ab952a03ac36c839a853b22c456e861f06f6102c3e78af115ca2be45518a91178a11245dd8abf08262eb45e182ab05391286020812c893b0cfc18b448d8c1605cc4fd44818ca218ca23ec60d0d0d11c659d8ad7021e05b456d893e872f11bc1cb441395ba102c5728aa311622a445e2841285570aac2388b6c88ef1b341ea4471821e04ac5b5445d821e04ac2f3423184622ffa22ac8b110861742224cbfd139e10d65fe847712f215bc2f9442b882610ac67389bb022d10be45888b7160222b2215cccd08272bc457c893f17b62f7a205c61f18250fd645e888b0eae1ce21f0c8bd111613ec2ba4259916a20c43b88773098d00264438008846308c412c40c9819215b21c2c1db08210b7e65182de8707238451989ea8703328c31442d9800e22ca168c32d122905ae168803305b1021e48f8935010e05ac284437f916a1b344bd437193621d9a1b4c8bb0ea62324344888516190d6e52580dd0ee90d0e5828ac8866711944ba431f9086137a18ec3fb1855001e00388ad0a86285a18cc14d19210bbe0bd841085cb30540868b5a809f053402742df833a326c213862902f50aa62828288850b31e414242a7977222dc3db8be312dd0a2e5568ac28513281c3fc4285940e3232134cc1b185d099e60c87c68493306461742218cea1eaa105c6750f3d002e005879e83fb1e743cf41f7999e20120edcccf0f2906766688804830b3344238417b99a21e520aec07f0a19017602e88b8825f04bc45d415780362a7a00ac0151165051e3cc88b882870aa4153414184d2099c3a5864b0b06155209ec00f0eed04de1f9831e8267309c459411780ea0bba08ac17506e1037666c815880eb19cc4c84007917622b400388bd01ba22b40038075117503763f085ff07ea198431288d080eb22f42ff86650c4e1972032c845016100b65488672800f22ec4568007005a0504507404390861cba003c0430c3e2c6c2fa88ad192a12e457e8133174628c465d83c712de22ec016814119a2125c6518c0b000e14141a98c850d8a30d463a806501ba01940038353117600b43628c850a0a04cc60588ad0086325424b8ca302822c6c30f85f5097228c465d83c715fa2e8c4b780750092118c1aa8b67089903765fa85330f7628ec3f2895f1936322c5038a4b185a306456a81a108ca113203accd1174622d461a8c75116e2ee435a8abf17c21eec51d87e512be326c6458a07149630b460c858d14be2fd42f68463175a06842264065917622b429385f50cfe120430c8b208087302c0998ba3000e0d4c0a688ad0cfe17d445d802d0d8a30d40218a291636187c512866b152205e45188afd19760f1c4b7814119a2019445d85270cfe17d430c848080cb32bc5fa853300ca1b1c6048ca3089219ec388845c80cb32bc5fa853311761b142c68065027a01d465140438086012409b80430092037421a873d095d037645688bb0bea21140f58043173e04cc45a802d0c7a045c0998043108a22ec45685f50cfe07ac00380dd0ce62a4445685f50029037630f88ef0e762e7c5fa86c71946302c5d1802d0d8a30d466880dd17761b4c578861f0cea1eac0038043115a22ec2fa884503d6149c33f84810c8e044c00288ef13f62e7c5fa86c71946302c0998ba3116a00b428886c5186a1f6c3668bc9191204543578a910ce628c465d8a25135a1ec458d8595078e2a940ae4137826e0dac2574137973e04cc45a88ad005a22ec31e813706a60f320a0c24913f904de2fa895b022f144451f89fd046614fc26c84cb0db6230206eccd10da62bc433a87ab146232ec3d887b70a6619ec59d8abf028e317a021cc0b02662e8c45a814d117622b40168c35000e22dc3ed8117026622d445b86cd117622b43ed85270cfe17d40168845090207ac04f8c8901ba191448e883f10761c540214117822e1b343ed85270cfe17d42888a3f025e14fc09b4117995e2fd409e875b00ea2a4c65188b70d9a1ad45dc86c50c3e045c3398ac115222ab43ef8aa509d2210c48285fb09e5))))) (q (q (q (ReplayFast.packedGroup 6 0x45a138c3fd18ce1afc34a88e104e20c8c43942d9916a2994252803905b10c8e073871c85b3267c1e9428188ca2f1a045c08b173104ce16c81331161001e00388b284ff0d6447a418588ca0e6202cc6e300b1056e4598007116233244564141916617fc1b2829909ea27e2079c56d12ca15aa02cc185114a0a0200ac0f31166001c4588015116a050445e85ff0ede19f40998b7f0cc6074c01e83fb066a016445c8a5714a621140364141990a22d407982a5002a22cc1fc8ba5000e2a8c4588b1b12260b5c16a82d3059222ec60588b917ea1b144568a251992183461a814115e232ec5c286d3078e28544b789b30a2a09fc45a803d17ea22e43628ba511660fe44b789b3115a28542fa86d3000e22c46648c35144a03cc11d8c85054a2c6c43f815b02c62eec55f8b3b07f614143ba8b7505be081c4ef8c1516b6265449f84d113ba072c3d18c2304de1894514427f98ea141451d87e504fe0674208817b0b061b8c525877516762b5455f893f177613443ed8a9313b909fe45985f50d3e1f844fe41639162210c3508b36828322d401e88b3000e22c44568cc9002a244c079823b065a291c0528323062e307c5da835306620d740b1805881e705044598007002a22b445888b710861cb40794141916a22cc00388b1115a0cb4341827f007a22dc45e85ff07f62e4434f8539126e2df429e87e1191e1a3c0a08a8e84ff22cc00388b10cfa17d445b8843002a22d4456872d119a090c07988bd150209fa079c8ad116e0b2445d88b911ce14fc07942818b0a176213ec5f5143d072654888b3000e2a8c5e2861b081622c458d807519420f42040cb5b08061b9a00ac8b3000e22c404085f5115a130458d80811166001c55188b508ba0a04512860d19760f1c5d286d311622bc44568015152228545e28b0b046e24fc42883f912de30d415285f504fa22ec6058485190a1b14288856d03920a0419a41c997ea2b543ba8a4b092a13dc60588bb0d8a1b4c58d893f174a2b543ba88b3115a22d461a82a511620dcc28981c9070913de63a85050dc61f942c18467082205ec29c8a3e898322f434f85390fc222ec23e83e0890b0a0445c833484fb22d4140845d04760cb401e83ef092e09c448a827d0142028c2d58349162d1176459800711623324456412b95e22d6c373810f02561172140c8b3000e0a0412384ff11750f6e34687f113b50a0645b88b3000e22c433e85f5116a22b400a83fb16ea09fe45a803d065a2dfc49b814083930f5436f8600802b22cc2fa80148103130404086a51175020604088b3000e2c944584163850209fc0e484f6828322d41fd84a50282058a040c081101903ce45b884309d217aa040c8b3115a001c45880a501e622d42cf832d09821f843478315198e10a445d88b5007a22cc052800711621a0c2ff866303a6020414c8a230fc22b44437800910c20fec252826f0b3a165a1ebc28715f628ec52587e50dc606742c185d881e722cc00388b101e60f5c07988b3000e22c424b836308fe2efc34f88ac87af22f42ff869f115903ce05288b50b3e0cb412183150982125c45e886f116617fc1eb83db0c3a12140798cc28bb305ec208459f9166001c4588cc91159130626088b48b372d841bb8b3f16b5016645a80590a3b22d4196803d04762b8a27fc8b1116e210c4568bd5166d075e45b88b1115a13a445d87db114614740eb857281e70efc07941e183c213fa25ec4ad18450e0651d838081d319e40fc89a680db03a41df806d025907de59d81f6822f24fc25e8117127d157e3e986a8822f17f42af81168acb176449542e58bc2174a0c1cbf515aa0924299818284932fd456a899517ea22e43ba824905ca167a1e5c5b518e107de2cd8b5b03ed084e129821283ef0f2c0fb44d188162a8c458865909a101d62b2807518fa259c002455f822215ba268c4d113762d422a7caa316de152c088855e846f08dc4b38b50838722b43eb81c284d32bec606826889fb203c2a742eb8afa0baa11bca25069e08dc45644f7924223c2228c10f025617b427b4169927e13f42fe403b807605a4228400b8c36002a314c3ed0015189e53e800a8c370c6453e460d8b1629f22feccd50bf733345958ae68bdb043c0b68ada85bf292c5c182de8b4f1dd41e586c50b4d164652585908bd7192445b4591892a16422f3cbb9116e15ac2b68be3132915d657889108acf134449f4393943226521c0c775182a292c4ef838083ef28ec52581f6870b2eec5258995092a2d6c60a89df0b210dde23c86e685530ddc1c9844a8513159c54b857483ef1b8c14481f6850b0a14154819d0bce1042118cbb9046107de0fb85830709179e0bd85050b0507a642181e887031b8c4528c99070116763d287a114222d8a1c0c7fd0702167216fc49505bd177666f8b5b0b360f2c0c145a797ee2d6a2cec51908ce1042213c4670a32109a26fc5c309bd161664c85848b37302c2ba4581941e2ba226fca2d09bd1426284829a85bf1ff416f442b8b022cec3ba8a4b092a2d845ad8c1513be2e0c3fe819d0856109a0c1ca3b1496060a1c6c8b1154a0e322c8cb830ffa0674208842b82f614142c1438d829a2492177cadd0855060e3718289030a160c1774141916a038c1c68182821b043409581408893112445943198c3e0c64205458b961632fc5394381993a0e022c2cc9d0c35) (q (ReplayFast.packedGroup 6 0xc445888bb04de0814456830d88fa28ba181c49705ca00c44598609117622b423e85150002276a174c00f0022095c20c426f916618240eec67d078900c624b8031049e0d8c1f589bf155e1e4204dc1dd0ab500ee42c869e806300c4051849706ce2e4a018c173013622cc01888b1116e125c45684e905d222d400a8243065a0c54216803b01360ba445a8243092e00c419683150cf2120c45c88bb115a22dc45988b105ca13a43418ad11086117c0f48c87095a163c42b884f10aa2a341e284850b5a14f424e82f717ce319401a807f07d209ba01dc7b307de2abc421845f00762572174c031115a22cc45888b705d218441fc8367060619e416a89b8860705cc23f8363092e25f2174c8b7006222c445684e9116622ec3ed82050d060ba451786cf085d0ba645688b3116e1f6c1028a2f150a0a0a04dc0311162046c459867d158d00c624b80310022005c5c94031823e125c018800d172500c6003817301f6103c23f8363092e301c41c826b07c600c42a3809b0b4611941be42e5801a004c0508be6822b22c408a8a0b01fa0b92160c55f1175014645e88b900a2235a117c8ad03d608ba13ac8d91359078e1de80c50705078623289b0838726540d7411b9166150c45641199166015608c88bd0c12015445887931159046602a88b1115a1a0c2a1811b023222dc0e181e1108622c445b84e90fae1a0c2a188a314921b740f183c48233125c08c83eb08ca0d6413a860b0c12112c55789be84eb015445887931159078629188ba82e3233c0154157942605c40ab4197916a0cb4661418581da20da08dc11b117a182402a88b10cfa06143de83c4830b046c45e88bb0eca0a9c250874d0456015445886090fe61514212411b83c2046c08e80551162056c24b8281114e00040c28a830a8a2e4c0cb418583c2056c14088a700020d645578055116219f424b88f5030a0f343058845078a251448141978b2a065a11ec49707d60d641f1841d01da11940e588b10582270457985e10b9e174c02580fd005e045413541e183c222ec24b811900aa22c4456849b0a861f5445b84150b8a012c01782750c0a28b43b18001047a1d3c45a8b47117109d645680550f2622c20f0c60900aa22c43c988ac832f18242508902805f0474051802e8233046412788b700aa126c4584119823222b209cc0fd05d10466186825504ae0154458811911721d3c10e87928233130c12788b7048622d4187830d0606095c36588bd115201bc5c7405580aa22ea018c0a30061015608c8007039601543b48753117201f419488ad14020e1450981390c161a6209cc8bd117211a403e84970396294429480a113a9015608c88bd092e015409c836307b228d445a88bd115a1f5433f85270f7e1f0c45c850b059211a430583708273150c456411980aa182425088ad14fe1f5433f81e080ab22b4003854301da20dc08c8b8d1171007e00c801f0042015208cc8b5007a1ecc00a81cb07de046409c8871032e05cc13a88bc8bdb0fac0768b6912ed17ae1b68b0e8bb32a4419a45d595462f5a2d5c3ed06321f3a1eec50f04db22ec29384ad148502ce39280ed116a00f4653832d116a0fec63e8ab702621bf40ff824704da242405988b710860f722d2cbfb12e9167e5f4826a83bf29d405481de828f02a40a3459d8f121d4410d88450b6a0d4c2c4459787fa20c455588b48b1f1d5c4754585800e2b74512858b1222100c0a641af95ba06ba090cae7127e048435d41e191761d9429381e0855311945c782a917410576293853d0c0e057405c4567915a22ec2938b4f145a24ba27dc4df020613d655e84f489ef0b5c3a989148217042c5de44f5920221ea22cc6af03150a3e418828f131a28444a14451896611620d7cb5b08a2166a08bcaa315222dbc58588b115ba104c0d78116885f22c445b8843085d13061ac824f11a9129601a84a4843322c42c9863b04321752239c94d0b491116422888b0785022e04580eb07350f8626489c4833f22ec398870b0e121c3c2a087a7033d0a9e45e84a110f106a60d488bc846b1f3c15341a9894211ca0d1c8b301df22b41f081a31162182433e807d090a128423780910a5201ac2228b7f084a14e43f0873f1176128411a84fb12d211f459884d1035203ba1f0c3e1034622c430487f10fe6276c45643e189820f840d188b10cfa18242508bb506a62c9c1df8b9f08660ebc45d80fd127622b21f0c1a3116218241f0853911590f860d183e1116106960d283b087c3128430487490cfa198c31185f707c222ea268c1d3144113060ad8609034622c426087f10fe6151421244c18c12068c458867d090a01f4250860908de14a4048806b088a2a7445d406b80ee01ac0c64445888a10e41d741a3915a19fc304848508de182433f800700fa130429481a301d606340dc889f1175130625088bb0a4e001c03e80f10cfe182424283bf075e0db4618865d01d6063461c81b90c6d128644588ba890b074c26b4425916619f41e2434d86f61f3c5af834d1921053e011801f029e109222ec8b903f62f72201ca25115a2b742fe893f0cb2048609d8c528063095c090803087f322cc34f87e10b1d0cd6339891116a22b7419a8bc48443088410586d315ba0dea1e8ca2b139e159a1ccc1cb006e12844704385806e02da1b2c46f18b50cd60038aa286471bd462041179522) (ReplayFast.packedGroup 6 0x10f4041806f0926123c0e9804100ba22c445b8047116e106c0b9804906d60a04562830f12da050c65c408381f6106c622815500420eda037c05d116e22c4024836b1725017623f804102e62b745dd88b700be2e8c45a803106e222cc58d8c350d06321401d8713083a22ec36283530a0a094c2a4846512ae017463a807103a63114065801917ea01bc0418c0b05aa03d455186290a0632a44d98a3b0fca285455183ed02da31fc20587cf078e2afc59d877514961b8c2c18427193222944ef8c1516b626542fe8a250cb1032e02088b706520d541e4807d01ca05c2038c8b30c12198a037cbf506e2017463a804108ca017c45a803100761c4c20e8353116e152423f82530a0a22ec3628c8502e62b745dd8ba3163630d40e98c45003231fc0b6804510a6213c43488670c3e0dec1058503195201bc459869f0a7a00c429c8493091e0104232805f116a0d4c01d88bb0e2620f4420841d15a211fc0b988b7106219a4545857914220c1c3e88785076a0eac1dc80fd0752252a037ca91050219cc07a87cf15460f1c5e28abf0bfa2cec4ca828716b628ec13487e514961b8c2c184670822146464c88a513be302c60a405d8082119402f88b5006222cc01d8713083a0d4c45b854911762b440b9886b10560ffc3538421135214040e981a713b631140838003006e03b45d384bc807722cc3f0803a808b22cc30484250fc20f8a020c041065222e443788b3000e22c42ff842507c61f844564041915a22dc45985ff000e22c40d380f9008222dc022803106e222cc00388b100be22d41ff833106a615e41fe86d5148e1f842ff865d034e01bc10d875f117622e43b582c9173e1a6c249820700ba291433780cb019a115a022c0311166001c458805f116a0d4c0008a470fc21c4c20e85ff0cba1a0c0d383ab008a03f425b88ba808322cc01880071162291c3f085ff0cba1a0c4ed804106e200c445985ff000e22c44ed82f7148e14f429c857f00be22d43f08713107a10743418a230cba069c45b82470626331c45d830d08fe01c400388b10062017c45a88b3148e1f84389883d108210742ff8683144614f432e8539053226dc10b81fb01ad01c60388213000600dc2d088b904662b443e58140808320641fe813f08fe22ec01888b3000e22c402f88b506a617fc4ed82f71722291c3f08713107a210420e865d03a61a0c511853d0a72069c14c88b701d2074c459866f0c06010401b8189025903a610989e3006603a4257824b042e297406b40f986e210cc21b8914808b22dc45983ab01f203a4109866f004a0114148413f800e22c425085f70b2a1852074c1d313c600cc44b807183a6278c01984af00e209aa06bc3ab117203f45688689028215ec3e5862081170c3445d405f9166182402f406f86e210b4214891480bf0fa41b88031065a22cc02f8007002a22c40d3806f0fce178c1ff868f116e10fc2218341115a00f40e688bb148e276c05d830d1536031423f890680df017c00388b106e222cc0d3832d187e11941a9806f00be21bc56880071162069c018801509a60c8a037c8b7047622b421f8683068216f40e680ed018a0e6a02fc46500de2204074813f01ae017c0d587f30fe21eb4456405f81d204fc0378c3f116622ec2898371065a110c45b88ad083610fc287846501ae0fa402f83f90116127c0d684330162011c14a821b133906b61b8843f116e22b420d850f08860c5421b80b1008e0a5410d899c83570dc4018832d08860fa402f8a6710be267c04585c0827f2dfc45940e980de08fc122830e81af0dc4196844702ee06aa037c8b1034e0d4c018806f00e601e403e807f027e22cc4588c3f07f222b434f865d0fc219c4334868f01ae22dc07488ba835705d42208bb0834f029434f88ac81d303a414789490dda1bac508878a81d330fc459851306a60cb40f680e881af00c4347846507d20cb45338531133e0b62037c031116201bc20c846507d2111c16a818f01ca3192037c06f048e08ec34788b70fe60f6c456406f86a61064458813f06e200c423283e9065a01bc0b9847f0f22063c0c9848f092603940d582b7119e30dc06b87e7105a299c1c8839518e622dc13c80390425035e1a983e9065a069a037c35306e222cc2328c3f07d20cb4250867d16fe081405e802b13a610fc18a81ed01ae2d9c2498b7b0326017c0728093097631941f8806f037e2e520d3c1a7035a02f401580d707e22e0220cc13f116622c461f83f9083222dc45d878f094219f422a8564883319e40f7413f87d204fc20c88b100620a0421782470476272c45b82f707b622b2217c13f07f603b41b888b3065a01e45bf844307320f4a20cc521081f0a0423289f318c904fe61f87e710d60f8a07ac0f5027d0fe65688c3e87d322cc0e988ad0c1219721f1c8b30942182443243ad98161b145aa4383806e23ca1bec32d07050dc622488ac861f0a041b5826a84f7106c5e7816d057609ec2da80f107590c0e6228af081d3127c23280e906ba274401c8c49105108be4568a71117500c60188497025d081643587e710c9051e0a382e0825f001c08f82810d9100c601888b2810f22ec4568543045d00c645d8031116219f43048359092e09bc052820507d6021c458811b04dd021e5cf8303049e22e445a89bf115a2abc293847d0a7a0c3431e8b2d025e2af434e8086840b))) (q (ReplayFast.packedGroup 6 0xdec5dd8505054a1b146058b1b17ea18bc0c7807f014e02ac0b78a15146e09e455e8c6b009e07fc45083130d220f1c3db89b301c212e420b8c5507a50386551854b033a196406e8775149603841048b6102862b243718bcb18ea1aac15f402786d622c40138bb7116617d422282050c3218da013c0e306620fec01e8465056e072c0c8847b0c5e1d0c09682970dca009c0468a94815b025c0528305023a014c0518883035a0bd4180821f0159001645d88cf014a098418288bb115a149c45988b9023a02940028c9f0e3211145e44005860a04740a4830100a60012130c8b711ce22c41b541c787ee071a0e8c261036e071e0e88460815b00540728465056e064423d80ad031e02ac1ae81b707ee1182056c0ad038e074422941ad917622b429388b30cfe0bdc45c88b70fb6327c2718445040a06b20d7c8bb115a327c27187db0a4e19fc1838445035b2f24357856681c3321458d8bf51172141410282df15e206bc0384075916619ac32f40058146220c45988ad0cfe289446788bb163602941b588b115462c2c306800501c20f1c3e78add0bea158450a8a9116de01d2070cba3163628941b58b0b1546189c28188b911761b146058bf5041e26cc5dd8ba3190a22e445d86c518162fd406e89950eea06b41b588b112a203820d6cb5b00e2141427c82de800b233c1b58aa3116222b429388b30cfe2c6c05281ad000a072c22282050b26120456241ad916622b433f8a2516361b4c2fa8561127e28545488b6f046e0814578400583962b7455188b1144a22b450a8117033a1c9451b80050806029c2dd8574833b2a8c458865905dd05ee37181438fca06742c1817b08210386198821f01c2072c23282b70c5e11ec0ca411d8c1604565bf88b2805f00bc456867f0c160f1207ac175095d025e16b8a1c805f00bc1b688bb116603d445d875b005e025c08a82d50a29045645d836d023a21e207ac8b905920b3408e8878805f22ec01783ef01ea1d6c01783391162154c01e83ef0486072c076814305a612bc16a8aaf18a227dc20e8114828722b42228339116222cc26283950d3d03d645c899b0a5606b416682cb01ea038c0a18738805f04641968243001a004401780a318a20a3418b4395835621e21c8caa51162001c65941db954a22c40038add07d905ee0ed800902f5015600480548197002406543818cb622f2186c30d117903be07788bc80a3002402840598012016215cc8b30cfe0ae426b426f84de22f21b8c4a111790d1600483d6830700240c142df80120b7a199c0090b210c8e004842a862700242c0419d80120672142c00905090c1e0048a0e85db227c45e42e580121d3a10ec21d11790b6653388bc857b184c45e42b780120f0a14ccca511790a56004844e851f002461e427f801227ba136c6091179094e0048c5e847b0024602423380122e3a111c0090a15087e0048b1e8427002415e42058012283a0e6c00908b506fe58188bc835b002427641ab8fc222f20d3c00914a1062600486b282e3196c45e4155939a22f20a2c8891179050e34988bc828300241e6413f801214da09cc0090899047644588bc820f1fc445e40fb8ed622f207cc76d117903d62fc88bc81d31d7445e40d78012112a066c009097d026e3f988bc80ab22f424b8243065a22cc45b805507de00f41ec850b117622c445c867d013622cc1ec88b10cfa125c02a82e5048604740b1823c8137026c45881cb155e12bc42181151099026e04d8314819709fc45e409b814a239a04cc7db115902565ad80708117001c56e4071875a22ea037c1f50b6d017e23789d880bb22b428d809b0c6d002645680090fe61fc44598a2f0cb501162c48345012a02645cb89928083072c1df8c4b028a162404a830f172e2602018c8bb18160bb4133838080130d4c02f88b50062002466288b10d9a010402e805f116a00c40048cc5116201040b986cd12e6011202ec697066626d2022c00715c2280c1de8044808300c402f88b500121b342328041077a25d440c404180be22d4018800908ca1b3402e805f116a22cc0188009198a22c400386cd12e603b423286090942072c1df804500f2016c0c684470872018c020820505c501060188009008220fc20e83bf00be22d44598cc51162001c366897301da119430484a106d6072c5bf85e507fa20bc1c188f316e20a6c019820700f2226418784af08ba02541f1833b0756219c09c8aa680bb25d440c40458536334c1c1404180be22d40188712807719fc456400980820a04459805d0c1222dc0378003011601bc01b80031166017430481a718ba22e445688bb116619f401880710c12017c45a803b008a256c44f80090e2621a4433826d044620f44c4408b916201241b5841b061e25b4257821708ba22ec01488ad12b60f72037c353008203b4018828108ca072c459805d0c12017c45a88ad00de22c40d38425011622cc02e860900de22c421288ad00020c3445d408b81160d4c232805f116a00c445982f70c5e28bc2da89750af1022e1358033010616d44ba85790115020e44c821e80df22b41a98041050222dc024836b08360c3c257896d042e27d4459805d0cfe0104076846503961824034829b00b610e41d58c4711750176456804100ba22e403e8173039625fa02ec05d116619fc038405d916e0174458847f008205cc0e9806f0852) (q (ReplayFast.packedGroup 6 0x44c0de80bd117601ec198800705020d4c23288b3110222d40e580ed003a0e0c5f2803707e62e5c0228001000e072c01b833106a611945bf860b0c0a181c09c897f01ae2af44d68ccb014e0c2c45b8067013a269a022c0bb1996050402283bb05c500c62da80af05360114037847508f608c44558049116e2ee42c688ad144a134c55f803102420e341bb40bb864a031c05d41b1839603b403e899b0652017c3058b7e82270c4461a800711022e8c56e8a9113c20dec1058b1b0a0619cc3e783c712de053403d820515e20cd4020806311761b14642812f06a611942828c7510ee312c49f88511816099c51d81430dc6292c3ba8ad517ea284c0e84041817a01ec198800705020d4c23282af05660aec08981b119960102188c881116a018c45d88b312b222b211bc03707962d920dec00700f60d4c44088b508ca02f4183806311761b14642812f06d62e8c56e8a9113c20dec1058b1b0a0622cc2828c75059212bc5fa8c0b009222dc5dc86b509a61edc11b89b3078e16343ba848702861b8c5258c3512b222b205ec00700f611940e580ed00b602f407a80050066020a05ec007039603b403d846500f2063400c8021037a016c30588bb116602f418788ac817b001c03d80ed0396119402d820500f206340d98019004206f4305846b113222ec1a988b302822dfc05e867f11590c3e33f852702550b8e2498331094502f649880fd08121ccc19280bc80f722cc262806306e21734083809b0f5a22b2031c007039603b445c809300fa11bc194868b06ca063444c806305c6001403d430986762f62183c3fd12ea0e0c2da430580e20cca17ccc750a0a0d12005c0071546002a17ac7e918ea32140bdc50502f5079e66f81e684cf15b413386c519c10bae08c8c34851b0a3400a42d795ba2b6c2d1846c858f00ac5bb428f91720b1c22e413b86f60d345af813b12f22a9418f88b6851b22ec45b86cd1166001c27f420d85f21ca410641f78d0620b4305817702ea2d242b885390a7a074c51e84df00021b5463288b483bf266c30581dc83a32fa41408962834719f425a406b8a5210ec218809100d60eba0ccca090285051e5bc802a8127068c0cc8093028e22c416b837307fe18044564199834622e41648be905021174509826a828f22e423182c90652001c1b5828100fa072c0a380ed08ba2e5c171838b031a09ac031803319810366003804916ce266a049cb1b05d60a3409981791522278457e8007154629f457483c7116228545e286d3116617d4578815b186a31d416b8bf7115a077c49f820f190a14140fb82eb03a2068c45c88b30bea09f40e98b7f05ea0d4c249846306620b24194835500fa03b45b3819904260b8c17789d700c6024c06c828e83ef22dc5dc86cd0d6a141c421868d0bbe2a840fb822b132a1bcc253428f815e231a146c2f5034622e4164828d051e0d5444b428d85ae0bac00388b1116e1b3434688ad000e22c445b8843051a22ea13ec00704fa22c2180ca6902850bd650988b885d7068c45c82c917d20a0422e8a1304d507460d188b90592117450982e4834722e40e881a28403041c04d82ea83a3041c04d88b3043a1eb445641a3917207445ee820100fa0b8c459821d03960b5c0d188b105ea001c47c42f5917222cc10e82f5115a22cc33f83c483470ca44598cc5116e2dfc4eb802b03462bba17ac8b903a2072c07688b111662f741008329043a22b405288b908de01f4003818d0cfe00ac0de82ed11750bae2a282b683a322cc50e88b9043a0bac16582f703a2041c3d688ac85df180c56542eb942622e216bc8b905ae00544cd88b885af22d445989c30f5e22b20a3c8b900fa11a41648329028d0b3658d893e857f169440d42b7898a00ec1e241c5916a22040e2405f88de00ac05e889900bd0ab655a82b7055a131215bc55111590ab6156801d003622dc3e988ad082a2804271894f12720df400083110612028c1a9823c855b074c12841a785d60b82009c013059211a424b8175034d0a36003859884c3125c260412f892e04ba0f4c1e9116104960928123011a1bf2095c84508fe18da040c081025507de0fb80090bb905763ac815c846f2a942d54231800e0c3a10fc82d0b2d082627b8a4083bf19cc11b41c7867a071a085c103021506fe0df81df117903ce07985e68347068c45e41e78b4e22ea0e8c37110f106be1ba8014835b0d840048894834b166c118419f85ae28720a4c8ad0fb6236c2ac411d80a605c208ac70d033d025604a833281c7210c40b881b022a038c45641159176210c40b822b09aa22d408a823b134a22b208ac3d510862fec26a88b503da000440d83fd065a19f408a860b16ce13445be84a4822b210c5fd84d5116a205c1158465187e04e4422818b1159038e274884301c61a7c46c825103ce16c432740e38cfa14fc5178a2d0b2a28842d685d681c326145b986a1145e23642dc40ad8f9e1a4415640758d9a20c440d405386e20e52017c1a50769001600282d31166131408a4005800a0b2445984c50229001600288b3098a0452013c8e900e1001618288bb115a149c459867f119e0bdc45c80a3023a02940a482f50602014c17d8097110600140d6802f015a06bc01383fb0396029445988bb11720bdc0d78c85035a22b403a80e508ca064415b847b03a20a5c0258415040a2bc45128cbf15ba) (ReplayFast.packedGroup 6 0xed205ec8ad1176149c2e2867d0216027c254822b0acd02ce459806f186a2c6c28280a50f5e291c642807a815f035c3d7891480832c6c04982c91176302c5fa86c5136611c4020408d96362a444f08aa3157232445188313078e22cc102867d15ee2eec55f8af1044212244b7806d00ee01bc61a809310560ffc2678c850f5a28bc5a08a2d03be2b7445d8c0b0bb217542708bf50bf61b144d989c708e226542c98775018d0226459867d00da01dc07681cb08ca0cc41a9803d07f604b44568af70112072c1a981ed011a20ac1ff84cf0f5a2d043058ac48113127c13c81ff05362aa40b28167052e0d0419f8ccb1242325c09c897507fe182c26789da80db03b40e5833106a622d400a8349065a00f41fd812d081e01e4044851d047605840af835d00da0a7c66540898692072c00a88b5110222c4207807900fa0814459867d1522278456e837b007a03b41fd812d15462e9403b8af108ca01bc61a8b1b06a6141445b8bb910860f5416d8c7501660c743428c910bb60d34488823515ee0f1c5138c0b190a2dbc2fd818280ef081457880ed03962a444f0806f186a2c6c049824701b602bc0a988b3040a119436686d5145a02f4458867d0cc601dc30c86d51166024c45d81a30a2222b203bc6cd116e0a0403b8bf506aa284c2cf407796362a444f08add06f6119436680bd15462f141458313078e02b410284131776024c06e80c9115a081458d84650d9a02f450a841317762a444f08add06f62a8c5e2828b06260f1c06e8af101be119405786cd017a22c436a82051166054c51689db190a165429e8bbb1636104c0528077039603b445b808901762e8c4ca8c5d17ea2a444f08add06f62a8c5e2828b06260f1c06e806f186a19f451680931176302c362852703461dd42028651018d037e58280df034a2b24512854e81bf32140378c35012609a4038833281b722d45d28015069221841968881007a0fec4048add17ea2a8c1ae812d0d7e103c5e2804d069a01e41458adb078e04c448882cd12de21442f98ad515920ddc23c826905123214182406d87f600f403640c98a662a5c14340c7841a0cca05dc0ed03960cb41fd812d073202342844089814a020a03bc281116602bc0a986d5145a1b3445b80a501da072c232833106a600cc03b80790c5e22640dd81b3095e09ac4eb8217064a101c03183b9196222b203bc6cd177600f45d18205163611940578033017a22cc0a986d5145a22c4209899515ba2a444f0837b15462f1414580ad06260a7401b8281048e2bc4049835300ee049c0948ab7066a10d455f828901122eec45b806f186a2c6c04982d3136e29740fa838f17ea0b5c63a81a5147609a45258071050902261358b67017501de05782810112048c55b8033006e2c740e88bf50b6a0d4c01e8ba31522278456e837b040a22cc0a986d5145a1b345dd88b715e22c6c04988b1154619f45e28c91190a33542fd8313015a0a7421a8aa1132a0a24063807703720ebc09581c1096a22ea063c06f186a024c15d8b5b04d201c41994089806e2c7401982051166054c36a8a2d039611941a98089053607d4118826b16ce02ec45840638e66018a05ec8b706a6002205dc2f7027a04e455e80fd108a070448140af848e11944598353014e1b3436a86db116e28b404780091161029e07681cb08ca22d400a81c5065a329c01e83fb0c1604b402d8125158901be053847b00de22dc0ad8331039608140578ac5017622cc04988bb12b222b205dc8b5065a00f411d81b706b902be459809311761d4c422860b010d029e053846511660d4c09c860b015e22cc04988bb12b222b2057c48b0389023e0ee88b280df01bc45a88b3012622ec4ac88ac80df056c05380ed03961194459809306a60cb4440803d07f622c4096867d10862bd416d839b0a421a1420780790b6a023c00185db00de0f3c1e2862d0581029e05388b70dc20d4c0498465104e22b437088b30a861a6446c867f0fae094462b86050cd219c409c884503161d1c45d8a6f06d22b4c1268734814f0d4c0ad8465116622b433f854318ae04e4422809311761d4c46c86990c0a296c4ac80a7039e0ab41288669106a08443ea898f015e0aac049854315a61f04293867f04762dcc63089c5083a1c5c26483e50d6e0ac41f38a01019212c2057c2fd03da0f8416e40a79166024c45a88bb12b222b204ec049046101ee0e5809311761b14605846515ba266c5fa89b31476050c3718a4b0eea11c459d8911021e05b4181406f814a2382031cccb028100264598031000e0a0420d836b03960024024896d122608c410b89a713ea0e3c1c3838300c5019e18788ba80c7001c076879700d210c45f74009800e00c4140836b039601244b68231095e085c4d38009070e0112004c0090551011630588bb083600bc456404194761dd4642819880630104003807b06a6220445a8465017a0c1c03188bb0d8a32141028af1066204bc5d18add152227841bd820b1636140c459850518ea053433983350f9e0f1c4b78311186a044c0d88bf50062037c06d80ff132e24fc56a834516b60ddc4ca8ac91776134c2754031800e22cc03d846506a6081405e811303622fd41888c3511022e8c56e8a9113c20dec1058b1b0a06285433987cf078e25bc0a68af1066a010445a8307190a0cc40978281039603b42828c750062)))) (q (q (ReplayFast.packedGroup 6 0x5d40bb8baa8193116445d40759102006404980a301420d5c03a88ad014602841ab80a501ae028c05083570126037406440d7916e106c11d8047054612e411c82ff05f608f41c040758b6a035c20d88b701ba0b6403a40d7915a028c05083570126035c06f80e101e20ec406d83b281c322b405180a106ae029400c80930536032445d8005193e138c06082f701ca20a43508c1c81bf035c05180a106ae006445b80df01c203ac078814f01d2085c1d840e981d622dc11d88ad014602841ab80a511020cb400388cf05ee03245b38139042602bc33f847b091e0bfc21188d905420a5c4f6804b01560d741ff8c6a81c301bc45b823b014602841ab832d00320a4c14d82ff05f608540f7834701ee0ec206fc8b70476028c050835714ca0e6c14980e505f607bc46740dd915a029423288bb193e19fc5bc80639176182c3038605027229bc03140db8436018a060c9cb0181035e45680a508ca0e0203ac8bb06e2024c26285cd013600c420e8075116a006452082f314aa299414d821f083e16e429280930ae61e0415e88ac81930324456809b020e28bc0b840c9812609b41b885cc80df024c037820101d20a9a063c4690be1030644181f0817b024c262837102e206ac2e640b39162014c13740af86a6028c00281ef0479020e164832914ba06b41a340798d2a03844c28811145e09d2031c8450315010e33f82ec80330064456402198ea05ea00cc09311760064520811c803319fc00c8007051a22c4491802c803f22c4293867f0d9a07a42e588430966165402186af0d5a28bc0cd855c803311940e580791176149c33f80210032007c4f9835306620a04076846b13e220740c688990c1624c409581b301fa020c031867f0396007c40e89310b2a28bc1e24063916210245bc80c113ae00cc031408383960004467826b0066020a00fc173003d02563628b9a811b22ec605826681130a0c45b8c6b099a012c37f82b505210206257823280ff19f42e9406d996a32dc00286b080d722b4293867d0a7e13842e28cb7000a2cb2011c023003618c4319860b1849018e19284af00c5016e3148b1b0a06302c102852701261b145788505186a0ef42da834d0262000c1e38c9112de24444d98a3b02861b8c525877516762b5455f893f177628343ed8c8880af2fa40e5809301da0a041e488b30f5e05ac4b68a1314ba2d9a016ca471166029402d802d08ca0d4c5fa832906aa1fd413e85f516ce18640338138805b22cc232835304fa17d430c8067027205dc0ba896d002a22cc1a98cc908ca291c29e853f040a17d413e861900ce04e40d0807704ee31d458d8a9113c200b457e8a3106260f1c2828c85014a30d40e5804100ae01e45948ba312de2b541438a3b02861b8c5258c0b0ee9016e4598a47012631b45c381ab0cca22ea026c04100f22a8c4598077039622b402d8a4704fa17d430c80a5165201ac5d18bf5152227841028af104422c6c28188b300ee141c5dd806f186a291c0bc853d0a7e28545188313147a0f1c4b78a251456015c54881c9009901ae23288b306a60ca41aa87f511762d9c187813880b701e445980ed03961194140862f00b622643d780c1061200cc10389b704d501361e882f9132a0202020c06b00820cb45d1806d01da072c232835310560ff44ba808f03aa16d401b812d115a22cc33e80ed03961194198835315ee02341cf85b5155201340b2829706820cfc64b406b915a01041968ba3152227841028af104422c6c2818aa308ca03b45e2828b14620c4c1e3896f012601dc28388bb0d8a0ca45fa8c0b13662eec55f8819190a0cbc03681cb00de30d4282807f15722d4423887751496125417a81430dc631d4353808d099e1fec29a82fd13b62d04256860b15760b12020caa300da2a444f0820515e208842328b1b06a622b45128b6f00820d3c3068313078e1224047807e808301bc4568205116619f4036807703961194049835301122bdc020803f006e00cc2da8975057e2064377841d00d622b445d8527116619f40cf8913000a03d42578a61102a0bdc2e2856704561d32035c0af018e211405e850f0a5e0c6c05280ab148e01aa020c08917462c6c54889e115462ae46488a3106260f1c45982050cfa01bc4568af717762afc5788a2516de2d44110848912de01b403b81cb08ca30d404983530a0a032417e8877077e24fc4ba88bb0a4e02544898005008229840ae8c750b8a09da04ac09311761b1455f896f132a302c2b588b3190a03b4232833100de30d41a980af092602cc63a83ff099e1eb45178b410c16077c109819517ea092404a40b3957e25bc0378c350a0a060c0598c5c819302245d18b1b152227845518ab9192228c418983c71166081433e806f115a2bdc5dd8abf15e20884244896f186a024c28282bb011a31d405988bb18161b141338a3b190a050c3718a4b0eea2cec62e8bf4811f03b40e583fd12ea2f342da407f990a0814459867d00da01dc232806f186a2c6c04983530a0a141c40d881917762b7c420883d0b7e22ec60586c500fe211444281390c1606843d7808f0cc614e455080f30a7a089413b85ef18ea08dc51d8c5d02862fd41ad86e280ff22ec293867d15e203b40e5846501261234535863315ba266c0c78ac50c9a195c32a891100fe17bc2b785fb154201ec63a86a70ff611ca063c1391886) (q (ReplayFast.packedGroup 6 0x22cc45b8013002219fc04986a1078a181430389ac804b004c45b801100a222ea00ac53f0a7a137a009c8b3002214141a98c85051a119463a820515e22b7445b80931636289465f837b004a004c00a40258272211401988b1154a015401f8a150b0900565dc88b7116a1ad458d820515e2289465f82211746140c3db80110d9a0a3456e837b115a321463a800d17ea22cc0378c35012622ec60586c50fb613fc4d9803114760dfc0108a4b0eea16341e38b5f16ae04ea009c8b306a622dc008809301ba22b445988bb0a4e22dc3ed8011012605d40bb89cb06a607b4196846500de0064009835303da22cc196860b08ca124c2478b2103a6078c1cd80ec80272eac00a80350026036c4708829004a226a02acaa50631014604986a1115a01e4459403f8022024c45d86c5181622dc0068bf5051a2b74459806f186a2c6c11a87cf13660f1c51d81590601004610280108073058c4594011802204bc458401591762a4c64480971361004600a8363092e21140a082d305aa0044127840d180500de45986710cc500564568011049e103424b8363002a0b541698c02802b22ec459810b0a4e00441278497002a00dc33e8b2d013e00e424b860b019500e62e284a90ace24bc043822f044e08a426d89af123e24d405284ab05a21bfa00ac49711720b2400a8845027d005600888b9115a22ec459810b092e093c29382c9165a005426d85c5065211a403e82e10446182c0f5857d0ea21d8c041403784c2004200ac8b30cfa172400a8a76802304bc0084033917622b4473810b019228ba008c8bb116e003445c801100aa125c04c8243065a007c019811b062a025c54980128067004402a860b116619f41e2401f814a239a008c011117622dc00688b902c622ca008c28d003e23ec30588bb116e003445c86c517ea302c5dc88b50d6a2c6c56e8aa30c522e8c28187b713660d8c64288b30cfa2bc40088c750a0a0bac4bb85e9108628ec1e089830fca00cc45a828d15ba2a8c1f688bb0d8a22dc6058af10ba212b401b8a4b0eea16341e38b5f12f211445e540378a0a321445d86c518162ee445b88b50d6a0a3456e8aa30c522e8c28187b7136631d451d87e500b21b3403886a316b625e4205839280672a440d089e1132a0d345ad83c700e23054124849100b1007e45a88bb116619f424b8445092e0d8c45d88b7001a22e436886cd1086075a008c8bb08ca00441ac85ec802b0294472806c8023125c00888b7002a0b4c16a824f06c610346014015892e004445b88b3115a0d8c2068215077a00bc3058252802722cc45881730cfa182c19688ad11ce149c27480a50432035c01a814880230044459800d02c622e2008c01104aa095c1b18497023e12bc11e4011892e25c2006c353039601f419488b3001a22b433f8011014a004c29388ba80270e142ad4011865201f40e5802b001b00440e58013001a22d4366807d08d222cc00c8329002a22ec45680b9007e007c45d87db0a4e22d436680931056266437787710ef21e0c3c4816f0e0e2f4c5f9401f806213cc458801f0676158c649401788d230840e88c4a802b073458d800d1746004454889e115e208842818a25069e28c457483c712de22b405288b50d6a3214459801300de30d400c80931176302c3ed852d11ce2d644588aa5000e0dac0a68b6f15ba0cac46785f30bfa2b244288479011a079c525849502862e0c038835509f90046009800d116a11a404988b306a622b433f87df00222de4009809308d2003445a88b3115a1f7c1a9801700220dfc03e80331162001c01b88b30026003445a80150d9a0d4c00b88ad040a1ad458d8ba315e2289465f82210a06024c1bf8b590066076c5af83c712de2a944588469142a1614428808d11761f6c2938c0b1062321403e806f186a0064164832916ce00e4459801300de00641648329122a106c0a5824b03e610c40424039977226540f38a4b092a008435381fb05ce1ea42ce877117f100de09c8b2100ce074c5448192806722cc009800d116a1b34071401786a600dc00688b5116622b43ef80130cfe01f423480930652005c05288bb00222ccc51481d3016d005e03e83291166304400688b5115a1f7c0098469012600445904015806622cc456835301460bc403e84690026024c1948c1116420046459860b145a04e442280c8801f22cc1ff8c1c801b22cc009806f0592005c006800f002200545914017802e005600988b3072e00540494017916600e400b88b110860b940008b37117500e603e84691166004c00c82c9065208fc12282e50926123c1858039047e0914172801301260054459403984061c8c1a983fb073a02d406280be8027046445682c9092e0ba419488b308d201f40098189108a1dec14a88bb0c1605dc33f878f0a4e07ac6568c6f014a14b402e82dd19121ab40d34017859200e408c849706c60ba40288339002e09fa01cc03900de024c1648075002a249a00bc1f9116e0dbc00b8011092e12bc1208141115a086c422818a807301bc00c807d08d20b24196820306a601d4391892706360354249848f07f60e7405a80c5124200e40614015802a125c45d86a108c61b3441584cf06a6018a00ac01510c1018e45d878f117622b433f8a2f0f5a018c2004015802a08fc1228b671335037e56e85fd0385036e008800f001a06040bf8c6481af) (ReplayFast.packedGroup 6 0x1ec5fa860b065201f45098147002d006e2058a250026106c1a9828106d601244b684af04d6085c4fa806912ae2854027400d8022024c45d86c51816081457880011776002463a88b3190a2e8c009806f186a2c6c18980ad12220f1c4d98abf147611c400d8003812a22ea000c8bb0022002445988b5000200c445888430d9a0d4c00980190126119433e84d3057e1a3404785b50b9e01fc001871909ce1c7c2c981e5095a12a42a04001802222d436688b30026024c418837f117600344588b4b108619f42568001012e045437785af0b9e1c6438f854080030044459820511760034458800106a6024c0f08032801b000445d8009002222cc00e820505022b740068bf500260b0c1a98c75190a2e8c037801901260dac0248231095e020410b88ad03c2011430f805b00662a92000c011116622d441886cd0026024c26a878d11621c3402482310dde000426685b3145a00ec331401d802222d4418800709a622c200dca4b0041003e009835501b1002600788b11176002400988b308360d4c0248231000226dc10b8a2d070e00bc4564009801e22c400d801306a61194004401b96362e8c00783910a06076c458800715ba2a940088101142a0c643e783c712de22d436d88b3020a040c009841b012622ec3628c0b0d4e20ac642806f186a006426380250c1622b451289ad17762afc01f82fd1166041400888b50db622ec0818101135a2eec00c80131056024c353800f1162106c4568027145e149c51280250c16133437784c70f962a9450a8319000e096c0e78251018e006c287801d0cb22774116888d1265007658d8ba3001e0e4428181db1162001c56e87cf078e25bc6058011012622ec3628bf5136622cc17e8c85002601bc61a85fd04920ccc102807115e2037a00dc00f1162001c012860b002222cc0828103115a28bc0e780c7116a20ac36d85eb04260404635894104a2024c26686ef04b6206c00c82fd009622ec4d68bbb00261a9c20d80270a4e289426387cb154a285418c801b04c615344238a8b147221244428659093200741ef89bd0ca6081431a401b802222d441588b30db617ac00c801b05fa040c0808105115a31ac025801301261a9c00788b10836009c5178a25099a1bbc1908aa5142a0c64178855700aa0bf400980111166106c0378659146e034c088836b01a21554257879b026e1cca02ac01d09ca26f410d8065026900fe15d808904ce086c10a89570a7619640b4899519be1dd42f5833300e22d6c5fa858708d209641938138804f22d4266810102061b6c082834b18fa04c410a8088803b2c6c5d1800f0722140c0ed88b1000e2b743e783c712de302c008809311761b145fa89b30bfa33544ca801c804b041408187ad1159007658d800f03b622c40038add0f9e0f1c5d18abf0022024c45d86c5181622cc642801300de30d400c8bf508e21dd4199807104f62d6a007c011116622d400e803f117621140078027004a1b6c41e88410cfa20ac04980570f9a1f2c3bc805508620f14331842102a21bbc4cd87f7035e199c19b85ee80ab0ca400988b3002201bc456806b00ce242c4a3805480af009c008803f0202040c459867d012613740a883c4804f22cc2fa80250c1601f423481cb031e03b2012c03f0202041408188b3116a009401384f511590096008800f107a22cc45a801d08fe210404980590f9a1f2c3618bf516362e8c578861f0442140c0128bbb0cfa211445d86c5181632140378c3500ae28c457483c7157e2b7c4d9805d16761dd4525849500c624fc4ca8b5b00e214145c1814280c711fc57888b312222b744a380671159017600880930f961f344598013003225ac0868ce880b3004445a803f0db6024c36088ad0a72009e5fa8c0b0022024c45d86c516362e8c459801d08fe2bc430f82210a060094548867314622ba41e38adf13662eec55f847508f6246c642801300de30d400c860b0bea2b7448884710eea292c24a8505066211940768143001206545c18413004d015e20588ad0b8e27ea01fc011116622d41ff88c5007e22cc29e88ac807f137c03b8276801f004445a800f007d015600988b3002201bc19482c917d21e6a007c055002222d408087eb001e22b202ac011116a20ac40f403f90561c4c3f58ba8804b004423b88b4803b004445a84770039008e459801100de30d428282de803b007445a8373002222b41ff8600803b015400888b3116a2c6c01f83c717460094005850312de0d4c23281390c16081433e85051776024c45d86c518161a9c642801300de30d400c8bf51366008c58d835308ca04e41028af115ba015c00888b306a6119409c81a10c3e004c00c87270162302400e8957142a28940274057922224fc582817d00ad008e4ca8ad50eea292c24a8143170601c45ad8bcf17a205b428b896b05761d2c2da87a70a3e03ac1d780fd1262008c0ec864b0ca622342f784ca80af068400888b303ee22b2005c1fd00162b7201ac035116500b6003802c802b22cc00a88c480ab22b4008801300ad00fe01288b51166004401f800708160c4a01fcadd0f9e19cc54883ff115a00d627d801511b1009630f861b06f6022c5514013917622b40088093002622dc35081cb1166006401280a50a7e14f451785c305ee179441588b5065a2b344e5827102c5009645b8025006a091c36680a6806b))) (q (q (ReplayFast.packedGroup 5 0x22cc03789130636143c64288bb115a149c00b80110026000445683ff006a22c40f7800e802f072c594801700e6072c000803d1166004400980190126106c024836b1106030413589b704ca097c4398181030e039c066829b0712211402380cf013e08e438c8558802f01344584015808222c2001c013000208ec19688b3002201bc489831b0a1e005c00880930026000411d88b300de22ec3628c0b174a202458d800915ba289465f837b0f9e0f1c4b789b3115a149c64282a5186a28540018a1500022c6c0048add144a32fc1bd87cf078e006c44040039162058c2e28bbb157e2cec001833300e22d6c4ca819d022e072c5f58a39022200542b4875515fe0b7417e81968037004404988bb0d8a302c0008ba5101225bc4d98c85116601bc00982a5186a2c6c0288bbb157e2cec001833300e22d6c4ca801b1166004445d8013115a149c00c80930b8a005408489c50452027c4228ab50a19006e5528585040a2bc200bc013000208ec459801100de22ec4568527065a244c18d850f144a2c2c2c5834f154a2a442e2804906d6005456689608017004c000823b116600440378bf5144a32fc0048add06f60a941968093163624545588c1f003a00440098001116601bc45d832d122a289465f800915ba0dec58d801b0f9e0f1c00588b3002200041968093117622b40048a251636008400988b3002201bc000832d122a005a010c03d0396057401088ad11620ffc27d4021942a045a005c00b1776005c00880390125002e00888b3190a01bc0098001065a24541698c1f012608ec45d8209115a29843628c0b17ea289465f800915ba0dec00582a5186a2c6c1bc820f13660c8c1a9820508ca071c578803d07f6072c076800f02ba22c450a88e1018a0e8c0ff802109f62bfc1d08bcb1139008650a8009040a2bc456e88b300220004512801916362a4405d854f068500765d2801d1166004404988bb02c600440098001116601bc1968915002d00765dd801b0f9e0f1c55f8b3b000608145788911190a004404988bb0d8a302c0098001054a2e9440487b7136622cc0378c350476006458d802300e22d6c4ca893f160a2c1c43b860f036a32f41f88272802f0b4c16a80170025006e16982d500262894585801786d618e2007c09d0025003600083fb06620d4c1968465039603b40ea81e3073500260088013000208ec45980071162006409980408003004c4598011115a19fc00080071162248c01640018002006c56e800f17ea289465f837b0019000600d8add116622b433f80011776004400483530a0a31d46428ba3002601bc61a801916362a8c1f68313015a0f1c55f81cb001a) (ReplayFast.packedGroup 4 0x11c0078485057200dc4188669003a004c019802b1612243443182e104ba143c103806101520a6c01a88b70d9a005c48b404d9166006c024832900fa14f429f800b0052011c007801d002615da025c8b30016010c45d4049917222ec0048046807b00f40094047916600e400d404182360102000c0010179011600080b280870004021404180020ada01fc001061900f6000809a8077000408340398002014a01ac00101dd00ce00081a8805f00040df402d800209ba014c00106e1009e00084d8804b00041fa402380020872010c0010531007e00081aa803b000450e401b800205c200cc00102a9005e0008144802b0004631401380021732008c00101f5003e0008c58801b000407c400b80021312004c001148100160008a4e80071ce4000c0010006001403e81cb1651001600180090002004c16788cf17d1000e0028003014a0024459801100260004456823b065a0064232800b1226124c24787af00ea07bc4588015119e073c07285a9032202ac0db835d07fe00d2005c001015e004a002c003014602841af84650026000411d88b30022006403a81ed116222ec00f8005015e07bc17f88cf16ce0394066839b10520e9c1d280288007000c0068001065a004c459801100de124c60f400397ea002c00880031056004c000823b065a)) (q (ReplayFast.packedGroup 3 0xa4459802101fa002c02180270022003433f88b900fa0ca40e58b7f078a14fc01f846f1162003c04884ee800b22cc0058001000a009445d4001802a0d4400180ed07d6072c459800b16fe005c4598001006222c401688ad001600a400f8012802f22e419484f100fa017a00ac0291166002c049803d002600ec3d688ac800722cc0058029115a000c00a80111175005645688b3000e22c4005869f007e22ea001c003117622cc00580430c2e09f2000c0011159003e459800b0052009c00a801d00660b8432e802f03a60b1a000c04d0092012c45a807d1166006c29e853f014a010419480010cfe002c014801908de) (ReplayFast.packedGroup 2 0x22cc0008003117622b40498009008900060008005117211bc03e8329051e22cc0e583670046284c0ab88cf05de09ac16589d4800b22ec00188b3116222b400480048007000c45c88bb0012011c4564003800e000a002c0390059000e0c28001800222b400180051176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000000000080040010000000000000a0084000000420200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000000000080040010000000000000a0084000000420200060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000000000080040010000000000000a0084000000420200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 58, 86, 91, 101, 103, 156, 170, 183, 230, 235, 250] 0x4000840000000000080040010000000000000a0084000000420200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
