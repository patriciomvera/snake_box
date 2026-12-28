import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61d439833) (leaf 0x126645274))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xc3d802fe)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2102202402803004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12e82c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63cc59873)) (.fork (leaf 0x19226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023f44087d)) (.fork (leaf 0x14227448821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda19422825) (leaf 0x134838)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd2d9e33a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4781f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x131832)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e4748b9)) (.fork (leaf 0x12e25449883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13783e)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcb58f240)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f725e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c1380)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd95ab248)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x2023e478881)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf1ddc256)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xbc5712e0)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11fe38270)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc758730c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfc5f13e0)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe25bd24e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2dc4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11161b434)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e42c839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x107607262)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x110a1f)) (.fork (leaf 0x16a2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xee5d5254)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11b806)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1388c0)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcf597242)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4b81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd260)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x116e2626c)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdc5b1360)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844f899) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10ce12266)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5702e)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf5de4258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc05792f0)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12363f272)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfb5ef3dc)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15623c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe05b9370)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e43b869) (leaf 0x13666527e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04406)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xecdd2254)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb5563234)) (leaf 0x3543a85d0ae1582ac5102a)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11b62f26e)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 117, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1be35c678c7)) (.fork (leaf 0x1111a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11562326a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdb5af24a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844f89d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x85)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf3de0258)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11d80a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12163b272)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d239c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x120890)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x15222414809)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12f8ae)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf37c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1358ba)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x114a27)) (.fork (leaf 0x1021f43a86d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16a2744a815) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12b8a6)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb956b236)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2844f81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x1035ff260)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16228448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1298a2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb155b2b4)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11862926c)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10de14266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf7de825a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x11e88c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x125643274)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e639c71863)) (.fork (leaf 0x1e61cc31833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc4d82302)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfadee25c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e634c59873)) (.fork (leaf 0x11e23445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdfdb836e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15629451883) (leaf 0x15587a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10fe18268)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x105603262)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a625449883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12a824)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4561234)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11a62d26e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c53867)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x121812)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba1540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1288a0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x114e2226a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12581a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10a60d418)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023e460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12c828)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x139842)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc8589310)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12222408809)) (.fork (leaf 0x1422744d895) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf23e2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x111e1c436)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x102a03) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd65a5348)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x132834)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xeedd63aa)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb8569236)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11e635270)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4781f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x102dfe260)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738e3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11762744c)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x18624c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdcdb2362)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844f891) (leaf 0x153876))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10d613266)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5b036)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12d8aa)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc157b2f4)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x13a8c4)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128649276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc6d8623e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf03de)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1662ac51883) (leaf 0x185703604))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3345686d)) (.fork (leaf 0x1021e43b839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xd55a3246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x106e06262)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xeddd4254)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb6565234)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xce595242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1308b0)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe6dc6250)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1a233c668cb)) (.fork (leaf 0x15229c52889) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63d479873)) (.fork (leaf 0x12622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdbdb035e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4e821) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1338b6)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x87)) (.fork (leaf 0x16e27c4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf4de2258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12263d272)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xca58d240)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf625e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x113e2026a)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021f43685d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd85a9248)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbe15c27847)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf0dda256)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xba56d236)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11f637270)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a473869)) (.fork (leaf 0x1ee1dc39857) (leaf 0x133e604be))) (.fork (.fork (leaf 0x102145) (leaf 0xd1d9c336)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1a22c448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe9dcc252)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb255d2b8)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc71873)) (.fork (leaf 0x19224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdedb624c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e891) (leaf 0x154878))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x10e615266)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x73066)) (.fork (leaf 0x1b22844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf8dea25a)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc357f23c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x125e44274)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x126645488))) (.fork (.fork (leaf 0x10213d) (leaf 0xc4581300)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12e8ac)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e638c69873)) (.fork (leaf 0x1922a444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc4087f)) (.fork (leaf 0x14e29451883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1348b8)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a473869)) (.fork (leaf 0xee19c2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x123816)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1318b2)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16625449883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11a804)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1378be)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ea1d432855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xcbd9031e)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xde13c1780f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f73ec)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x128820)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114621440)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd9dac248)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023e470881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11fe3846e)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xc7d8830e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf225c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x14227c4e89b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x111e1c268)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c6786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4781f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10760740c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1141fb)) (.fork (leaf 0x1aa2744c895) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee5d53a8)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb7d68236)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11de34270)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1025fd3f8)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11762726c)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdcdb224a)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20238440861)) (.fork (leaf 0x1822844f891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10ce12422)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5a034)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d82a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a844)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc658523e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe0dba24c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c629c51883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e43b859) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd4da2342)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x13e25c4781f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x106605262)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x16a2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xed5d3254)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb5d64234)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11be3026e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 17 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc39857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcdd94242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x130830)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe65c5388)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1de39c678c7)) (.fork (leaf 0x1171a7) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x20220438841) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdbdb024a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x133836)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf45e1258)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x121e3c272)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfe5f525e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16a2b452825) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11361f26a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1181ef)) (.fork (leaf 0x1021f43a85d) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd7da8248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf05d9256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb9d6c236)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11ee3646a)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 31 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23a4738a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd1d9c244)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2844f81f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x112a23)) (.fork (leaf 0x1a228448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe95cb252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb1d5c2b6)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x118629450)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12681c)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xee1cc33863)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10de14426)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x72064)) (.fork (leaf 0x1722844c889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf85e925a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc2d7e23c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x125643484)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 29 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11f80e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xfb5ef25c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe05b924c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3345688d)) (.fork (leaf 0x1c629451883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd45a1246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb4d62234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c63867)) (.fork (leaf 0x102175) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x121892)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ba354668c5)) (.fork (leaf 0x1101a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12589a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1398c2)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x120810)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744d895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12f82e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13583a)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1121ef)) (.fork (leaf 0x104a07) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x20230440841)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x150870))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12b826)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb8d6a236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11e635468)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 31 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd0d9a244)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x102dfe3fa)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x129822)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb0d5a2b2)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x117e2826c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63dc79873)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdd5b324a)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613424)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5d03a)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf75e725a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11e80c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x124e42274)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc758723e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfc5f125c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c62ac51883) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e434859) (leaf 0x13766727e))) (.fork (.fork (leaf 0x101147) (leaf 0xd55a3344)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce19431843) (leaf 0x106e0640a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x10f1fb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xeddd43a6)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb6d66234)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x138840)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xced96242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x101dfc260)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe75c7250)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1622a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1368bc)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x14622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdc5b124a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844f899) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10c611266)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x5602c)) (.fork (leaf 0x13225c4a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf55e3258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbfd782ee)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x122e3e272)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf21d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10413f) (leaf 0xcad8e240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfedf63ea)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2744680d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c124e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x113e2043e)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2023c4778d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd8daa248)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee19c2b847)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1c61cc32863) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023f478881)) (.fork (leaf 0x16e27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf15db256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xbbd702de)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11f63746c)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 113] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd259d338)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4d897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x103e003fe)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x340580a012223846010) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xea5cd252)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb2d5e2ba)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x118e2a452)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f63cc69873)) (.fork (leaf 0x15226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e891) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x10e615428)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc357f2fc)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x125e44486)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 29 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbbc17581a287ff214c0b7c16f11e10ff647987670ed218bc31b8899112a242c33283fb8cc60f721f1c75b13561d7a1f0c89b113e0aba1efc801100606421eec76b0eca06921ecc49b0ed61d0a1e9c34d08250f461b083b3887210221c2c7c107090e5e14f82a1031d0e2e1af87a7070b1f140d2407f80fe18ba1c1c8a51136103a1bdc43b08110a763c0878503210a6e14e829b031d0de61ac88fa86bf23e43d181570f4d0d26148828d031d0d1e130823e868b367c6d7422f845e2fc21a1c22f17dd0ce61178bec866308bc5f541f583ea2bc2194c1f515dd0c8e0fa8aec863307d457542f983ea2ba208ac11515c50bce08a8ae085ab045456f42c9822a2b72155c11515b507f60fe8ac2855307f456042a383fa2afa141c1fd15790a060fe8aba84ff002c559427d844e298213dc22714bd09ce1138a5c84bf089c52d425d842628ea10fc21f1455096610f8a288443088450e42298442286a0ffca0d045207fc4ff4257845227ea12ac8ed0df9094e47685a4849b23ac126405f91d6017a128c8fd115e1bdc416423f863a0c3211ec297031d08ee2b98575121508ce60486fb181508be5f2800117cd088e562859b158d0876194831082d705ac4784219946628d4103c4d911e5026e276809b11e907f655b81b31571045656b8ad9022723c4089811511ea168c47e41fb95e62bd40a1c14311e107d657281bb15cd037e5528aa3127229ea056c0df151d002e0058a9f151e07cc0058225044e2a7c0568a5114c229cc005822704262a7c0568aa1150e2a2453d8a6f14be08bc52641f394ca24dc53340ad951e290c4958a44801708cc056822714c6089452a82231482087c51881fb03ea07f4103821903e6002c6d68dab1381002e00589ce83e707cc4ee42198432279a103c20713e907f60fe8a0483eb07d450a41fb843a288a056c227044a084c10f822114ee29e45338a6114a2294c5228a3d1456287411d81ff03f627f44ff89f913da02b44f5423b941a14f45044233844e08941098a8b151a29ec1158a7314c2294c117ca3b1466249c51a422b94f629944998a66845308a44f481a713d508a60fd89ec844f295c0da8a58844b084c1118a3e84270894113821303fe07ec5078a11141227f44ff89f913da02ac4f542278442287a112c21f1459088e1118221043a2882111c21f145d088650b80031431087e51281ab144d08760fa8213142507d60fe81f5140507f610381fd13e5081e10c820713c9086610c821d1b5636a44df421d8016273210cc1f313b5084e0fa81ff140107d60fe81f513e107f610381fd13c5081e10382131b52369c4de42138016272a103c1f313b107fe0fa81fb13dd07d60fe81f513c107f60fe81ff1b4e36944dd41ff801627220fec1f313ad07ee0fa89df03f607f46d18da1136d07f600589c483f707cc4e941f583ea07ec6d28da3137107ee00589c683eb27540f9c8eb13a1002e47389c2801300244c1800a83df00244c0800a83af00244bf800a83ab00244be800a838300244b9800a800f00244ab800a800b001448d80068377001448c8006836b001448b80068007001448a8006800300044898002836700044888002835700044878002834f00044868002834b23b44748906834723ac4738904832323a44768902831f239c475890082ff002c472800882fb002c46f800882f7236c005417991b2002a0bbc8d5001505a6460800a82cf22f4005416590c6002a0b1c85f0015058642e800a82bf1c4c003415d8e22001a0adc70f000d0566386800682af1c2c00341558e12001a0a9c707000d05463818006829f1c04003414d8dba000a09dc6db000504e636c8002826f1b5c00141358daa000a099c6d3000504c63688002825f1b34005412d8b7a001a095c5bb000d04a62dc8006824b16dc00341238b6a001a090c5b3000d047e2d88006823b16bc003411b8b5a001a08cc5890005045e2c380028203160c00140ff89fe001a07dc4fd000d03d627d800681e713e400340f189ee001a077c4f5000d03b6279800681d713c400340e989de001a073c4c50005039625e800681c712e400340e1896e001a06dc4b5000d034e259800681a312c400340cf895e001a066c4ad000d02c62448002815b121c00140ab890a000a054c00709060012053c00709020012052c00708fe0012051c00708fa0012050c00708f6001204fc00708f2001204ec00308ee0002049c00308ea0002047c00308e60002046c00308e20002045c00308de0002044c00308da0002043c00908d6002a042c465001101ee230800880ef1174004407588b60022039c459001101c6228800880df112c004406d87fa0022035c345001101a612c800480cf094c002406584a20012031c2270011014e112800880a3088c004404f84420022026c1250009012e09180048093047c0024047823a0012022c11b0009010e0798000808303c4000403f81de000201ec0ed000100ee0758000807302b4002403781560012019c0a9000900c60538004805f0294002402d80ee0002015c075000100a60398000804f01c4000402580da0012011c065000900860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x282a139c273152d106e20d8d728eef106c6b8477584e62a6210cc219146d026e04d8a468edf23d404c821503791d8e47984d50e9f23cc32a86328e972e0432c8b828e9323cc32985990c6d1cf6479890b0916195c319473b99561f1c656465b9702196c5c14739800a068a397cbc3041a2f02394cb8f17222e045c18b7512a62db2393cc5b0eda3172321c64311e91c86185893106251c76350869087df214c1f788fc8d9b04441d046c987da0eca362c3e30742257c1cf452987ba1c1c0d24515818607b20b9c17311e1122e44c8895121510c6142831087670f244b183c085ff1f0c3df890a84ff1e0c3c3827b876623fa12ec8f509d610c2106c6c511ee083436488f4845706840cf818e844f13ac2ab422585fe1f1c47c421387ee1b320fec1a7091507d635e86510c91045647a859f0ca6191a056c2ed05d22422005c71d0e4207d408a821f15aa07f413d825d0016084c112822715662a8c55a8a65045602b45338aa50a2a28d2056ca3b14a602b45338aa50a522912056ca61149a297c53a8a87015a2a6a12ec25d14de09fc06f8a8284f709fc06f827b150e2a740058ab48e4307ec57f471d96262c02154c1fb15f9087e154871d04e62a7410f827b15111c765588273152e2a3c5578aa512762a8a139c21f150a2a0c115822183fe29aa10fc1ff04ba29c20ffc2730e3a1c8410f82210e2607fa390c21914711c7604d8a488e27281c2558a088e232f3c0038bd08e1f305c0028c188e1b309438d8c268b8f337c3fe8ce0895b23ec6a183db1a89106e47d84ad1ade106c6b644ad895a23fa2c0cd8f03de364213ecd970012366213dc25d14ea09f404d822514a1097613d8581043209722c0c09b149907ee4778af303f623dc2e38af48467302c11988fd049630220dec1bd11e9026e521809b148915ee5518aa50b0215ec0d2470b836a068a384c24304ce08b2383c6e50e8d1c163f387e312151c0e32a865307b91c063bb890a8dfb1d5c3b084a70dae06943b8890a8df705740d246dd8ec21d6c0a984a703491b5e3b786d68db718d447946d9908a20da1d8cd27076234a236bc77503491b563c584cd098d140e281850503211996334866508d519b63d088f88cd319a433683dc8da7137c0d246d1995632b42c287df11f108f6149823c838f071c47a441b883623ea206c40d11fd019616e806505c11b36124839a8bcf179c47741438286171c47b46758ab619d435bc56703491ace08781bc8d4f0eac1d681a28d270db41b5818e8cef1df43bf81a48ceb156c075855683cb07940f689550d3519ce3d188f88ce310641a984128ccf1f743f081a48cc7108c11c83888c9b0f244b383c28c8323f412083ab073b0e8c4a1839c86f30de41e1462d9702074c5c1462b899a1472313c5f90bea242a312c5f70bfa242a30ec8f70b86187c348461b9aea111c6bb44ad9ada35bc256889d11f118661ee81a50dc21d12300cd75088a35da13cc3eb04f1178647b86bf0c2e1a522efc6a90d210ffe3eb87d1034904c63a481310e850fd647883ff07ea17764a081708bb723f437784bb0bb320e441f890a8ba7134c28b88f88b970f743a045c996622d1a2dfc5690ad613ba13cc24904f116f626f86488b7723f42d085a88b7326242b045b791e6135c47c45b58f5623e2276c34d09d916ce1b083ed078104ee099813b0e7d11ee454847a8b63079447b43b5876a24222d7c5690bde1b3a2d6c8f102ea250c0b745a991fa22c41ef85a5906226ac41a45a387ca242225cc4b911dd040608c81008b2b23d447784870972192a2bac77b0ae9163e1e0897507891636295853d0a49162e6ab81d51ab116264a781e48b0f0d4c208458599560bc465645839a4e34a44228847034915d62b587fe8ae7069437287aa8a9f222c4d288908a2f0c3c4b6830a89ff31fc64944fd99d6070467644f19af213c227dc295061513e61b0840889ef193447a44f586a6102a26dc8fd0de604d426d44f38252121c26d44898912360a278c4891b0112ce25988f889df22ac453890a89db106420844db906623f226cc6a90a0e147a262c23911f5130e329864c8983232445586c311b912f647e84bb105a2104455890a824723bc2f381230bc904a609488ee897723f441789b5106512e609581250bc5121e24388ee896f140c2634129825a04a42f144b58fde0c32259c2b312b60ad2258c1a507ba1c5c3708742895f349c1d78d28895b35b42118d6e89471cfc4d6873c891f1f4c48544899afa075c6bf4487823604742f144858e461cc43ad44738f2211ca241c5a111f9120634989a50d3111fe3b488490e8111f62ab89930ab111ee456890a88f3186c30c819088ef1aa4283851c88eb25bc186410182021792239c78f032105d60ba88f088e31ac4479446f909a23ec1a983c288db03d409281a488d71d9c3b4890a88cf14744c9851a88cb1bec47e44638d6223ca230c7e90fde23e4147830c88bb2e040e68b8288b71d644d687568897213422588fa88b3079c47b438b871623e2128c8fd07be09420f1c1e311ed115e1cf895f0741114e47a86171162190a228c1d708a5113e1a9835904a223fa226c7170dc61cfa225c34b078d11260d283dd0dda1d7a041c08309b623e221ec8f102220fb40b5407f80fa01fc44d88f8886323d44598642885b06cc30885970b211076088839a8807) (ReplayFast.packedGroup 6 0x229e65c8cbb0b0a327c6408c8a914723f41d4842f074522866838d18863333ec66b8318913f32c4661489d990e328240acc8719351c766308c768e0f30dc6254283986e314212bc25705051c065c38b9c8dff2e1c5d146fd8b4e2dc237dcb5b16e11b2e5ad8b7685f30be45a346af960e2c8a0fdc1fb163916ee5838b1c8b5f16ac3838b888b57169c3808b728b4f169c37e8b5c8b4f0be437d8b4885f30aac17c8b32855707ec1558b1e83f70a040fd8b088aeb050447b81470e3a23ba0e0c7e5038215d205bc6af000e16ba03cc1ab016e01f40ca8078896f1e4426581ab0c26139c25b458b811e022c2dd45818d9616aa256c8d10dfd115646885a6884f1154213420388aa080a0ffc1ff102908660ff8a930432162c555428183fe0a042c08a94883712b420d4809895a2022389c7131011224e6928d349123348c69a488f9a4a34ca446cd231a65222e6808d12911334046884887999e0cc2432cca9197d218e6538cbe90c332a465e485f994e32f242ecc7f1929216662b8c6c90af3164636484198ae31ba41dcc5918dd20e61198c428e231c44621422f975208ba41bcbab045d1c3e5d5870e906b2dfc5c9483396fa2e4a418cb7f172920be5a88b66905b2d4c5b4400b80162cfa40aca93050107fe40a81ff14d920565348a8084fb361c13e43299b0a09f2179cd871b150aa66c28d8a816b02d45934229816a2c92005c0b500162ca210fc229161502d640a82a906520bcc05a821f15a520561148b10902708a4586427d9b1209f2244cd7b0911106e6b5841a901335a420d47779ace1dda397cd650eed12b66a084ac8e2734fc25643439a7a0d0a2e3cd3b06850ce669c833886633374198432399b60c8a27eccd909fa171c67244fd89fa33c2119cc0504651c46603823285ab300416a42c997fa0b22141cbf9050508be5de822e8e1f2efc117425f9776097a386cbb904bd09665db825884af2ecc12b470796de1c065ac86fd968a1bee59782f996360aae0fd8b0485032aa410c41fb8b1607ec17c82ab15922a9c14041fb83f62bda2c5ca910b0329a453e409b93f2026a1a2c9f7013509f61a2827d0b02365213ec27d1b390d161a2858b0b02364a2c5c27d1b3512b62c58d55095a352a2c5c58b1abd0d0e1a18d53095a35221a1c58b1ab90ce619c8d51095a351a19cc58b1ab50cc619885c719d10cc627e8cf486470c8c2e38ce6864713f467943198632171c671431989fa33ba119c319064608cc60a43238e1e308a18cc70d18610b5616a83190466304a18cc70f18410b563868c2e85930b2416a823318210b563878c1e85931c34616428385060b241198c0e85931c3c60e42838e1a30aa117c22f05061cbc5e642838e222f8212fc34304be1cbc5e5425f8e222f7212cc33904b21cbc5e442598e222f6212bc33104ae1cbc5e342578e222f52114c229064602d456682d4845307ec57d421984320c641648283159508660fd8af88137097c04d821904b208a412b871286b30d6447d46dd9a9a0fbc6a746d78ca2195432b86530dfa1bbc0d284a70eb61b5c38046d98ca2195432b8653034a1c1438345d38ba6119a069c80710121b743ab80d30df503de0d9813f021603da264c8fd0dde1b62263c1ab0992131a406c7fd06211c2600087088dab06ac36a458791fe10642c3441191fe0a2420c8410901706ac04b8078900b06ac03e828b00f104de0d9813d021a03da098c137026118ae285862a8fff1ff427d44c1835612da227c34b089d002600484c087a30f4447f42e385c2257c17146378a3e263429241e991ee16c44a481e88c6b23cc31b898f0c69103e20788fe8fc7104447f4101820223ba240c48111ed02be0da80ae8fbf103c47f4409881223fa3ebc41111fd0e6e1cd88fc8c97192c47a46478c8e23d2319c63311e518c631888f28fa718dc47946498c9223d2322c64511e91b3e00386ce8bdb17b447742af855e23e236fc0010dbd07560ea88648fa320bc47e47c7906e23f23e0c83111f91c56002871488bf20b447e41ef83de117a34ac69511ed1a4634888f68a0306d428047a98f5223e23d2c7a511f1094e0898252845b000411647a78f4e23e225fc003097d1ee60e087fe870f0e1c47d47b7836603da156c2ad11f10ac615888f885670acc47c42b7856e23e215ac2b511f117060dd85c08f5f06ac03c4035834e00d20b8c17111e10e3e1c788fa87130e2447d438d871a23ea1d1c3a311f90e861d088fc873f0e7c47e41278376049a0b6c16d11e116460d985908387070c47a41bf837e23d20e2c1c511e917a62f488ee8bc7178c47745eb8bd623ba2f2c5e511dd1eae0f788d68f47222c47f47a1911e23fa3ccc88711fd1a5e34b88f68c5f18bc4794775912223fa34cc88d11fd128644488fe8817102c47f41eb83d623da0f3c1e711ed11a60d584c685471a6447b42738d1e23da110c00908d107ce25088ee816b0a8c05a8aad154615b455240b58eea09cc54781f304e62a3c3ba80b504422a04534825f0136086412c82290e26095c4fb891f13f107ce53d8a7f03e6088205aca65016a299a3c6ccab07fe32b230ec8f70d5218723c3c2e108060bb4174818703162422133c26704da063a109c8fd088623f408882128f03030405f818e8eff1a8c26b85208efb23c409f810b02d5136624e84d88ef70d5c0c747138e26))) (q (ReplayFast.packedGroup 6 0xb7e01582de93ff27fc47a4a0180ee23a447b46019aee180445888fc91d323cc47a80bd0e420c343fe832111f223bc4f4866311e223d44a4892d11fa23a44ffc8b1121d198e19088f9064a275c33149bf937e1d1a4ebc76b13ad27f6275864e93f310e420940e981d227e42de49fb879e24224bfc8f7041625fa4fcc0ed01ea15624fbc2bd05760e724facd21112625944f9cd2f1a6212bc68a8d1a931f34341ce8cff05a60c8c64b898e932f0f743ad8761094e239c4cb88fc93e327a43a78207096503a607880e90ab127be68d8d2a93db2cac0c68b2c875b23f408483ad08ad19765c0865d170526a64b189a893d72c642dd49e991e6195426a85bc93530e741d082bb007e26a425949978496258c1ce46319916327c65a45bd91e618c44cb8632843323d41ee87030b7907fe272864281bf07fc06f821893cf129c1fc49e5963208a459d8b211602087a4f1c34503e6026a4f0cc3b189d277e59585f31659277647986530b321ac436d49d391f2020417784b285fb32ac17e8cac9393342468d466785520ca2079cb5716bd03be07980ee8cbf2e0432f8b8281ff32ac3338cac81e703fc07987a68ddb192408f8642874f1b8c36f41f591ea01dc47b80bd116607d41d388f283eb0c4418687fd05ae0b4c1378271045609744ad84eb11e6044c3248655034a25f437683ef0f7a0e6c3e48851109e206c3d1889511ea22640fa890a874f0c8447c889b13a627220e5c8fd037e0e841d486a7074e072c484426b84d609940c749db832606540c749a9804e063a331c8d311e100f61f7803d079101a63ad89a90eb900f61f7876b0006226c21188f911f615cc19083db0ffa23bc1ec84c507c20adc0138081115600fc01e866300d21a9c0d188fd009a0f8c255817093b3129c3ad49d7893621344a649d58b2e064237cc4a704ba1d7c08986f90735274e4ad88f4937723cc32989ba93a323f468b84af111a347c6978964939f2fcc2628bf4939b334c1968cd493972fcc3748bf492c70ea44b149c986420cb41c549c7970219ac5c149c583ee07c448445938b2616424adc8b309d6097408f864880ef23dc05e88ff00ee271447f88f7017a271c199895a938f23dc47f81a1033e01dc04f80a107ba22ac39089c311fa252447849c58812271419982690615271621b88fd086a10ac47b80bd0b460c94130830c8b47027c05088f7017a0f744e1831106360c9c19688ef09361d0442688f111ee07a40a081f10b460f224e1c7fd094e0f8a4b9c865114e221c6658889064625ca4d7c651135d01de47b80bd00ee0ccc134830a80ef23dc05e8077064a0984186407791e623fc03b8409087623d421b88fd116e10d4215840b11ee02f4211890f1386243c478832111f20cb4193831b11ee02f447781e9028207e40f888e5121214a41f2884d0791270e18887fd065e237c47383ef11e207a40a081f703e20f2448483cf11f527060d285290dca26fe4c3874480ef01dc47840ef8c9223e426a80ef0f4d01de47b88ff0342067c05e8141115624ac1e083c30e420c341f883e500ee0cbc484842b0fae105447d490f91ea194c48749bd89520f8a4ddc8f303f21b6c2cc88ee937306941c289b78dda1ef24d9c14311dd26be32b890a9347328c65c498f9946263665c8cca930713fc16a885f187e221c629888918d2223463e8965191e34bc6518d1f19723434665832319fd260647b820f12ff05040f1497d87ba0694376876092f30c8418640e18bca03842f54973911a33fc4b2896d9a1a259e68f8d2e844b08940d149658e26171c244872f055213c41944963874e24224b0c65503490f9e1f388fc92bb0844484495b861609ac132822a92b30c444b2830c92af2d7c5ba49558bf6178a4a6c741134e1d0a4a4c3ed1259251e32a8648928b166431743e7874e0f9c1d049438caa138c324493f899611a22b9c0bd06420c421c5c8f907160e1426a8572927b12642b385229277139c23449398fd2127449949378ace11b2499c4d70d621472496c141078124ae47b81f1040a079a494c14107e60f02452c8f5088604443b74423914a108c47c49278c5e03cc36d49238aca134429043f987c60fe246fc8df11e9247e204843b11e9247605c80bb031d246e35089030d3524661f783c4922f0fbc1f98756922b038c2f14913833a066c455491191ea22c446f870307ba243e2cf864a91ab106446a423591f208d417582b6921b05240a5823c84e709cc4cd8694920f124c0fe45a58b4a23f2482c5b311e1240e2e285c30321240624a81fc91db04343db43f991fa044422182130ebe1d6c12583f9073523ae07680f50ab923a61f783f311cd130e47a859f0985239e0d283dd0dde1d82472c8f909aa18cc07f87a691c7050447786a102860a8a470c3d711a5237e26f865511bb13dc4cc8648830f06040c3840289bb064c07b44c789ba131a46dc14111de050c2ef48d9841a082c34a48d791ea071449681c68bbb23c42ee816e91ab108c25048d38786252c1e5477b86aa1dea468c8fd116223d2104c209042e2422462c247045913b627688fe918706740cd818e918308c411648bf8d761a7434a48bd82161eda1b3c36906ce063a45dc41908250e761ce88fc8847108c47d437986f20f5c47d48ad8a1e11a2196c32d0fd623e2455c26f04e2063a454c60511e505360a6813908bd) (q (ReplayFast.packedGroup 6 0x1de3798190809323dc01e80770092020c0698085029222ac077857311f2226c479408584c2021407488fc81a723dc069814111e1034e03b88f5007a0124041817b11fa22c40bb88f7017a16c40fb81f111e6226c21189ff11f223ec2b983210ffa0cd406988df1406239c254875307de0f241e780ad09660adc03e8239070222ac36f81b30f6e064408981fe82f723dc0748149115603bc2b988f9113623ca077c0bd060223cc44d842311f2201403e82bf056503a647b80bd0b6207dc0f888f31136108c47c88fb0ae60cd447888f906420fb41e483cf015a12cc15b807d070204dc45540838092098447b803d01d2075c47b88ef04c203bc47a88f711de0cbc19a830102f6020c130817b13ae0f240a088f08107020c0a088f0810723dc05e88ef0b620f2404188fa81df15cc47c89d701de050447840ef81de0f220ebc8fd043a0212074c8f701d20504478408591ee02f4477849b02ee1dac4e1857311f225344258311065a11fc4eb81e30792129c04283e30b46075c0fcc7fb04761fd431384be83eb1a9c22b40e98092098447a88f7017a00f4477817700ee16c44dd88f303ea1ff4197833504aa2e6447b803d017a16c40fc8baf16d623d4479874b16aa2d0c47782231602087c05a800b105e20cc1178177009209843938c33188e278c03b8a65066e2a3c06f86af16762d345b18b79171e2e94386871110b2097c4dd817704c21c9c6198c4718e6272c07f82d5187e314c6348c7d10ba23c40bb89bb03f21d8c0bd83c911f60cbc19a83cf138a10bc07481f703e2258c3fe89cd017a33044cb89a9073a0e8416982d1021a325c455885f100a221c6408c8f137605dc0fc8763066a0cbc0f881f7139a1b7469b8cf719820f2447d83cf138a10bc682888901d223c46b089630ffa180467b89971352263c4e8425f940a0c0419a832f0792020c47d425591fa034c45888df0f46239c1f783c911f60f3c4e28229885603a20fac9bb03f202f42b9831111f20cb43b182de810723e447981f103ee258c1e789c5015a10bc20f84b308a2020c32c85bc82f70fb447840e9882a104a024c8f7017a01dc186832111f2012444d88f2809323dc4748076808b15c42b7890a807b23dc05e803d129e064c0ca88ab061a01140a088f0808b037422c403d82ee311c36e8d3713c601dc47b80bd14ca33dc5a18cc118e62e6447a8b6b0c02012401e88fd1a2a0114137827104c208ac6198d6111e62d544e6872711361d2c47c8c831a0a16142b989cf066e2a3c46f8911138607d42c18b19192e23bc5808223043e037c4f28229164216ec5a6800b166e20b45b18b4b10662de45af8b8f16ea2e945c5870f174220e412f88591305011603b804911ee02f4186832111f2226c479403d809205dc03b88f711de03a4001817b04c223cc3b5889b084623e447d85730642274c3fe82350d4e068c253875b07de00f436283bd008a0e32074c077009223dc63981f5192e03a40a088f081d323bc47b825511e6226c21188fb1a0a03a41f688f081d32dac47a88f704de09c4479874b16aa2d0c11189e3017a299447c8573066e2a3c06f8813016a002c4178833066a0cbc3fe8261139e0c842c28c830e4e27341158d611866311c36e8d3719ee33045cc83c907aa0f3c58086af16762d345b18b79171e2e94387883910b213fc42f8887111203a40fc81f1138a258c056842f0966114401380830cb222ac3a4803f074222c446f864b104a239a074c9cf0b0a1c9c62388f50c0223dc5d684590e1a0b5461f8c5318d231f46478ca31972332c1918cff1a1a274445889ff11be239c41288f10c96081432c8963015a03a44844255929223c20bdc0bd0cc60c320bbc26902630ccc39040e9885e1142024c8f500ee23dc05e8a0104d209bc1388261045623cc47780e90ed6126c0bd88ef1402098407488f7074623bc50080e904d21dac03b88f70ffa270c253875b0ebe0fbc37c84f704960fbc130849b0ed6000c05188f704e209bc115884d13ae1d0409888f904aa01242568445119e1a640bc8177119513de1e4814111e10e8e2b988f913ae03bc1e4814111e105ee47e89c3116215cc18887a30d3223e4196894d13ae11fc425821d07920fbc25388f507c61d740bd881f0c96195c32887f5121508760a088f081df0fb447840e991de23dc500826f04e223cc130822b04d223d403b80bd01de23dc074814111e103a650288f701d207e447a89bb03e207dc500826111de0e8c05e8311066a0cbc47983c911f60f3c4e2821d11be27c415d88a2843b0cd442683dd034a12744a6874311f21b9c27b40ef91fa22c44ff87a301a615cc10e88f901de0b7a069c8fd13fe23d445887fd11be280c47380d30952206c0ff85a8935322c44e040e991ee280447783a3017a0c4422c80e913ba23d2074ca05066e0cd419787fd04de09c447988f50792213447d83d5079e281c4f4865509be237c074864900a223c422289a8940f09841ee81a5093a25343a188f90dce23c410284f7121128161f688f0938320743d144f7815a107c15b404d87360e84120804d034503a647988f501d2195426f84ab09ee044c0b843a3940223bc479826111ea0c8419688f913d20b7c2cc86530d621b6a16fc3dd138101261cd83a3007e0124455840305bd1be63fe82d70df1280e48883e292e731ec6488ca312e5) (ReplayFast.packedGroup 6 0x328c68f8cb9141e278a12dc2850666096a2c4c8f70b12116212dc25b1061222e06981a4911322dc21b845e90a708341058648906b141c34d47cb996a32dc39d8c971029123e3e5848e90630c74189418b817a0c92024c7f90091060e0c1818b0805180641a883117022e0c5bc8b6d12a62daa078c51f01e21472262c0bd0a261a421d1c29310a5072e0e588f4834f23bc0d38035032207cc1d141f9894e07e20f2c1e50d210cc619884c485930cc4444425984b20b2205ac0b516751316262888a89fb131468742d589fa32c4664423385aa18041198c44941b0b5462046e985aa30fa27ec4fd0dd10c8e666832291cb031450646b58d6a23ca026c04d11f91ace133818f0ef61aca146c8e511e5020e132828d0105234601f88d0874f1c5c1d348a3827e228a4adc95b11e9270e19989c28ab7141c35d85690ab524160a18904923f183447f860f0bfe247a45fc8bf11ed28ae30584cf115928a61a782471181238613088e08d9b23f421c86cc884b108c21249978772265a384c355050e08c438449f593ea23da476c36511d91e963d288f89107220c4784a27832a031414b880a83ff07fc47a427384e623da512c6090b2e170c2c846af84461aba0f3c20d0d7e079a331c66311e9288e45787749443030c1884a1f91361a6250ec8b30d31286e1b18365031d2866063830c942f12643a24a158d2608b2509c5970c5d28461eb83c2941f332c191405b80b600d239fc49d0e7d2836063818e838f23d4105810b038d282e106845886bb0d6c1ae818e8b5f16bc4444a09996a281e3748cc709f92636651898d064525a6257858311f9227e62d896918b90c6644f831892e323fc20589710fbd108e21188f2940b180c274893e940723d45b5874b12bf2dd45c546eb91de1274375439f91fa0fb41cf895f13a125b606288aa8c5b171c22ec4c512d90e86316845d1211019e1cd80670741198647986b10e91196e5c08b830cb6198448549fb87aa27ea394cb910e522dac5ba4a01851210ec33849f583d624bc0f146b384860a1c460465f86c6231232ec65d0cbe06921dac8f508861aca1d8cd271a520ec41da49f1970219ac5c1459b8b3623ba4cbc3af076e23f40d18845132d279665c8d2f1996347c19189e3898a34324eec8fd07da0e6a4e8c8fd07da0e82476c13f11d903f647980fd11de1a84317492591f20adc49282b08bbf23dc48185de9397023404489cb11ed273e35f864285c3026417049cd8d46135c28e49cb8d42240c348405580aa23c24e0c00305ee068a4d4c0fd11de23cc350860d133b226c31749978006069237ac6f50dbd24864788171124205ca1e3c143078d234601d80f7021a23424c7c20d0c95015602a821502d5181e3938c648333181c0cc88f493171fa43f788f9050a0c4a35bc5650d6d260e2ad89910abd13d647f841909e925ce1a4897892cb14442e284a912010ab647c82ad12d60aba4a7c1bb0349251e3f287ed12151b7619e86510dbd168e47d86dd13e90d1636e85a3068a31ac63e8c6512e5221e36e89d090271b744b245af8b46221a18cc3450b460c6219cc6dd067113f62d184fc8447088c40942578c02095a164c6010591026e111809b0b5e2e8a16ac60105a920e63008838843f088c10f40b5844602d237ec22301361bf22d5c223013616aa0fdc09b044607ea4a2c09b044616bc5ce42f98446026c17c42ab8446026c15542818446026c14040df8446026c06f45a78446026c2d38b76905f002c41747138dba1c4a20dc6dd0835202636e880886871b741a145c78dba171a445c345111522261a288888647168c19143318b46334419846e9868a33f2262c34519fd10fe285850d03210fa63f687aa867b1ba426288f8843710fc1f4833d04360882087c10f0f6d250e0c7823d048e0b72488c111038923a647c819111721b8c339414b8292052c0c748cb8e522d545af466b8cde19ac0d2485386660c2a232c8530781092e1258464874f1bcc1d347a58f4a269c3d348b98f121e2c0c848a387da04340b5488382da252c0ba484d91f20a1420184b2905b0fcc0a283c0903f23fc30b88b30f3110c61908430900b23e419084b28eb70af415f81bc8ea72a942b68aa28e2329942848a668c6323e464185850c611c3e47a8443022206fa347c8f70c2e23dc2f086bf13361a3a37cc8f70282082c0f546eb8d621792373c09b04462c6417c46c591e2082c356c11102e519d636e8d2113e6224c40485c70ae3122439784f10ae1198e322899d0c8507fe35f861503fd194638b87190321181e30388f2864b0984192847588ea0c3a2b7c6a111e5002e1118b010ade002a1a2ccf706b233e2111c8ef044623ca04dc09b093e0d12300c9cb139e23e22d1ccd50fde334a2b8cd8d04f915be10f80b489ef220c43c845e898302f44bc44ad91fe10dc276447d8dc2114637586de885f092419982e487b7250c47a43bd916622e43eb43a38b2e17921cec567093224f41c6c98b0a3d0ace47a84df128d097e2b4856b121509562b284df0ac1091610384d7096508e60d284a70ce908762b284df0ab9075e19987fd07ba270c473417b89ca13020aac6b1093a119a092c3db11f503be2b486ad0a49020e118808281d31d040aa873e81a718bc0928632810b23cc358894481070914116404989d611f201ec8f7017a00f4024897f11e1)))) (q (q (ReplayFast.packedGroup 6 0x22dc458897695cb1c9c564497791fe0a544bb498f931e1ad43194ab58e962db2385cd271a52160c1dc83b70e152226125888882a723f437781530f8d073e5c08b83039e2ad2571c8ff032e25da570c6751a0a3422538c33714e12b7e27e8d1e9307129c4c140db81b61472303c607154d2b766278ad4812b0cdc04a42f5995632b417a82fb12110d1662387270689057614280ad05c9054e0ae815295b72e945354ad98bfe1a8c34a4ad7966a2a8a56acc65154d025604a82dc8a531fa42944ad1941e32d45684ac798d2217c55085af191e22346518ac6849b17245b0406580ca0b74125824c95a70cc4568ca070c352b3e2e486fa8fbb32ac65682fd0fb9158626f85608ccf199c19c87e18eee13c23eec7e10fb92b3664f8acb98ca2a9c6454ac9992e2de40798ba514d61ba45ba8b8b10ae314c5d08c6904b22a8461d885d068b313c1a24ac793ca204a562cc8b1a12327c5044967974209622b8c5c70ae11f2e121822c8cd3259c409452987ba14a231fcc8d193e1f2c31f8cb487f719a41fd4ac38d4223ca560c191157f139c515471d8e0e1c7255dc29500792ade3e287a4929f0cbc4a745b191fe0a3c53941d1970207445c1404f83c6013c2d8447991e61ac4042828d851a06920bdc47902f525be55d896f156d2af60618a92930323dc061898086f70a541bd44cd8c2a1332290c20d13e9036e06d852095771fbc1864ab984561022266c4e909992ade3f7830e956b07440d14a4988361ddc52442f799560bdc6564239895605d210ec21d04712ace0518238938332ac65682fd138203fa0a9c1531551158605380a50d6e15844c4821c8a53253424c8528836b06d40d24ab1850a0d1a309c7e911d116e62dc81a48c23184430988e8955f32ac17a8cac955b033c28d4aab907a210c4854aa98eba26243b04a898952241a301c60302f5299610284588c7f1614640463d8c7e18f422f4a49891213c43334a399a2a346c524472f8e5e13c220ac415082e2422388c29502ed186e30d8a64845f28e430d822e8b47186c2d146758c3619d21a2ca390c360d12373ca890e221b9a443c61b110d204e30d88128e3b28e438e409b8e222a2404d485d9472217227fca3909fd1bf63888a890df916ae3888a890b5507ee38881fa928b1c44544894485f31c4454482f881bf1c4406f45c9951217222d3ca890e22169a417ca89105d002e544800b16a22da2244c61b091113c630d84f0954f28e463d4aa595122d32551ca8916952a8651c8c7c8b731bbc47389890eb915762dc855c8ee31fe425487568daf1b5c37789890fea1d743b889ae885723fc20a842b0fad199637b87c687f719941fd846a953f23fc3eb895108152a7628e851306152a6e28386b70a4d2a661af8a8a952f0c3449a831292c3194c4b04105820a1eda54ac78106152a4e19b84fa8ae3186c40485709523110c52146ff8dfe096219fc33f0441227e44f8c468c37186c54888fd1aea22dc6bb461b8c3623d2548cd75088a35da394cb7b0e51061e47987650ed60f742688a8b1519060e0c381830159235620c88ff084623544da8698951b14844c2852493ab23fc3d087ab09dd074632c81d111e9124624889d4951718bc23686328cdb23e4372866c95132d040cc8b42919723d45b68b7911952a1e47f8419051e102a542c8ff052a10ec4bb4a8391fe0a3c27a497791fe25dc2044a818882088253fc77b07851c064f18d1e85171c0412b4079812e0a2c03c4a7d8ef6052c1e14a799702073c5c14a7786a623823b7c43b0edd292e3f7831285571c44547875305550a06388828094672d845ba8a4a8333066451988f694eb1ba4629466d91f21fa426b866c94e710641a984f512a21f5a538c0b3062125de4bb840c8c171824305819085031d4c1404a6f827e05141cb494f86360c3a3eec2f70fba253a536c25917162e82533c04b034528ee5038d088eeb1dd43cc488b8c62281a3a7c74f111500de1578037056d1c3647c84d714cd096651d8258845f28ec3008b7b045e2e3c41c8ba510b21c3427f86e910be314c2d78c69111a31f4418881284af28ec12b4a6b94761c3241bca3b106d29a651d822e94cf23e444d86728eeb267c3ba494f929e068a234c20708d2184c479466b94ce19ac32988d694cf0694335865511ad299627e85a31a0a3422516c8f309ae28b2531c8f70416078a014c029005a06f2530c1110749297e2d0811313ba23c252ec12501d2296e24e88ee94b323fc44d87830f45295e13483f30b1d03ce5c787290e9603ca52ac43b086e120c47a498f88b216244c74a5387ba14a424d894c94a319ac479492f91ee1be4497897e949f2cac2fd8b2c949b271c479477998b61de462e4a4b971a2d5437d4a499a5a341445049979a4e34a44238996948f17b44c385ea8b37166c4794a4591e6133c309862e8d3f1a7c355890a948723f408889dc9483184430981908cef316c33b8c5c947f16842c84a3d91e2082c0a0843c8aef15dc2be858294772ebc35a8bac816b02d458c8b20947331cc14c8c70932f349c4cb8d28946f14344834a35851e25e2307c315064e0c6c48444f98bfe183430788f511fe10e414784f8883b23f421c841c9467183c47945118a1e14440c844cd899a11a2518c71b061928be0a081ec945b23cc44d86b10c22284a4a9c22b06ba1eda418cc8f1a5e) (q (ReplayFast.packedGroup 6 0x1aec2404b7787da0d841e44ae5988e28345724a178ed6285a538c28514e12dce051849915351ec62d587b0928b2db44a24aab9556349a5b8c7f909c21ef25b7c35906a61e8a1a2cc97068918ae3f4862a88970fb42254b6986960fb41e4471d98661c724f6c8090e5e0aa24eec36113b906165958b2d11e227b40c248a9923a0c84142830c8097066453188a911e9011e023804b037d15c668b857111f92d9e28980bd09012c1648189b48a371fa424e851a8fbf23f4366843906e21f7a51fc3df147d18e62cc86388b23200c2c84515841e145212ec11304b90146028816a85271afc5824265852609925aec09716191eae00980170f55185635f86148f570db44e14107820e068a355c6ab0f55185630a827296b724741864b5993be293c0d2495d840a25725a9c2150ef92d4658c8b20826304c447d8a57028a04fc11e4b4f843e2b5c58c8b20826304c4283893911e504c613481308f87226c1c546458f8619125a6c12507952d2e4e281ec8bd723cc2cc85eb025618d2587c599161d2d2608688a300a301440b8433f88820cfa250c8ff0c1a226c2504249888609222acc55f132a1562124c24914c12d1e3f4849d09451f9e35487e6906b1aa441a4a1d91fe185c50e4acd91fa04444e843cd82820f323f3c43f0d2106160c281a28f7f0834105817a8f571f9c3d546458f7e0e1424d8644943f23fc3068a1e912f281c5668cb48f57231c44b87aa82f71aa42838480820703e4081817a968b085421e49ef91fa345c25789ee9427050c2c746098c12284a5a1c14314ad2d0609283ca95830a745604315828a0c5259fc6f51601268669b85c68c8b189c2f341818c8a191c4d088f4824f06040934b0d91ea10e408881bc922323d421c891093d71a84305869092bf2d7c4af89668deb1abc4f58446844f1afc113459d87be1bd22c9c59d0b252bd60a2818e952b050c1e049c387e620b418a83c0907b325c31f88a7140e0c8c57a47b9907a349a2fcc33b15290c5609f818e85ff0ccc18a40e58bf2189c07180e505fe1ee24dac60d0d421a5a420c76b13851de65aa8b5f161a23ca34cc801074d128634c89b509411a5e34889950d2d197662388591082316c62e877918a61dcc374865d167b2e2c45b4b0b91ea22d45854aa78dd22a9a572cc5315c905360a68190967712642b3851e95cb325c572497b8a1a25ea46ec8dd11e92ce62758648843b1afc10e431b86360cbc18847cb96be1f2a59bcc6910b92cd6145874b11e51bf647986fd0e960a2a235c6bd08d52b966198727187631a442e83448f97311c5b588f518662b92132c2650f951c7662387270e392cce4558abc94072d7c5014b318c2e1e8a597c8ff0c0a2962594c33701660c4253fc32504c202e405d8a7e8e1b09bc1aa83c28d4b1fa438642f3918e1a9434b427d85e609f2593c4ab122d27964468c8b102632944f2477793c6327c68f8cb50eed10260cc860d08112c4658888f2964b108c44d8a9e96471c6c1e14b1f8a121ad45464b1d9156247440544fb85a613ea55ac65103ad155e27285568f631bfc55a809a85cb092c3d882e4956f135455b4b1b87ba239c25383e2962f32d41914b158c7e0c8a589ca0d18a52c4626b86a301a51ea626987a885c310ec1704b0f8bfe258431a4ad38c7e2b4a586c6cb0c212bde0cd83d08ccb06741e846398bfe258431c432991fa22bc33242a985520ca2578ca0312cd273668b822e92f71fa424989cc881725ec2054ad981be16ea553cc53154b31a45354aa3863a2a5a550c295154114561158514954310dc204470795aa2a9c3bc870713e20a2a450cd0b1a3634c42e3841b05e609f43f083391a5634b42578d0311412a26619828292a7329465c47b98e0a1ee2141c2830e4e2b52266c50b099915c627e88fb1a3e12bc69788930ae120de19984fa82f7005c00989528113024c044817a8a0b1c642828a88846720dc1194a6994d208ca41cc83710711226534883885e7122417942a989120aa242ecaa110b92a465508c9094d72a8464740b5816a2a9245bcba714d5111e59b8aa2888b111447e88b7088e23d223cc35f08f129ce56c88f68edf1dbc47a4a5d952223f2514ca7311fd25961eb8a5c85cf0bbc22182850666024412482e68dbb024c04e86dc84031ad4100460395e223da1a7c4cb0c05020e1a7808288af115c47e48d18e322592020c04111a1228e45188f0850f0a1c514405f8956017a31fc63f0c612b4643085af15a1095e57b825695a3322c6528cb9113a2b42585c5a1139d2aae5558d28939f23d427589ce961332041174945928a095a41ec83d1a512c1e5cb8966960b17fc34d41c5837a00c40e24a3397161bfa308c611146520c642f86e90b5e314c12cc88d18d2204c55088308137026c12c4b038bb21f1a57fc41912e12bf6270850095f704b43e84669911a19a21aec35d153d1ea63e287a895f317243654af796aa2512569ca0f15a529262e3833914912bd64f18d091a3e346c6978d2b09e3171c2784af38646281c4f18d090b452a9e6338aa695e3141c35f8ad8910f278c4434611956a2e2a146c8f306be1844069828c8eef281c69786679a12171c68d841b1a56122433344f188360ce4244877705e613c413e4aef865e2422339c423083219ca576c4e514551d1637287650e892bae46f890f03492ba64c8811495cf) (ReplayFast.packedGroup 6 0x7845ce8bad0ae223e40ef8a8711de1834478894911fa0a14004849d0d521f940a881230b3212e433e85e3016e17c424586da82a3054433e80bd03c21fb43f2857111f2077c54388ef0c1a23c44a488fd00121274354858f07de2e741e181db0a26292c3fe81bd03aa166c1bf803b0702178c31b85190d6e03f4377889508b6189411c41d591fa183455a41bd817a1fb43f287ef11fa0024306849d0d5223e40ef81db0a2623945d780010462240c2658a8d01de159435b82cf05a20aec1ee85d90bb60adc0898423037a18bc0ea873c82a3078405e88ef10f615c447c81df150e183447888d1093a1aa42c783ef173a144c149869b0bca23d42cd88bd15fa23945d78a4b0002092c3fe819108b6132c0a8447788ee128c49184cb0252121c26d8190975b23bc2e18bac96070f7c00e41d58b9a075243dc1e1142223bc05e849d0d522e74289868b024623cc5d6892311e2252447e868b03c22e744798bad11de2f0c46881df0ae2163c1f788f9150e2694354849d024617942cd8afd0d062324463851314961f943fe8ab511fa02f44728baf0002092c0c8845b0996163454680ef127e1adc43a887b1605248e468849d0d52248c23b8b3b099612c40c84ab58f6e1374089804111be07fc55a4bc3925223c257ec28511f11bfe2b287c515f9026e3738b550df60a0437a877911e61bfc04d81d113e200140c246098c1223ca2b8c0bd11de2f0c479410581f2041208fca0f140e0cc42b8411b8236047a4d9c9b30781047e08f86da96bb2d7447a4beb91ea042c3b74b7b8226042c0c781ab120606441ef842c8e0f313c56a870718b92c160e88b7a93db2c1447b49dd86960f224cdcd1f111e27b23abc99b0bc5058e3ab81630ebd0166478814500b227725f4c7fd06212f9e3fc822687a710dc1e94be58c9603b43214be38282295a45dc28f11752f8605e80c912712f7e086845697bb1dec470499392721ac426b89930a351c161928bb3123905960b2870496f71d2c4f888f5000629e40d1452196f614843314bdb89c61f143de4bd991be243c10c85b884cf099c1e041b593be06d40c24bd78456104a5eac197140723cc5aa8a0283df07dc0f742258f1a000c1124bd391e6226c26b863297a327ac08481a2979f23e4190884c973f04941f783c893b30f6c1ee44f591fe0a3c47f822b09e925f61ed897c879b09841e6499f8e3616ca205c8ff0456102a3ccc79911fd24261f283f1121120de3b583e2902709a441b479986c209bc138822b10a912963b589d883eb23f41a581f483fb12940fe47739916329443285af111a2e7c40945f58bea12fa024c1e314c6083402488f4803b22bc00e899f0f311c1e56a87070ee6316a5e6c5990be617b25e5ca071793161465a4bc791ee276c49749018b8a2402205c8ff08161032564c1130222190a416cd05159115b62bb8aaa815f15b4057426d84da20b25e2c3ed06c20f225e1c50712712f0609888ee86cb0d941e04ba794de16ca004c85100112e6e2658a8c80131fec00446ad91e20fb43564747974e1d1a5b9c3350441241e38c890696a7141c26987e90aca2d2624e86a90a4d28fe1a988fa84eb1ff413a845a8fbf02d410f8b008c8b191447747b18fbe23fa072c5f501c9041e08388f08c231ec4479409b81360be617c86108117022c51f4b4585f22e6a57bc0a116e517ae2f588ee95df2d2447847e78fce23da2cec0930b392afe38d830a8b23187c2c849dd968a23c21fbc9dd11f909261fb8248936b26d447b4ab796a623c230ac61511ed040e007810282f705ec47b46658cca23fa550caf711fd1ea63d488f891432adc47c4855954223fa179c2f311ed1a9635288f88f0b2284278436987de2152087c3690336043a2a7c54f11fd1aae42586aa8d2f1a5c47b46998f121a62266c7850999288e3c28abe901b1fbc4064225844a32aa0aecaef02b9007651188fe8033007400c81848043008400f8184977f23dc30686a30d2d2ef610686bf0379196632c81c8977702b415b488791f634144434bb991ee276c4bf4bb791fa110c3204b938b2e2e4a5dac37508ad2a0654080ac97670d544704bb1862a16ca533c6a111e527ae0b98ba514cd258e38d8b9c8fe723dc48189ea8f931f243f981c08e6f22ac51a44e1814e13822fdc5fb0bcd06fe019802f037d0c7e18f831712c5157e39b83dd0e6203c2112ccad05fa0892270c6b7034a13842af41518a662a320a7c14f02a21d0a5d7c96d018a031c472877b11812eb647785970dd52eae47c832100fa0aba5d4c39d03492e9e4c287428bbb08c41c441078bba05cc02b8106974b05cc011816a97470f5c1a988d2942b28540c74b3191fe22c45984ae391fe0a545714ba191ea26bc2ff88dc973f34bc68f89e3141e0b762c28cb88537005c008829b08760b725cec125078518de31b85250a3e081c3f782ae8fab251c3a047cd8f9a1f5448545918b8616425cdc61112cd2e564798b938d4226764ce88f282cf23f42d2845f02ce213c4854215822208540e44b9189561d5a5c4c59b07f92e1e47b869d0d721a525bdc8f50d7e198a278cd151a16346c51c8d3109e1017647883f300ba2d4a079cb5f11962dec079405189560142308c28104462c8456b8b610b4e1844479436386ca0d8c48e4b8591fa091c1b18a5c93db34bc2e389ec96ff23d435f895a96fb))) (q (q (ReplayFast.packedGroup 6 0x6442888273050a0e243c880e710d603f405688ed056e06bc20f882105c5208e47b8a3d094e23d432184b109ca0642410c32f13f50e2647c8817177500de47780370ade1a9c2f1859b0711205e21184190a9d1d5e38d8269163517a63ab85e89023208c41387608fab208440e87608a47205c408876082e723c40ba8b2702e5123612586f314b907f624681fc850f09bc143438d871a148a3e6c0a914a11f1647f8783143d0ad64f1899a807300e401982b48f6f2d4456b47af91662ce2310c62111591e9e21187a68f0f03cc56d47798f8a2dc239cc7ef12b109de255827708b509ee461827a848f0fb450d8247074903e607c8caa8dff0c845ad46f59076215c44f8c5286832d54079429b8ffa0a541ba426787e6099a121c3410132090c14d45bb850216ea2b1c4eb0ff2158a1b2c00f002e0d92376c26f04e20d9236bc6e910b2314c27f8ac68c7b132c23345c991ea2db40cb8b55172e257a2abc8f717322f544b3437591561c821b2c22b160e230c50143458a22155c0c8430795b622dc5ea8b96842701f43d7404d974a01340b941a9823a04b42d2409191e202cc54780df044602d400580bd11ee144c5cb80b9017623f4221834b095e345c1f68a5d170a04445db821313a20c5448e837b188e23cc5aa81b316c6180447786a11a6e0f2409283d706e20dd41b98b0118663414476810f0dea1c9c2448d6101e62d7c42c8adb0dd2314c634885d163206a43ef800b16aa2d8c30080b3151e037c59f80f3017a2e5c56d823311fa0d2c4788213188e2e1448e813f07da23dc28988f307920f5c39388590222110c4e88375021e35844768d0518660f540928d3716be06cc49881d101220bf41d684af1a2e0d94184830713a6330436b8b6d03622dcc356863d17ce325c3c38b08835316ec0fa81850b922e943bc820d036206a44b3848116da2e0461d8a1319820c2436b8345058a249236bc8d11a0a345c5ba8b8b12ce2b9456086e3168d0dee47f88c306f50d3647f8437069a1042342cb79171d12b6623872715b9109e47f8289095910962138424836b293c0da4679893a18da308c09f0c21192e26b85268c23028455945e58b0a23e22d4c6b7060514be134823887270d641f783930f8d0e561ac8113072a1f0226dc94716750ed61da894289a700bc47d44bd86f623fa1ddc02f11f50e662538836806323d40888ba512222c340188bd0803b007447f43038d462bf20f0c3eb04d20f020efc8f50d7e13ac37641db91de12742f141d58d7e27f20e3c8f30c1a1b6a0b4c5f311dd058626986fe82a312ac1f7816a829b2d5430840f98f9a32b2020c9eb11ad00ee53c873913e100be017835506ae2392017c0bd02a20c0c43d871b03c2077c0ed8513005e1a1434586830cf214140e3800904c225b413481b311de127401d859b0bca23cc0928b9f1092053426580f902c223c201dc0090f6e044c01d884f173e23c409185e7026e22f402088f503fe2f9432585a907ba04bc0b487d480771edc08981b311e204dc45e804111ea07fc01d41c783be2a1c47988f917c223ba0a6c8f3151a03bc317856b091503e61ef81910de61b7c3968aa88077190c32583df09b60642017c1df038e00bc0a88303061202f443d81e103be076c289826911de23444b681b300761edc08980f9024a2e7c1e4839911e222f402081ff0299071e54388f311f22f8447740f983be07840a8887b11de25b428981db017a0c24181802f04d200ec130871b11e61edc08988d10366183447888bd008223d40ff8ae703221c0c0998746807723440d988b904c21c6c01d80f911e205841bf83810776075401b8ba50345058647980f911a206cc45c849d0d522ad45b4816111e6183446881b3093a1aa400485650ace15a42b581c7099614641ef819108fe1bcc09d86190916212c08d84bc838f23cc306803b0b3603f43e9886710de2bfa0b0ca8d0a3e081c26884cb109a0f7c0c880030de606f43988aa8805f054413480bd02a20c240ef851311e6247c3518bef11e600bc5f088ee805f21ec47980bd02a20c24181871b03c2077c0ed851317da14bc4b6802f11a223ba017c6a3151a15ac2b485670aca247c47c88d503aa06cc0b08037005e00cc5e18191069e071c478416180121a8c47781550fda23c40b0859b01f200ec3e983fd03462e9433583ef015216e20b0c7b7117a04dc089804111ea2b9c0ff85a90e7a25840b086d68a5f02f428988f30d462fb4546815106060c2448f887b11f22354004871b03c2077c5da82ad03662f0c477849d11a223c40c8834f127e23d42c6852f117a2e241f14bef92e2284421188f90fd2135c1ce8a990efd182e371860a97db05441818309123e21ec47c88d5040e132c5da82ad03662f0c0c888d111dd2f0e40086f30db92b9e47a86bf15ce192a5dac151018a22aa57fc1530cd52bf62688a8c956b0fbc1e44a1195fe23fa49dc6a111e51f3e3e787148e671ccc39885e490f705440f081df12da23c447e813716d20fb40868bb48c7b12ac45145db88320f4a2b8c4cb0a39136e379863c88ef1e4449d41078306041a168c419051210ec209429391ea185c4e742658462099211cc3331315075647c8285046905460a8892911e105460a888f2837b23f437984f30961054647781e11422234405e849d0d52163c1f78b9d0a2623c44a48bad08ee) (ReplayFast.packedGroup 6 0x3cc5af8adb0dd229d427f8aa510c216bc4468ca31972283c4f18d1f1a5e171c20d82a90fc20ce44f78d09140e32d464f8c8b15aa313c61d8b7514da20ec01d8ace8bf7126c2fd4107820e23c24c6ca8f0ea607ea4b6cb0101bd259e27e8ae111f50076239801c820f0bbc17581068f430c843f7815489df122c27787a092b32c0417c47cb91ea23cc5aa874b0f95251647881831241056e0ab815b0e85250e37388ca8e631cc43b0493396ea2cf2309c61311f1037e06f844716322b62498c28116011a1641786848f0f1b2c3738601011e1e1a488c6cb0dce18044658786921331ac53548ed98d62a4242ecc6b10b9235e6348a908deb283437a48c5941a3152374c6e90de922f63748c54916f2e3445b483b971a259a3efc7df16c51bee3ef8b6480171f7c00540b5816a2d8a373c0b516c91b2e05a800a8d5f1b9c36542f98dce1bea140c6e716c1091e14086ae84470a0411140df81be1aba068c28501a1005600a8246806300c4478414d85f205321b3c01506cd0ca61ac832884f709ec47f480b960623fa3bac83b11ed1a7e1eb880a8c3f187c34f45db8512176a2b7c08d0add09de3ba88fe84eb0fbc13b413d87de09d2081c13d02051f3605087cc907714344e547e7896e06423ecc79114091a1630086848f0f2b6c53446858f0e29a20e8c0df0445023e47a8b6b0e961a1201dc1d10032293c01d408b8bfe023c2e1859701151e2605a800b16ca18022f4c473103d175e2f488ee8b5704c4477436786ce2312293cae917b1125647984d7133903d607a8a2d11dd12461f7896d125911c611487d881eb23bc442887f0f161e2423888b90f1619443c4850301e911c647b89030fcd07f62d5883a81eb23bc24a888513621fa4248818b0e8a11c44798bd309ae149c069862f01ea2a2c29485d703f9124647787890f1626c444287e911e61ac426b8933092218ba303cc47189e181a443cd0510c216bc4c688869147291c477444f87de0fb4128432986960ca4227475782021d5c478432982420ca243dc0cd1559219e48989f88c6b0fbc5cf8b4104de0c52311cac30b3626a40e388f30c4618d242bc465062a23c241dcb351289209e47988ef0d42166431a812b0bd9208e3b2871490430a540bb4811852a28d448980d09017049452d84a28fb324243eac9fb07911e7619b843084430fc4110479b93be293c16f4793864229c23abc12511a517762ee88fa8db31a640c8469f972623ca321c20d041609ca2cec333086115be04e84730b3914f601785130901148e64b863087a70a541e94451957223fa20fcc8311f222745e443a791ee141c34740f1893a03c21c4c8f50bfe1afc46f437b9496136211fc8ff052a1f5a0d7c3ed13b90576009800d069208fa0acc6a309ae2a6a00bc017001e004c47f869306f5039e47b85070d461a42068c26f1156247403e880a81571fa450b40a38fde0ada036c1590b1500de38d826904c223c41ee83e30956148c3ea881111f60d2c01b80130146034447b896d028228f447a8b1b104a214442789ab156a2e7c4a688ef0156033416f81a5134e23cc38a806d0db21e6c3ce898e81a3028c01b81ab0e3609a41ee87d50a460f8c2538b1b09520694428884f13561b9438a88ef034a1f6c3ec82610e360b7c34f87930f361e741d386090321028e47c80a301a213e447940d191f223ec1a580a303322a1c01b801311e223dc4b681410095028e01b801304e223e41a488fb06961c6c13483dd102223c41f6852307c612ac0738037002609c447c834911f61c6c13483dd07c612ac0688a3d0cca028c477814311de23c408888f907ba1f5429183e3094e2c6c25481a5104a26ac04b844303620e2419087ef09b214cc0bd40d18e3609a447883dd07c603440a084a9035d034647a871b04d20f7440883e301a206bc47781431636209435f86430a7a15bc15140e791ee25b40a08a3d094e2c6c0d2882513562ad41e783d511de039c103807d004e23cc0f1849d0d6208342c6864281cf039c478814111f212cc1788715067a0abc20f831105820aec15e833502ba060c102816e871323e40d584b305e21c543708191144a23ca0d8c027177a05ea051c71b04d20f741f184a70952028c0d241af8e3609a41ee83e30146129c0d240a3806e23ec1a5871b04d209841ee87d50146239c4128b9f11de1d1c0d586e10322289447940e78fde2592068c3dd04d21c6c25483e2806f1c6c13483dd07c612a438d826904c223c4137831511f60d2c1ee87d50a460f8c255875713562ad45cf88ef006e0664479806d11f22a1c27c860501a223da01bc8fb0eae1c6c13088f104de0c541a58b9f07ba00dc3a340d1947a23d2036c19907ba275c52981a5134e1c543c984511482215201bc8ef093a23ec1a582690e360984478826f062a1d5c1ee83e3095622ac5cf8825114608340d988111046098438d826911e209bc18a88fb06961d5c5cf83dd0e821fbc4a688f9067a23bc55a83d507da0f8c25588ab021a05c403688a3041a2bbc0d988110faa039c130871b04d223c4137831511f60d2c3ab8b9f07ba1d043f7894d11f20cf455a83ed07c612ac455810d02e201b44128aef114606cc40887d5035e13940c884b10266000c0688817050a00da0d7c8f907aa083414286430362085c47680ad06fe0ada073c8f50416085c2d884a70962)) (q (ReplayFast.packedGroup 6 0x29ec111800711fa0d8421b88f10c8223e4000800f057a0bbc0c28b1916422b5c373858519060f4c14a8727186612bc68b8c4704e2219c376822b11e62d5447a8b6b011e30ec5cb874b0d0a0c1c627885914ea217456a89091916218465282dd160216ec567828b0e3a107c1918331111a23f42578d171982341422e834282cf23bc0b382c708c200b45d843e18dc623f438b80010fd21a7c1f080ab0fd206640d0819d11ee23cc47a86a31136135c3b180d305be23ba1f0c31517890e464718b68871f23f447883ed06c20c54455810d178a0dcc22b4387852a23e419082af040e23c45d5831511e6000c47e83d303320fb421b8361176209c443388ab045623d408688f712c201345338633041a1d2443486d30c910d0e6828a7b160216ec567828b0e3a107c5038d0913de0d0c20d82a90fc234dc19c42c791fa23c41f6836111de2d0424e82c7034223dc48281230a0e172a163c8fd176223c215ec295124a0ac415b82070fde23bc24e816708cd08d625987ef0e7d061e477849d08ce059e35888f281fb22ac5d840c982822e7a051c6dd07c102760468093013a108c20c85b70c2501ee0928b6880df144c186400f94ee23c2006c8f30c1a1252003c8fb06a623c437980010e2e23bc0c38aa914ee003c0a0881f173e0034007869911f223ec4d5800f11e223ec081869911f20a3c1a984190002050438b86f3030e2aa440f8413088a2ad41ea83cf173e29dc6198b191a6e214442783ef1602087c36588ef19061c9c6828801188e23d45b5800711ea003c47888fb0d3223e41478353083200040a087170de6061c554881f082611145cf8a7711de141c017893b0d7e01bc03d833d0e8d01ee34c88f901fa2492037c8f50c2e1c5c24e87470e821654370880d121a0872003cb9913022a3c06f86e70c02122442c84ff000e1a6447c828f11f60d4c20c800111e2003c0a087170de6061c554881f08262ad41ea80bd13ea24ac03d831b08e1001e53d8753093a1d1c140874119820cf4370872916ea1fbc3f287ed056e0abc56d865b00de081c53a8a6d154a30ec6278ad51916329416e88650592283c4f180a3019208d416385db080610d417481b51a2a02b44ae86fd1a3e001c5d281eb0e3a224c55581130d6a20f40b388810925028e3f782bd0621003647284f3001a04cc3a3400d8d3223e414788fb06a610642098435156a0f541e78b9f0e2e200437986df17862eac006849d009e1d0405680a281fb0af42b9400f91e223ec38b86f3030e2aa453b884f11de1a6447c8419051e0d4c400800111ee141c1c38013001e18d41c7833d0dc213dc37988fb06a61c5c34c88f911de23c40c38aa9070e003c1c786e1067a23dc428884f08320a3c000832114ce0abc47982070c1a137c43688c70c6603f41c888f512c226bc25387f5106d137e007800109be23d446182d089ef127435487410c6e1fb42b386b70b7e13dc24381290bb61f021c8c00f118603da1c7c80100021b7c43f84df11ea230c168438791ee23ec34c88f908320a3c1a988010de60004279838701722eac36e887f09be204447a43878a0e23ec53b871706a62004379800d0dbe1d1c43f888511b62e7a006c6a9093a00342838851109e23ec34c88f908320a3c38b83531002000419e86e10c6e159c2b585690d6e13dc2098445070e1464479860d091602121c3c741024a2e7c1c3838f088e166c1c881a9114513ce4558856830f23bc34c88f9051e1c5c47d835311e2200437980010ed61d9447981870d3223e44d587690ece1d943b588f5116218143818aeb0d8e264435e811509160f7426885bc830f23dc28386a114ee21e427b800d001e09c40a2849f08ca11bc37f8187093a1b7c279872b0b9521e630687650ed61a6447c84190826111443c869905a223e243cc8f50d7e2baa27bc22b118623cc47b8389034a066411588c311ee23d435f89fe830f21cc43c888509ee1f1c0908186921b127438b85cb0fde0cdc18845cb81e2172a44fc28b0076095a41bc717106d207e202822b04e21192326c6c114e5157610686bf03c5137e47b85070d1d011626f80450ab9137620c8bd6892718cc31789371519118e1f68a60888f051c47843eb8ca2075a1d1c26907d60f2a19fc8ff0f1e207a187cb3701b2217211cc50711b623c20a5c0b912e5052656c8ace820f2a9448480d9913e313a02dc05b11dd035e47988f909ae226c24c84930519016e083805b0c9a052406b88f917c223ca06bc90d066609a4185405b86aa0d5c47280d7144e1dec0a488f9029608e447887ef04d2016c098858911e61ad406c844684730d541ab88e504d211d206bc26906aa0d5c472847501ae1fbc1038463093a119a0a4c709066609a40a4835711ca145a0a4c709020e0ccc13483c30292239428b410784d225d41ea88ef061e031c05e80c504720e8c38482850d66052c4798be102aa081c47883f30416137419f810706fe0e0415843a3861e23bc47c8be111e50c3e477833304d20c3c18583a30a2e243447c88f117822ee42c4805b11e603644c949b191fe10ec57149ab832e28024d4c9fb079520ee47881410d8a008c51e449f915616ca223c4d7093e119a123c247088e2c642dd466f96aa20ec47945018cde14024d3cb1915b1266e125875e907729b441d874b16da2b3a4c7c8fd095e1f7c68b80df15b2) (ReplayFast.packedGroup 6 0x23bc24e86a30e36234c54b81250fde0c845d684f2858f23e43c182c686b723fc20c835c85df144c1dd869082d731740b540f981f21e3201dca6d007619ba172cb6d07ee23d2068cc3b01a10b763a9828084cb2b6c3748a7509fe221c5528c5b0eda31720d8c24d05c903e62f880f8831b345447e8c83188e313c56a83e115a2349c694871d108e21142bd86fc82d7311c56e413986b60992023c04711f503464628106808f154c54781d10d7e2c644b6894301a21a0c5cb8adb122219ec5b688f50a9215442998753132a1aec3618d371982083435184ab11de2c0424e8d0502ce23e464182850aee252c0b58577129604fc06889950a6623bc24e816711f20a1435f88f51452231c641867b1a0a2c642a98a8f16022b640e8896d12861a0c5cb8adb12222db42a485510d761b0c69b8cc1041a12ac09c8c47094e12a4393885909fe0bbc1d782dd11ea23e409f8285145223bc35182870222110c45483151106025c02381b111ed011e023870f100a2f3c178818d1146166401b84d10a010b7668a8705186629d455282dd1ac20f8456a8c4f07ee30ea177c585163207444b6891116da23d466088fd01220d2c28c843116aa2974619898f05a6325a0b5ca7b09b22a3418187ef040e091417782eb030a2d1412b86f5187a13fc46281070b6e0794303894b11f223bc47a82870222110c18a888302d6025c0238475109a00dc0c6857e8c0f345429788f90c0e12a41f082dd1ac116de47a88fd170a0d2c088844314ba05ac15d83108aff166445142dd850a28a41a9848f10fe001c5a682dc8aef03444ca853311de12740b388f9050a1afc47a8a29118e320c3518d051632154c5478b0115b207444b689430d062e5c56d891116da15243a986bb0d8634dc660820d095610f452b88fd1a2a311c25384a90e4e21641d784ff071e35842b88a7b09b22a343f7824505de0bac0c28b4504ae2c4c61e8607154a0f822b8ca57188e320c69b8cc1055a30cc53a8aa507c22b546278c3b07ef2d544ab83f689b723e4142872112f20b040658804871f0a1451488ef06a6123c43f846f000e0b7649f82d1975a0642156c3d714fd059e3f4816683cb349c69487b912d2210c26d413987e61c242ce877d123903462a989950a661afc47a8239041a12ac21e88fd0ae223bc1568d6116322a3c5808ad9093a23e41428a291906002c0e8896d0df618044a186bb0d8634dc3518a57188e129c254872701a2127414282390d4609841eb8a7f046e146448c84d9046a18dc01787250e6a27b446a813915510346619883910b213fc168838f04de09c447c82850d7e23d45148585190608e45b68995198208343518b5516be104c5ba8a75154a218416e867d13b6034408580bd11f20c84142843103ca03543ad84b2871f136411a83030fda1f941ef84ef1092213c5d681bd03210b4652b872711f20a1447a8a290b0a23f40e8894316da1d4c69b8cc10d46163c1f783f107ca0b4453d84d906f62a3411a830305021fbc25a824508262dd401782c1071e187452683ea85bb358464188f9172e18741fb8c3b189e2b546458ca505ba283c1988967140e148c25b847310150b4647c82850b0a34dc660832109821c844bc8b97065e02e405d80cb15b61dec25988d316aa0b041ea8b5f07422dd41c742ad91f20a14514835313561064168848f14ae00040cd89ed099608d43d086ff12f208c406582ac8ae3135c3f48b4911dd146628c8ab111f11466130832512de1dfa27bc49d0ae21fca279c5710ca1137e1438314875f349c69487b9075e210c4a341198232113a247c91305a111765aa8b5e88af23fc00e87d907bd107e1428aa288272db45ba88f5167a22dc01d8b55159d0fde337803b14d90f8647c8c830ee50f4e09185ca875f2aac2c184d10af22d22067c3610d91033606780cd02cd0e4647a8a2911f50e3e64b8c8318661ba427f885f188e29d45528ca31972283c1988967140e148c56a8c4f187629b45cb802f11f50e1e47f843706c21f5a1a1c295062505ae47888f50efa05ac0148af4860315dc4b4857f15550b965ba866e856b328c4308cb90b5e283c15a42b1856e249415882070fde1a8c28e42c78f8623e215ec8fd07da07d2152c6a90cf108d63518b9a830f023c5ab80f2830309a43d541678d46192a086c419153d02764e7829303322a0a007c6a111a218240c84001813a001c47e88f1001e0f4c1f0800711fa0f4c0cc88f1001e043400081a1033a009c01688f511de23cc47b88fd06c20a5438b816700f6141c35f88e282cf0cf447c88fd046a0a94283831113ee0dcc35f8390800323f44788001071e2ec2086c007001e059c0c388f905e223f41e988f107da0a5438b836100020cf447782bd067a23e417888fd07a6066421b82950e2e0d84000827110ce08ac47988f511ee1a8408683150056009c25987ef060226fc17282e3093a1da4381878f0f6a1ecc25186490dbe060442586b90d8221c408d848f07b9043600088f905e20cf414a88fd06c22f141b9839f021a03f401384b30fde1a7a15ecb41046a009c5d8418791f20bc414a892505620adc10387ef030d059e47c88fd06c223c41f683ad086e0a5400082bd05de100c0b38bab058e0004370838711dd0b1e4778bb11156043422b83f7075e092c411838682cf001c47e88f10002003c38b83d302ce))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc47c828504160352002cb9715b629d45528695118e044c58c800b0c0220e442c84ff16be1c6c4e98ad9198223f400484a7131234dc6b08d15000a0ab46198cc11a6e23e42c28c831a2a23f405289c7132e08bc2b88c9716da22bc27586530c2d001600284d10ac215944758b6d0fa615c42e686cf075d00164cb81a503ae0f84002816b030a30ec57c803a822709c413788f9050a0a8c3df80d481db23d45b589ff0712023c3a5821d132e20e40028859030a13fc1268b75167a29d4552886101da23f41c4860d13fe0f7447a808b116212a466084a70e3609c45ec81571a0a1dec2d781ab04b206443208c9681db136c2608b971059035603c89db115607b408580d503ee220c0c18804813723bc47e808511fe002425386a3008e183447188fb0136192c269853d0d2a170c46380ed0a6a152c05f80c1022623bc04288ff008e23f425388fb0d46026c29e85c30c1a2624325849d0952238c2558535017e030426c823506062f743bd83df0ca2064436486f30e6206f2089c23511ba114c5ee877b11ea19441fd89611332055c5ec40ed810a23fc35180471312026c2698b9711fa129c47d853d163212a46b08d151a0a320c39388f90c1a23bc47d864b188e2c0410f8a7b048e1b9c3a98a8f05021ca4005860115b608cc42c84ff0b8616ec1338cc1093a238c69b85850226311c53d8cc1093a1d4c1428d370e4e161435188e107ae0c741308313123203b410f82470dce0a04394800b0c022b6c119885909fe277c1948b45192e14ca076c6b901da2c6a089cc3314ea2a9443083e10b5e2b543348c4f13c630ec5078607168a32e42b08b2d13be328c2e88c9709621f9a076c3eb0e4a18f204dc8fd010a129c47788fb04ce33045808b190ea623e41428d371ac2345407682ff068e311c61985a919061c9c47c8085095223bc17f8c471632002c580821f14f6091c3738601050a0d1c619875301da2a3c14087291072216427f88fd094e099c6608d371ac23454089812d11f20a141a382ff188e23f46608d151a0a1a2c47785c319061c9c58c800b1602087c53d82470dce18046198753151e0a04394883910b213fc1338d371ac223e42c2809b0ea62c0453d8247151e0a045aa86ae8137026c3a58457167a325c418409b9906002c10f82470dce180414087291072216427f85bb16da104c53a8aa507c22b54627809b187504b65cb8adb14ea2a9409688ef0ea62c0453d8247050216ec01d8b550d5d04b661d8c4f15aa34141f0411399061c9c47c86a3008e021447f860d11de0bfc6238b1900162c0410f8a7b048e1b9c3008285068e30cc3a980ed151e0a04394883910b213fc2dd88fd094e099c6608d371ac2345434d82a30f7e3414089808511fe23bc3df849d09521a8c023860d11f20a1447188fd095613cc2cc812307ea19e40ba88a3024a1644096870d09761bcc0c88b7b099609c425a81548227177447e86b9094e069437783dd010a23fc46386a3008e183425488f9050a0d1c17f849d0012238c458808b08ce262425587ef0fca12d451887610c6a213c0a8877d135e044c455864f144e081c2c6446788ce132c26445dd96da104c53a8aa507c22b54627809b187516a647a8b6b0e96341464187270016087c53d82470dce180454782810e5220e442c84ff16ea2cf453a8aa507c22b54627809b187513263288619032103b629a833701da136217fc33305fd118647a88b117b10e3e47f856b0ad213ba17fc2690a2d099e6938d290b52160a042c50701090706190891d04d20bfa042c08511ea17fc47c828911fa011c35188fb1312129c1c488e306a6099c47d8353008e021447a85ff11c62dac3a5800b1066129c47e838912d2262468288f905123454222890f04322bac69b864b14ee30cc660815711ce1c6c4b18bad11de2c040e0835d0cb6087c0178a8f099618541a78b9701be1e8443f84890dce0c4c6b182d70f95099e2c389ff034a0f743258a7702ae239c38d8963175a23bc32d81c1069e00bc43f8694838311844bc892282af262425488f510a2213c3a886d3173e2ad40ab86e1175a25940e081910fda13945d040ed8fde0c42042c08511f502c657c866e810b10ec47c828911fa011c351841906a628044d5819903360674151869511c6161c13380b110da21f443b8007122623bc1c78465093a240c26585bd010a18bc076859b094e16340d286ff099217722d4c845108e16a2075c8f512c2069446e84d101d62d2212ccd1511fa19dc4cb82588da71d445cf87468d930fbc2328ab711551b0647a88b5121d1ae605385a88cf312ac089888285bb047457d418d81be320c6238c3311ea1d2c5b5800b1066122442c84ff1a0a23ec68a88fd05ba2bc461d80d1189e2b541f08583132e293c17e818c8cb719444b18bac8c97141c4718a568c831b842b7463587de0fcc3b04633945a06420d8cb6d0361185e2cf864e8c130a045804607848e2db447a82dd0aed16de54780df0ea60aac2bfc1d1128623bc580828108250f164a1891115b61b5a1c9c3930789046e08d8927034905ae3a6875502d515ee3798902808f011c2ff860d11ea066454288fa8aef2dd401d455191fe0f7c045801c8a672c4c5634519867a08dc3a3450195aa23b2279cbcd11dd0fa635188c711320fa21fbc7e50ece1d021ddc49d126a02cc52585ca86bb) (q (ReplayFast.packedGroup 6 0x23e42c28c9719062e5c0388a7b0446019458c8175122230cc4a18adb0dd213fc42f8d370a0e23d4660818d188e1c9c53a8aa5194632e45078331160202fc2dd8d610c36281c31884ad05ca30ea016ca8f03f618245ba803b187603446518cb9141e0cc40e1899311f20a1469b845f1a2a23f4134833314ae0bfc384837b062a0c04682802d13c628046b08668838712b44688631140e186c6b0835310da21fc003848f11a604945d68191099608d44568155092614b452586ef090204f454a413991de264c47c8585192e320c5cb807114f6088c0328b1902ea2444619894315b61ba427f885f1a6e117c3a9850716da23d468a88fd0c1a33043518239117e09cc36181e514ae311c3938a75154a328c65c8a0f066222340e180650c1a08e452b850704e61b0c3518697117e1dd44c988f9050a001447e83370a721554121823509b21c6c2ef83df0fda1f941f180010271070e54781fb0c122dd401d8c3b095a18c450384fd1a3e13c418c8b551602205417c889f0e3904e63b484ee817f127400286a306a621f424780bf0eae2892060c441044101c647d80c11ac201c43a580650c1a29ec5cb88ef0d7e2c6469b864b02ea2c042dd8727188e341447c8585192e320c6198a7b04461b2c37386010912216427f885f0a0e345447e8cc10272070c527826684872a5c509837b0f420fbc29d84cb0af6116a0e1c22f16aa2d7a0c6c28507e609a438485f9027e163a09cc8f90b0a320c660824d0e522b6c53a8aa5194632e450783310c36281c3188ad5189e30ec5aa80b0818323ec03285070c1a1a8c47785e10d7e21fc240864b069e000448140bf866e12741a982850d46262c09c851d0002132c1ae8901032101d6464864c80e3141c49c88ee80cb01942838071127223ba038c8f9084e23ea032c06511ea23ec28385b111f224e4477406591fe019453b88fa80cb23ec0328507000a1afc12a85ff11c634dc53d8a8f02ea23fc6b18cc104462e5c52b872711de24e447c8b190b622a0c580815703190196283806511f6109c47c893911dd019619b88ff052a02fc0cc85ff123e1dbc5f588f506d60d4c4a08243013210ec170878103860194206831100e2093c1538075084902fe47f80bf14ee23ea05fc50711de0e4422988fb11fe2a4c06080bf0d260a5419b849d13161a8c54e84cb127223e447e835b0b0e11144698125010a0eec487867b024504e614a8139030217e2229c8fb127223e42c28c97190609a46238727172e30cc53d82230d9605d437386010912216427f885f11fe330454181570dda34dc61d80d1189e328c56a8cb9141e114a1c8c8ef11fe0a54301850712720e4447c4243852a09a412185f888bf141c05286b887f7325c1fd44578d4e0922229c33102d5102629884c287f7229c06c8ca2856b325c431885f1946161464080d081b3235c06c88ec81571fa405580da83af1bd40eb84ff05690fd61e8879d0fde12742e543eb9a2a325c64588a7193e283c4f1861b0cd2281c6938d29196a211c1dc89c080ef132c03b43d1866e28821d9c6a1014202a458741d7988e2c4c0eb43af852a0a6425043938aca134454641218eba1f1c22f81210abd0d4647e835117bd0dd63c58aec86c723e444d84d711722bb43094341941e278c33a863114750c1e5c187cd17010bae16082ad886202e41ba42598696238210ec2c1096507b64e981f483af1c9c55241bd87660d8c19241759602091a0b5cd630a46281c30d41578dce0d04183414989fe034443085af13c9044e0ef897c81d70e4c46940d5814202a431c409b8a0e026a055c0ab019b1b8c21f409b8226135c00280470d460d843f480cd086e0a5420488e30b662f144cf809b01aa244c47d896511de198407540d5886e1fa41b084d7070623ec4b2874e8137011c08987e9019a23d404d88fa819f035406781990bfe183453783d111e904b64778b0113be0522089c507000a23e408988f9000a011c47d836109f2238c0f080070b6609bc1388289086e1a8c24784dd11de23d42408695120621fc1a74113884e23ea06ac8e3019d00162838004814723fc4578a58810b1c6c38b865111a6240c2cb81250dd5001600288fd010a23fc34c84a9014623ba042c8fb000a23f406a804711ea17fc4718a7706a623bc47a85ff0fd2033426b86a31692021429584c281db226c3c187ac81ab001447e80d5000a1fa40668047013623ea06ac8ff0d3212a447780a38c1a00143f484d7169214ac36a863281370a5426b86a306a629dc592891f01a6238c47780858fd212745a98a9b05be1b9434f8b22800b141c47d8b1900162c0410f88f9050a011c04288ff0c1a23bc04d832116522a3c06f86e70c022b640bb8c47198226244718d370e4e35842c28c831a2a23f44e982ad186603b43518047010a23fc30684a911de238c04d82ad186623e4190828513a62c640058b01043e2ca454780df0dce180456c8177188e330469b87271ac2161464188fd000a134c29e80cb172e170c402848916aa0bac42c8b5f01e6061427f8adb15f229d401d8aa5187621846278ad51916329465c8a0f0662186c50385230dee11cc25b88af07be0644051854e800b341464187270d46011c04288ff0c1a23bc471809b055a30cc47c828502ee311c580832116522a3c06f821f0dce25e45aa80f3095610c419a800504e2) (ReplayFast.packedGroup 6 0x2a9465188631a6e2c0406f8b5f15e230ec25683fb1916283c64f8d0516d6325c2d789e30b463424503863f196a1c7417e82f7051606144d38ace812b04c41ee84370fd20cdc0598721157e09bc52982df00f6129c18a88e3012a151c4cd406591f6019447f835311c1019647d88ff013610ec6198d1511de358c0118b97192e0d4c0328b5511f232044178131188e1c9c6608295150a04cc11f842b0e42105c19b8335065e2a3c0e880b50c02122442c8d3711a60f3c1b8837f13f62c041d08d051a4e037c0ab8ae516be172411783b3036e06b409389c0813723ec04d88f90b0a325c6418b97186623d43a58b6b1602087c3658833091202fc3938c4710b213fc42f802311fe0a2469b835300ca284466080ef151e037c0ab8a75154a328c65c8a0f066205ac0c684ac817f23fc3888022813723fc47788f50bfe1afc58088fd00460a5404d80df151e1fa405983370a0e12740b38abf0e8a10240ac409b972e2c0410f86e7011e2b6c04d8c8111de23d40988d37198230cc3a58b6b0d9620cc2448d63017e2bc45aa8b5e817f325c3938c4710b213fc6198a75154a328c43188fb1876313c68280be82eb00145d683448137008c47788ff11ea04c447d8353052a34dc6608b9718661d2c5b58b01043e1b2c41984890e4e311c42c8d63192e1614077806514222a3c06f815714ea2cdc42f817511fe23bc47e88f50bfe1afc01180ef052a234435081bb0e361c5c39085070ffa0a8c2e1809b068906ee4778b0111ea23f447d85ff0d7e008c0778a8f00ca1114487821916d61a8428382a316322b645aa8acf165a173c2e8894c82eb0a2c38e8175031b30ec1b286ed055a22a416788c082eb325c25683fb15a5053e61d84ac826723fc4898a84823f0f744a640ef81661e72049c4ab087902265aa895e80cb23fc1448586805b230c5004023804623e44c988ee804700b40328cc1172e23bc011811f11f6132c0d58a7b04461b2c58c81750dce180469b85850ea6141c1f68c970696096426f83c903c22c04619858f07aa311c2dd849d08be264c11a84890e361c9c0778c830ace216427f885f01260964393849d0356137c03d83f704461b2c0ba86e70c0230cc2448c47095e132c46388c90b0a1d4c30686a3192e1d2c044887f10d621d46828d6101aa0f740d2814f155204cc0388a8f0e7a182442789cc826707fc047882504c9024e47a8b6d1286123c0388adb1ac22a3c5aa82e514ea25646828c3b0e0e16bc049411f91f623bc4c98c8314f6088c3658065163205d437386011a6e1614283802d0c1a33045cb8c9704b22c0461985bb0912047c5cb8a7b04461b2c03288ef163205d43738601005a096461984891602264c641845f093a34dc2c287530a0e0fb43068cc10d46325c35f848111c6192c2e28903142606bc03d8c4700021c6c1ea872710b2358427f885f1a0a16bc0998071151e18243948adb14ea2a946518cb9141e278c2d18d09140e18c42568c3b168a277c52784b0826729ec11186cb0dce180461984891326320c2c2808f04ca1afc22f849d050a141c30683df116227fc1ee84b10a321d0c2b382a50266205a08fc8f51286110c0888adb0dd213fc42f811f028e238c26f87bf012e34140148bbd0b5e0bfc0ce82e5188e358461d8b13095a024a08fc585192e320c11186cb163205d43738601186612244a18adb0dd213fc42f88f5160216ec1a58d3707da06bc2c78a5707aa123c62380711ac21c9c53a8a8f154a181c6518c3b197212b450786310662281c27e85a31a0a3422049c3fb0c622bca011c6a311de019430687750a0e047c049818d11b600b42f088f504e6083421e86ad00461b0c023869108be264c11a84f70a6e1fb447d83ed11ea110c5b981110a0e183446d8285069606bc1ea8183085e12cc0df81f50d4e0e94125824108b6068c427881d03760e3c01b8904823f23bc03289ed005a0fb4306850704e6083435185e111ea110c5b98b9714f6088c58c817512862b6c46d86ad12221b0c45f87751a6e0a142c28cc1192e12744c98c83160223ec2dd834b035e0f5c09283d518660fa403881830dd22a3c21784ff0c0e311c000885f18761c5c2468a751ac212b41fb83fb0c62047c1ef84ef0ed2075a110c3d7035d075e4278aa883870f74554418d8fde13da038c285066e0fb4088821b01322514171402d91f629ec111802d04c201c40c688f9083e2a3c0ba86e70ea601944778b190c121ca43658601172e2b6c11982850a0e096c2c28c831a6e231c4648d1511fa33043518c9711c229dc11b8d61072612740e1802d04c2063447c8507083e1a8c03288ef050a0c7418987fd000a23f435f808b0902171450983450de604f20e1c8f516da04e40e18d0503ad070e693830106de18da0c6c99311dd02fe47e85af07d61c9c56a407191f6019447e8005005a183428388bf0d461a542f088f5017e23e42c28c83172e29ec1118b1902ea250c56d89110d862db434b845f0ea634546608c9703ca23bc53b87751ac234dc5a180711a0a075c09c8a8f0a72155426c873507c504e60ba81fb0c1215da05fc99311dd01c638b872509ed00b647d807116da23d4619800511fa01943068cc114f6088c3518b97192e23bc283875313262c6447c8c831a6e161414281751286244456d86e909fe217c09c88c9118e00b409c88ef1326))) (q (q (ReplayFast.packedGroup 6 0x44005804511f60d2c47088ef1a0a1a64032889b19821a8403f860d004601c46b080950022011447d8287050a23bc34c88d111361834011813f028e0c5445482ad03561ff41ef8191001e164c26a8036812b01ec04a86870bd6056204ac07f008a008c1f6858f0e360d2c470807b02622344008889b0d42183404a820d0902170c48188b9099e291426380d30baa047a04ac793151e2c0458c8ad90b0a325c1a588e10e4e311c5cb821f01be244442c8c330dce232c56d8a75166e217c2d78b6d1a6e022408883ed0b1e01ec5d2871b039e2d541728c3b095a0fec50789e30b463424503863f0e3a0a2c567812d036a029c2944071850e0c84142834b091e176c0cd8b5a801723ec00583d711de01141a583ed002209841e389b4801730cc05f88f90b0a320c47786a100fe011447d8089069634141f680110c1a008c5cb8c97050a0c844e981850d2e34dc0a18b01035e2c6410f8b4f07aa002c37380710c022a3c2448ad9049a1ca456d86e909fe217c66085af02ee358406580950166328c65c8a0f13c619d46848a070c6212b461d8b550161032e61988f90b0a320c0888b97192e1a3c32181b1174a034461d86a71946092465c84ad068102fe4778131004602fc00840898696110c12083ab08c501160118045064a02ec05c8bdd11f5011628380110016341447d816b0e4e23f40048c47019623e42c28c831a6e30cc68a807f00462e5c64b828506421e4c4e98a8f03a225b437d86010912216427f885f0112231c66081770b5e35845aa8b5f01e62b6c0598ca3031a1d2c35f822f1a4e34a43dc8997108601120c6ccb916da0f145078b751a4e34a430d83b7108a281c582818d0c61022606588f90b0a325c641816b0e4e311c5cb8c3311de0044005807f00461e4c54781d112da1bec300848910b213fc42f88fb1a0a34dc68a88fd0d1e2db44658adb0166328c65c82c91982283c0bb8d61078a259c6938d29140e0edc4228631160a12b40448c3a831b29b40a7417791f20c84142835308322804247819b068622a44608231057624920b5c0cb11f2008c142817682cf1c241428a57027e0702065cd050a0e032a0acc5110b2e143c28986a1050a0c842188a311082003c493879f05bd055e35084d70fd22bdc23c40cb819623bc35080110c1a234444d84d70fd22d245168af711722a62093c6ab11362d3c5958b2d13be293c2fe84d716a61fa45a4825f034a1f6c33640cf801618045aa87de81972c0447781310e4e311c5cb801111fa019401180ef151e074458c896d122221644a18adb198234dc56c80cf004601fc190828511f628fc20c8a01091e066c3908a35123a230411882bb01960ae2067cd6105ca23f468a8ae51a4e34a44238845093a1adc0b340bf8d3223ec44d86a10c1a26d41d789ed0a1e1e2c51584cf098e09cc2a685490a5a2e5406983dd07c617542e6871b097e284c39081a50dde04f204dc4ad15890256289859c80ff026c47c802306420a145948a8f03a2330469b8585190602545cb8c9711f634141a58b0101be1b9c3c3808f15b623840bb8c3301661ba465184ff10c632e42d78a0f13c6049c04d88f9002223d447786a1050a008c05f8177012a23ec1a5860d10fa10dc00080cf0a26144421881b30b2e289439b807f01fa297a067c8fb0022026c47c88f511de1a841428023017e05dc000841910fe21dc04a834b11c20a1c19086bf07da183424088e312062a541e4807b133e06ac27281ff08d209c40c782af067a0dcc1ec80cf06a1049e6b085a31a12281c31884ad18762bc45aa8b5e81fb0aec40240cf904a118205fcb97002223d4477809b11f2008c190828516522a3c0e8809511f62c0406f86e7011e2b6c3c38d05198234dc2c28c83192e1a3c4da85130a1e050c481845d0b3a08840008af1016630cc6b086f5194630ec27f8863197212b42d78340816730cc6238727154d026e47786a1012a0fb447a801100461afc04d8325037a051c5b3409b8136004447a86bf11de04c41ba88fb0002240c0bd409b9ac2004447a88ef00ca345c0988c33198234dc04a874b16d6008c5cb88fb1a0a12bc580821f0d9620cc244809b01de2a3c06f86e70f95026e46888f50d7e05ec2e18362812b008c04a8325017602e45ee88fa812b008c00888f511fa23bc03288f9050a161464b8c8302ee311c1c4860d0d7e27fc33b8b9718661d2c5b580ef151e074436588330912216427f885f012a35846608d37013607445aa80b48137023c56d8a75154a328c65c8a0f0662186c5038631095a30ec578896d16aa2d7a04ac01111ea23f4477806511f216146418c331a6e0e2430686bf13fe19dc68a874b16d6008c5cb8c97198203bc410800b06422a3c623883303a2122442c896d09fe1b9c5aa885f011e2d7c56d8af114ea30ec256863107f60c8c503833109fa347c44988fb11f20a244e989971a5e171c20d82a90fc20ce46958d1b1a0a3422032c08b06ea234436c401191f623fc0328095052a19945508387022210dc09980fd002200541bb865e812b025447a806511fe008c35f83250a26033a04ac8ff052a019404a88f9084e23ea04ac8fb11de04c46238b97186623d43a58b6b11fe01945aa882f106612241d9838708461a842ff87630cee21646b18023192e109c64084ff0d7e330404a8a8f03a202d40478adb14ea) (ReplayFast.packedGroup 6 0x97c2df8a2707be225445587a30366064409d807b173e025204dc00b028223ec017804511c2025c03b871b135635841428585013502fe47c893911dd02de05b86a3001623ec02280110c1a00bc0a0858513560a145588d610012025c47788d1093a01dc38d809b0fde1e8426c847f099615a42b583df0916275442584ee816f23e449c88ee813729ec11186cb1602091c3738601163216ec47d800b008a016c00888ef1a6e264c641845f012e1d4c0048c330e4e1a8c6608c47005e34140a08c9707a22fa4547855b07f20a040f283dd0e52277c2cc88390b4e216403f84ff0166217c65185af1972283c4f186691a2a0fb403d86c502d2076a03bc8ef11a20a1423a830b173a163c3d08bad00ee04f204bc00b041605040498004810f0f54210832b03dd01fe59e874b082501c609286ea808b141c00588fb010e011464188f9005e325c03888f511f6011447c88ef010e23f41f6800b00461afc01782ff0e4e050403d8c4718660a1c66086a10b0a320c3a58b6b0022183464b8a7b0ea60fa41118d37125a1b2c38d8271160220cc12386e7011e20e442c84ff00fe12741fb828511ea0f441fa87ef0ca6165423f80b708f501fe547860916ea2cf4059807f110d01c647d88fd050e0a142608271009a35845b588f50e961e7454781d10d9620cc1f6802318660bfc66085851a6e2c0406f8b550dce2d7c0798b7510722cf432e8070810f011447c88f50022183400588fb005e021c2ce8431050a1ff426086bf07121c6c4ff83dd006e00141f140878a0e011447c800b11f600bc47780870e36021423a84cb0f41021e477804511f2002c47d802f093a0a1417f801111ea022c45886a10282021c03d8b9f000a240404a84cb0a3a2034242409583220f7c3798120810f2ac424e82ff050a23d445886a10c1a002c043860d13fe19f409140878b96203425a86bf0712086401b800507c501fe6b0804d8456176a022c8f50022002c47d802f0282226c4778045064a013400888ef00ca23d2026c8fd00f6252438d86a109ae0354026407189fe02cc44340458a0e24e2016c43f1271008e1eb83cc802323ec02288ff11f6002c008829500e223ec008800b005e23fc14a831b0856050403f800b11f623d400888ef076623fc0178325052a17fc0a0819f034222ac23a846f065a00b400588fb11ea004401188ff005e067c0d088ab08ea0c9419688ef028211bc14d88d107661afc47e838914a61c5c0ba407f92ee25c421a84170062021c238407191f21304137827109e901164d8800a806325745a5402d91fe267c1c38a53084627a2011c00b005e23fc14a831b02822af4594826f04e20c9c28a8451045607c421a8470802323bc4c988ff001623ec0178813052a1a8c47a85ff028223e41a68411142223f40028445033e068445587ff08ca141c25a86bf16762bac377845a80170114005834b11f5002e47d800b00fe01142218acd1486008c00888f906420a145c28091005a0c5403e80fd062100b647c8321050a2da41b98371124a0aec1884011808a00441a588fa802301fc0058b8500e20c540d588fb004605144778011008a00c409888e111a212bc6828b011a2e020458c8727188e2e5c619821f0d962d5405a8601091221646608d3701de00b45478d6101be2b640798adb15ca0b9435f817a8103226c51684d70c2501c601888ef0022011447d88e107da1a84306858f00f61c6c2f5804d96a614a2018c8ef0022008c03f80450016110c56688fb012223441d4811107ce0fb444d860d0286170c0d788b907aa0dcc1b8815714860a14190843106360aec10482b90102013200ac21716e5002e022807f00462e5c64b88fb1a0a0d2c0448cc11a6e23845808c33043e01c4008800b008a23ec47786a107da183444d81310d32234400a850f0d0e14441ef8597144a20944158097002200c4306889b11de002c02288fb06961a6446880150a1e0f7c2888a2510521e8c41588190b2e1a1c35083ed012a2d34070811b001e1b943b287950e29025e2c7807b0e3603845548765023501c647c8c8302ee16140b38793050a0c846b08b55188e2a3c4e980b50e4e037c0c2868501e62d7c42c8adb09fe02cc42f8ca30b5e32e450789e30b4634245038631095a30ec0588b1915b1005603888ef0022011447d834b11c21a64468889b0d420fb43068015041a238c24081af0b1e01ec2e189030e3622e426784c713ae2e5406987a5034a17540ad40158022002c6608d05192e01c4640804511f60d2c47088ef02621c9c6238b9711921a640328b01043e049c488885909fe1b9c4658adb0166328c43185af0d4200c46b08b6d11a2226c03f811108860fb40118b73013604fc0a2823d012a0f2c390832f002a0c540d5809703221c3c2cb81c7039a074c4d4409b869623846198d37011204441f681af0b1e2e9438d81cf13ae1f745aa8cb916be283c5ba89e314da168c61d809a802b00541b9865e812b051c09f88ef02620044022869911a2226c306871b115606ac1ef8191001e28942c984d5104a20ac0e140318022011447d834b11de1a6403286a107da01fc3068507052a00c410688e3090206bc2c7890310ce06ac1bf810f093d00c6044834b0222110c1f68031027e051404a891316ba22aa04ac3cb012a00541b98366812b0c544618b5c8063163c489803080e3)) (q (ReplayFast.packedGroup 6 0x13e400588f509d603bc45986bf1592192415988fb16fe1fe404e88ef0d420d2c4688081064223ec47783ed069610641478001013609bc138812d028200bc0438bd70ae608ac5b48045086610a4018806b09660adc03e8381026e1cda040c127010223d435f800b16fe22cc10c84eb15920acc3fc88ef0d420fb41a5810502822524107807b0e36044c0a88921012a1122082c6a10bc204b42a086f10e2e02fa040c603028200bc4a4807b008a1c6c08981d90ff2129c040810483b311240a881d90422021c0a088fd06960a141cf831b075200c2093c5970c52049a096c6a10bc2143c4f6411b911a283c0c6870104fa34bc08d40ef91ea027447e84f911f623bc35083ed069623fc20c828f0d7e026c13782710816141c34a409d91fa23ec005809d1192231c077812d001623ec1a588e101c903be47d800b025a03ba0ebc9a303a716bc50781cf911a1c040e6c18d1a5e0726154811b8b8e05f2077c00b0236006400188fb11fa0d2c470809d09f22c0447783ed1a6e341447a8b7f0d7e22cc275878d05662b240d28b6b043e23d43a581ab09d622cc64187271866311c47e84f9064212bc68b8cc116aa02d4047883910b213fc0778a8f01be2d7c03b8b75016621842d7888d03920a143fc88fd06960004436887f086e26dc1cd82f105a612cc18882070a2611dc00741c9831a0aa40be85c71a5e1c045078953191612b461d8a33159e2c6456c41c38966081c007411b91f623f41a588e1013a231c464800b023604b407241c191de17ac4c38826837f32d416a41bd89fa223a0ddc4fd1a4106de4f1888e836b278c69041b19946218a0d5c6cb1065066e3658600831b358438941839ac220220becd610e5d05e66b1871282ef358c39741758fde0c420b7c4ef11fd003e00788f282d725ac175415b86a6123a0a5c5e911fd035e4c280d68027004c0a5401d803a23fa0acc36110cd0056220801481ab035447b40f781ee23da03ac07511ed030610b80c082af0b94479414f8bf623ba0a4c3b311e5051e357813b848e0a02096c8fd0696024452e82d30861039651187f90f06183447786a111ea2dfc45986bf09d6086414982b30c92195c4dc84a70936039425f823b109225340808650823723ec47e83ed02360444096411b801623ec08d860d11fa0fb447a88b30d7e13ac564812d86420a140f6411b91f623f41a5809d11f2046c3cc89488237002c47f88fb11fa0d2c1f68085083a23fc099809109f502165cb800b144623ec47e834b11c22c0410f88ef1a6e046c3f48b53010a1e6c3db411b988e1c9c61986cb11ea1d2c5b58833091221643738c33011e2b6c08d409d91fe23f447d800b051e161c2d884f915061fe4222809d02760504096413b91ea1afc00581df11fa23fc47786a10a0e238c151899f0b86044c129817908aa1604467885b119a05f41b4412d8342067c24f402386960fb4011412788e6287208fc9e905bd01e635f850700f1046e47e8cc100a62bc45aa8b5e82271294089410f89fe2182086c6f1017d0416275855881f31e342f780f881fb30cc0a740f78d3a2df206ac8c90d861a52069c7f908b5032e5378b68817f1fe43af40b781c2249c2f581a4815b0f8c0a88760815323fc45987c4814f1c6c54b409b8d4217fc54a84c51469025e47a88b50d82276204ac8ef09362552040c8ef0936245203cc4a70ace158a03bc8f516d61d2c499405b8ada15e418040538e4e311c53a8b371a2e23ec2578d051ac630ec25680d907c21cec0a484271901004647f828f0219002e008800b069623ea005c077001623bc46888f911361834040878b02ad002e47d801100160d541ab805b00a601e445588a880a7002c02d808700220d5c1aa802f11de01dc30688fd028223d44588095115210c414283210e360efc45587fd066a0e6403e86bf00ca2bac259876503060afc0298213095607640b7405b80220d5c4ba800b005e23bc35080770c1a23f41ac8141000a025c02d828511a2026c3d087ef040e132c26c8a2711560c2c48c87fd08b61bbc37986b70322240c2c9409b8a0e0024142860d08ea0f445f480531156156c3b387690eca289c24582070925025e002800b005e23bc03b860d11fa23d4458808b012a2ac4142849d0712141c35f88d113fe086402987a10fde132c1ce84c880a711d45f48052812b134c17f407791fe00441a988fa80a71c6c1f14045879e0f941e440118a0e002c03b88fd002209c44a44011801623ec022807711fa2e1402988ef08862b341d4811107ce0fb400a8a5d0416004401789db145e2714197831b08620a5c11e82cb11f20ed407b86590c45014e00588fb005e011403b88fd07da110c08883e7159a29745c2820b028223bc49c849d11f20a144a4827113b628bc0d783d506e20dcc15882bb15020b0c02981c880ef004403b88ef11a223e426b88f91136183430f88b902ad01de00588fb005e01dc02281410416016c008860d00f210c4142808711de1ff419a84c10d422344004871b04e209bc455884113b606cc08580f7020a28bc2cd81f1012e081c04a889b0d3229140c8409787fa1f4c1fc866b02a202a40538b1a812b0a145e78805174a0f940564077817e004447d80b711c2002c34588c711921a8c022805b0c1a00bc0a089ab012e14144778077093a1c6c04d87ef0f42136423f82070996) (ReplayFast.packedGroup 6 0x1c4400788f7028223ec1a9806f13ea0844102809b164601cc1ea829508e1026e00788f7028201bc4fa820d019623ec1a9809b11ea02dc30280f5157502de00788f7028201bc4fa8205042223ec1a9804512e21054039c0bd052a0c6a037c07301ca032c47d8353001e23dc0a080450e4e02ec04d8b6b11ea1d2c0d58b991866122462388591a6e06640cf81a105362d5405a808f15b629d459b806f1162101c44d89e9115616cc2c783c308ca34541f88b0107aa03844d68cc1157a130439080bd151e320419784751256037c05983b10fd60bd42ab886101fa322c4a98a0f0662223405b84a70eb21bdc6828c970eed02de47a80f5016e226c37280ef06bd02de4588aeb0e32226c07a88f5116226440f380b70d6a069414686e501dd01be00788f70342067c47d8353028222ac2c783c307e201ba077c4cf0b6a19440af858a81c30e640708b1a80df0d4c47b8141017a0a54495842b00dd032e47c80cb001e23dc0a089f5040a08441448573017a0cbc0f481f711f60d4c23840cb91f2003c47b819f0342032a072c00f031623da070c52711e9032e05e8736818319542de4053988e29d43938b3711fa23ec2578d051a2e014a037c3cf13f60cbc307405380a601ba05dc21f160102e6580824680e723f421b800f11ee02f414a814106360d844958b770b6609c41378bd7045601cc0f1821108e223ea05bc8f50b3e04540cc8520813723dc0cb892e8107129c05f406f962630ec15a8c4f0b5e2b5444683fb01050196112803080a3165c45140358b0a21844a982c90235005e430895303a5004e06f8b00801f23bc00580511446004c47d86f7001e00d430688d107be1a640518a6f002d00d6007829511fd005e468829f05421fe43508a231582240c0d98397115624742c7846f04ea069a007c0130016014437b86a11446019447d80170c1a22bc3c1889b00121de45b788d107be1a6435580a31582240c0d985970b260f7400781c7040e00d4190881702d6056c04d8b5a806b02e446981251146191407080b7025e0b1c3728715107e059200bc0130016014409886f70d42288c03288fb11fe0d4c53b8a9f097a005c099819d0e42234c169812506fa08b450a8b5b10ae247418a87eb01a612ac0378034817309bc4898b1c813708c415c406f83e6113448181a680a3014447d816711f10146477800b0ff2004c37b806511f623e42d888af0642014440088030a22234423980c103210146005806500a223ec47c85b106420a14260806f0f221e3c4f6886b06260b040e1406f91f20a14005801300ca23ec2d888af0c1a0c8440b897900de0c4c05c80bb05a60b043bd88c10966249446886ff040e2f0c0d9809a8183139c14280ee813711dc0c8405180161fe400986f700ca23ec47c85b1115e0c8413788d101ca144c184891d036611cc02883df09ce03ba028c06511f623e42d8800b11a209bc072891d036611cc085827101721dec18a83090026026c38d87f907321a8400486f7115e183419080cb102e030417882e905da2dc43de84e7032211f45e181a5055e166410383fd017e18d402887d481df1ef423482f10965039600588fb0026019404d843111f1026e46888f90b620c8418280e51002200c1ef851108e6139c04d40e5860a234447c85b10582032e45788f9064212cc103807d115606cc2398817124a2f0c0c884e70c41027644881cc812b1dec47040919a1206f40da89f3031a0722042c4a701a5019647a85ff11f61afc03285ab04d2295c47c8145027e238c289897280cb23bc009800b11ea22d42ff81df161613ac1c488fb0122025451180650ff20d4c53b88d30ca2275c468808480cb019447f40958122002c3fc801311ea0e2445a85ff03be2c2c27586bf11f623e41908285062625e40378a97017202ec47182270ef611942548b1b0ca20254239809b88d2087204ac2d70b0d024600587f900261bdc47a8389116a17fc0ef86bf0e3600dc04b8005017d021614e89b8810705e450782a90c5a05da040c17d055101ae20d8891036e12bc68a40319412171c68489f2802b34240da401391f623f41a588e10016004c47c806b005e226c3c188a1022223bc1f68031035e163c03d804507aa1c6c52e8091088600541cf82d3059a0b6c18d83a902ea08245298149174a072a018c8fb002601ac47e834b0016051409f803111f623f4009806b069600bc4778143027e051400588f911361e0c450860d02621fe4350871b04de247452e823d05a607040ba83dd13ce0e2a018ca5d047a0b4c390402f91fa0fb41a5802f11fe23f41a5826f04e200c4065827a805f00bc1e5406b801623d427585ff11f623f447788f90ff20fb41a588e100d606bc2c7871b13ae02043c1889b16fe22cc45089b8810323ec47e88ef026201ac1f6858f0f320212035c8fb11fa0d2c47088f50d7e17fc47781310d42002c0a08143010a1a5c17988c901c90136623872710b100c647e83ed069623fc48987b0805f23f41f6834b11fe1b345d38371153d004e47d88fd005e0d2c041826904da004c4e1402f91f6002c018802f013a23f427c88fb11de1a841f6834b001623d4054841914ee0a3c1de87f90d7e13ac04d81df11a20acc38d826f04e2013447785c302860a740d789d7137101360268696805f23ec005802f006323f41a58a5d01220b4c218402f91fa)))) (q (q (ReplayFast.packedGroup 6 0x3d447e86f7000221f4477849d01e214741ee84cb042228943ab871b017d054e47786a3096e07dc05f82110e462eb20a2c8f3009e23ec0808103023203d400088f5028a23ec479804f0d46040408181190bb6036a0a2c8fd11e2001410288ee8233141c02740f5809e040c47988fb02021a8c07a85071402036a07ac10311f623d408c88f081b723e407a84d70fd2036a08cc16511dd040e47988fb150623e40818507009d040e49c88ee8203002c47840e986b21192039c45f1751013e479804f11f601cc47740c98e361c64328896308ca040412840739402264c47c404f91e623d4027865301ae071c440886d11de1ac42cc86da80db23d432981f309d623f432388f10256121a027c04f130223c2027c8f501ae071c43f88f711e60d3c027806d0e3623ec1a988ef0ca21c644788597125a234c08c807080db23cc47d81ed11ee013c47a88f301ae071c47d888110fe01cc47881410ff200041a9834f11fa1bdc0f4806c80e72f8c478404f91e6035c0e3887f11ea0d3c43e88f711de264c47c828900e61c6c47d83530452176c33888fd086a194447881790282234c518804f028901ce47788fb0192159c00188f3132623e42ed88fd0512127435888f701d21fbc0398509020623c2074c0d70bb623f40e382890ce221dc47b88f3073a059c00083990a06150c29f8a550cc5032606b88f311de264c47c88fb0bb60d4c0e3887710fa23dc06480d711e623bc4c988f911f6176c68a88fd0b0a325c6198c8311ea1d2c53d82231602091c373808f16d62a3c3a9813b16ea2cf45cc8af11876041c4d181ab09121ba4462830f039234dc0e3888111ee14bc66080fd141e222c478833115be050444881e912d234bc6828666819312740aa84d1034a03a40648be311e103260a980c911e101ce39c807281db135c1c280ec82070a5420c8a8d0c6e081c11881031099046e268811a838f23ec47988ef1506264c47c412b828201ea06bc8ef03c623cc06b860d03ae23c40058209042e23bc2cc860d0d4607fc1b088fb0002038c481843f114604740958a2510e2071a10bc8fd000a141c00384b7042508260f181d701ae23cc478800b11de1834351820903c623cc06b88f103fe23bc0eb800b11f6000448185db00a1082647e80050a0e001c2ba88fb06a608245d684b70421084e48182111006164a108c903120e0642104c55f173e258c03442058fb2022c48181910ca228da071c8ef0bbe246c2ba81a3008e01ec48082d080a323bc35188f901ea135c3f4897b1136146c47480e300a107fe25b800a820b1fbc09340f591f21fa416340d791ee078c47988f1020a1be44bf86b50a1223ec4d588f909ae1fa407a80d70a3907de3b283dd0d6e2bf20f7c6f70ff2082c0568aa902161242082c1e311e604140f988fd03da23ea082c8f311e223dc0eb814103c623d43028105096e1fe447d800106a607bc47988ef1326176c47c41ef91fa1bdc0f4806d0e361c640f7865083e723d430288b115d227fa0f7c58f0b42113a036c3dd11fa0e643af8aa9034a12a45cf819100da1d1a0dfcd1703d200da024c5090091041647981d711ea2dac3938c47173230cc53d822311e202e4373819b091221640478adb14ea2cdc4c08a8f0ea624c457880fd18760ad41fd81ef1a2a325c69b874b16aa070c145871d191a2c5464f8331020a264c477410591f2320c2c28815037e2b7c0828cc1063107be47988fb03db176c477899311f107ae6988a4883d3159447a84d111be08342ae8b1f03d5078647988f90fd2135c47a85ff116a078408a4149950623e43f484d706a6052447a843904fe103c1c186730c162c420f3c35310a9052654188f9029223ba0f1c8f311de23ec541899311f107864b887bb0f6a1e9a076c6e501d9075e0eb88f303c2142440941e1927223ba0efc1cb141d075e47c81d7140223ea0ecc5090a0e25fa0ebc8f511e623e43018167866609a40b3892911e1073644e8bca839716144a941c98b0a21820b3c36b06da23940b341c394f62a3c4ac4107917a041a0e0c0ff10be04c668288fb12d219dc098409186962382018c031095e02420ddc7af11e9069e44e80919a0a024447d413f8e3605d41e0813f0f01068e38d894882f7159c4c14179852a0d4c0d985a1175e124444441778282111c0bd41758e360c2a0b5c8ef093a0f4a090c87d10ee04820b3c2690a2d059652b8be3088e23dc35f817a8207040c472415f84d60ccc28b80c70d65056e16682d90fc5054605a819a828b0c5c4fd406580ca0bf409740659a0a283c38085af11f6074c03280a5132d04de19d87810a2d02be0d18403015d033635488f90f520334078413394f62632098caa503ad00c668288fb1a2a283c380833111220634154817d0b8e27cc68488fd0062179450440318b5e283c380889103a606346938d2905520ee4423817d138200c2097ca0f1a0a218450482c900d504b605980fd1916005a093c28507a1046e2b28a8c82272aac02d87e50a3d01ae68288fb1a1206ec4f985c702fa01ac154409190c228242d78090820b22443c240178b0a005a077c8ff11662962072c6fb1195038647f88b308e609da065cd1711fa23ec68284af039d02ee2cc8732813b05f41544065912202740c68d271a520aa41dc806502f902de0f88a64813723dc0c98a6280e720341cc406f91de) (q (ReplayFast.packedGroup 6 0x121c25c85991916095c2e081cb0e3a03e450781a681271efc049871b11fe34dc477849d001618343518683008e2e5c01d80fd1916005c68b803707c6048c109872d0add024e0bb809301b103c647e8005115e1bdc1ef839907c6156c0b184490ece122c109878f0a9d032669b88f311de264c64188f9093a015c001800b0ff2013c47f84b70a0e18343518d0511f6330407388fd1a2a001437b855b01a6044c1f780170b1e322c0a080c901f9039e00587f911de0354468849d0a0e1a8c1f6834b0b1e2d044718bad0246011c0c8865103ee043206ac00b0b86240c50986510de20fb40028916808323bc468849d11e2002c3fc88ff096e23d4283860d0d4608e446c80d50e36039c47a88ff0c1a1a8c28388f111b208e4468800b096e170c239880b11fa0fb402040e7906a011c06c88fd10160e643c782130891035647a88ff0c1a1a8c28388f111b208e447788d1093a002c3fc84b701aa23c400588f511fe170c239880b11fa0fb402040d585de2efc41a80470a2e039c47788f10696112c35681a301a9039e47e86f701ad0366478807b01aa1ab206bc13d0b1d0356091814f089103265cb803a8187284c073405780ae013c00188f311f623c402ec50711fe183435f88e314ad015e001805d00ad02661348709026d017647885aa80af23d402b805d11f209a447d8709026d015e00188f300ae141c08e405780ae345447e8c8318662c640678a8f14f61d4c478801301ca20e447981fb0afe1ba427f83f3000623e422f850716da23d4134804f11fe18343518d0511f633044778b011a6e2f8c5cb80d5027230ec0688a1301ee079400b8c8b1512227c5aa81c2803b23fc25b861d13da272c400801c80af23cc00188f90a0e23d402788ff0c1a23ec012c8f102220d2c1f9826906660b9c22b805704f200940b8816d041a238a036c0c30a2d01ae04c84430429018e50d894880c30a643d14003800623ca02fc8ef0d6223c410588ef093a23c40a086ad0256172c2cc81690bc501064788443022202240e280408093283c198806a800701241ac88fb11ee013c47f88f100c605044c08003096e1fe447786b1093a01b4105897f0df20764063805f11fa018437b83df03de1dc40fb881b100e12445cf859909721704085816902e501b647888f71302013c47f88fb0092018c00184b711de264c64188f9093a1ac43fc8727173230cc53d822301721b9c0cd8489188e2164547875312621ca456d8a75166e050447a8af10c0a22cc61d80fd01b201b40e48c8b039603240f4880307be0f7432889bc8193330450783311a6e032a001c0630e4e2e646198a7b044623c405c86e703361224623885911ee2604547875312621ca456d8a75166e34dc66088fb009e325c68280d712fe1be40ec80c70d6a017c47788fd1a2a264c47c8c830b0a02cc4d1885f03a6349c69483b9108e000a031c8f111f62f8c47b404981e22e646198a7b044623c458c80b90dce066c2448d05198223ec47b804f11fe34dc5f181411302311c547872710b21d4c25b87f912621ca456d8a75166e23bc58086b1093a264c47c8c83016601244bf86f903b2031c062811b0ef6017c47e8d1500c20e640f785830eca005c5ac806280932e6453d822311e202e43738981151e1d4c498872915b623dc47d8be311de264c64180b311f2127435887271866066c2448c4710b229d459b80f10ff2050469b8d051982013c47f88f515e2012430288b301fa12bc1f6806d1916163c0df801680c7322c5a280fc80c3032447e405f91e2082c0a08be3035e28f41f686ad10760f5402f806300c2080c10040499a2a23f43fc88fb1732013c47f8c3311ea2bc430280ef187603f40f488f91906041c645801712d205ec253804881e32e646198a7b044623c458c80b90dce066c2448d05198223ec47b804f192e34dc5f18981188e2a3c099872710b21d4c498872915b629d459b80d711de2c044c988f919061614059885f134616bc507806b111603f401d8b55028d035e5cc8a7b017203c44774033863e00cc42640038236325c66080d70b0a0a1409880030932159c1ce8403020314943f7824481e31c9c6198a7b04461b9c0cd8489011e2b6c3748c4714ea2cdc64b8a8f0ea6264c49888f919062bc42c280d101fa0ad44d18c8b141e327c01840d791f2320426b87e9127a0702027c8fb01e223cc02786a301ae23c400581010206046437b8115000a051443e88770a0e06a4477849d0b3217b42f1844712c62e7c0904145828a2a1447d414591e623c402781010206045400280d701e223ec08c800b11ea17fc360867f028a000410288ee828b23c4080810311e603c447d804f00162a1c0f0411d927223ba08ac8f301ae03c447d804f023223bc08a8439117623e42838938822b002c47a85ff116a045436084e90cf619fc023890702920004109411994ae09a41f9844711de2d042cc86ea82070404479804f11e223ec07886a301ae23f408181e707da269443e800103fe23bc24e85991206048c2f6812b169a047438d842d032210fc51b80470545040e47d80f111e6295c1d1844711de1664038410186a623ea07ac5ff0ca6167c0ea40f191e203d4479804f11f604041a986a30206046406d88bb028a10e447e86f7000200140a988f311f6035c1a9804f0d460404081811901b622ec0a28439000a) (ReplayFast.packedGroup 6 0x2cc5af8d171a6e23cc57880fd191623ec68284af1982005a01dc193032a0164455806280631fe437b80bf015a154c12e401391e601243a98a8f190623e45cc88f7004a1c9c6238003186629ec1118013032606545aa88ab016a0544244885909fe23bc5808247055604ec0a380f300fe00ec05980fd0392322c0e588fb1a0a34dc01888fb11ee0d2c4a488f0806323f468a86f711e22c640a0858f07de034c2538cc100ca005c44e870b0e3a00640fe40139a6e00946418b9914f6088c547875311ea004c373818715b602cc47c88f312622bc407e8c8b03961c9c6238c3316d61d2c0d5848910b213fc0e48585198200c444e871d05162d5402b4031941e00c447d404991de23dc03588f9066e000c0248195032622ac036406b8ea62a3c47c8585192e320c0128727188e2e646198a7b044601245aa81510912216427f80b511e62c6400981fb01e62b6c05989a31602051c01d80fd1916327c69b8cc1025d012647c8585192e00946418b9914f6088c05c86e7030e2b6c05989a30e4e311c6198b6b11e623d43a581ab0912216427f885f1a6e3304024888b01fa2bc45aa8b5e804b0094479899311dd01a6479849d0d6204041c6403591fa345c2578034804b009447c88fb06a6000c478826d030201a40ce86b280d323cc478806911ee000c0cc850711f6295c47186bf11e901a60128003033e068447c815f11f5017664b85851345007647b85070039009647888fb11f2000c52b8043013223e447f88fb00d223dc03588ef11e6141c351826911e20fcc50980251a2a23f469b80030332030c4648b1914f62c042dd8b971866088c05c86e7033612246608d0519062a3c3a9845f00ba03dc2bf8b6d03ca1ba409c84ff1876034400b8c8b0506227c5aa8056804b000c28388f303320092035c06911e223dc47d88f300ba23d2034c8f117c623ea02fca7b151e1d4c17c40578ea6070a02ac89d0b0a2c5a027c8ff115e1274102878f0e2e11f42a7806907c6069444a884f0fe2189c25f857d121500ce47f87d90aa2023410240038006141c02788ff0006015c477803311fa23cc05d808b11e2002c00288b30fb2194437b86a301ea01060fb80be8073093422f8b58806700cc2838002806702ec4778a7b044623c405c86e711e6000c0058057009e23fc3ec8939190600cc0c38039008201dc059404191e602ec00188f10016013c47f87d9007223bc49c8c8300ae1c9c6238c3314f6088c05c86e7033600cc0c3883910b213fc47c80551a6e23ec25788b30c1a3414660805f11de23cc49c88f9009e23fc00188fb06961274020860d0d461a0c0d1812b0b2a04142e5405f972e2bc407e8c8b002e032468b4039809e23fc479800311e2002c05d88b3163229ec58085bb11de02e430688fb049a293c22f88d10d7e13ac049403391e602ec001804f00aa23ec019803914f6088c05c86e716aa03ca01ccadb172e022447788f3127223c447d834b0282068c02f81af0fde00e2019c8f111de23cc49c8c830176000c005804f11fe1f6447d88b300ae1c9c623860d00d6216427f80330193002c22f87f901ce03d401b408991e2002c47f87d911de022c32888c907da12743518a3d0d16050409586c50956241c2f383f70bfa17dc1ef847309162cc2035ca7b044602e4373819b04662d5407940339a2e23bc47989391906015c05988f10222010410d88f9009e34dc1f688fb069612bc58c8a7b160216ec05c8d051982005c64580fd066e0a141d6806b01120a1c1cf8b55027e2d7c01988ef127223e4082805e80672e5c0588b2b165a00640c281890065024e0bb809280ab000c2838054815304d43a140558006013c47980bb11e2002c05488f911f60d2c47f88ef093a010430687d911b6038c03d878f0e2e0cfc09a8a1d07ee128c3a38769020a01d45c3848a807323ec47883ed0082044402a811111f20fb41a58285073e01ac0fa83730071016e24e86a31a4e34a402d8113108e211418183dd0bea069205dc00300ae23bc46888f311e2002c3fc804f11fe12dc22f8507093a010430688fb017623c44528040817723f400288af0dee0f7c06983ef01921bdc069884f11de234447f84b707be00244c988f90ff2117c30686a30a721aec26c82850fde1fb43f280a702de0e6422483e30cf602ea064c8e30b1e1c6c1cc844907c6084c2cc81a90f1e1b7c39685d68083013c00188f311f6117c02088f100f3141c35f88ff0c1a002c47188b317ce13ac25b8079000a12a4049c6a311de127403d8bad032212c432984870c9d010602b8727188e30cc58c80cf151e29ec3a988f10026039441c885911e604cc2bf8a75166e2db44988b750006002c3fc804f11fe12dc47a845f0a0e183447d88ef1326234447c8c830166010446488c701921c6c07888f511e22c640998b6d0ea629ec547801312622dd402b8727188e30cc06780e510722164479857f14ea2cdc4778993190602cc001804f11f6341422f88f9008223fc46488c701921c6c24e800b0ff212dc28386a3198212bc04988fb095e013c47f800311e6015c22f8b19026623c453d8a8f0ea6004c2bf8b6d12622dd43938c471866033c072883910b229d459b88ef132623e464180411a6e231c46480b3093a2c0400587f9096e23d428386a31982050c345867b120601ec5cb8611007612c407e89df0252))) (q (q (ReplayFast.packedGroup 6 0x13b447d4019893a23cc00986a3000606643f484d7113628b428d874501562a2a003c03b002623fc47986a3003223e406d87830a161a94371800711dd006647e88f10076004c47f88f311f60d2c00c84b70019006600188f3002600ec47f88ef0d46066401980191906135c4ce8bd30a3628b40558030803300943938c4714f6088c4788b1901721b9c0cd8c330006004c01d800111fa23ec477812b172e122442c834b07da2d04138826f16aa03cc56d8a75166e2d7c03d83150056009c0218349095e341458085bb0222330469b8d170166005c64580fd0162055c00c8021035a06e45218067058a02bc2838068806723fc477801311e62eb424e803b11e6004c351802508be141c25b88d103ee064437880830961003638d865111a604945d6400191e6000447c899311dd001e48180508003004c47988f10002001400688fb06a60a2447a803b0d4623bc24e80070e361c5c38c88d3024a2eb40c8843f09962f9c01c851c800f001c47a803b116a004c47980f511e2001c000801311e60014012803b0dee00cc1ee80be80731fbc0534035973a119416e85d6806723cc22f80128003000421388fa800f000447e842711f50006478800d11ea00ec4798013004a000c0008507000e23ec0198005040a23ba000c03b00260094001800d11e623d447888fd11f600042838033880a1a8c0cc87d9006607740d0819f093d00ce47780e3120621f443682a3008e08442cb842d0c761b6a006c8f5007623cc00986a30006066447f803311f21fa426b80ef12f6133444d88e9022e0032019c8ef0026141c0128727188e30cc47988f50e9629ec1118b6b035623c458c80b90dce061c41c885900662e5c56d8a75166e004c47f8d0511f62c042dd8cc1023a01d469b8c83016607242d78035118e00e457880fd1916072c50780490076004c01288ff198229ec11188f1163202e4373818700662e5c56d88f311ea22cc08e8c830166000c0cc8b010b7601d447d8d050e4e311c619874b16d606ac41c885914ea2cdc3ec8d37006a231c01c8af101fa322c25780170192345a024c0cb1a2a001402d8016807323d401d801311e6000c0cc824d00722cac59687c90c4a1afc32b81ba806b23fc1d388f48067004c47a88ff007623cc001819911e223ec24e88b30d4600cc285850d0d121a0434683db0aa223f4095834b175a048c0d1843f02960f74054403391e200ec47a88ff1166004c01288f30006066401988f311ea23c4009803b11fe22cc001819911f61a8c095834b034600d4345868302d60f6c0828078806b00944788003033223cc009803b11ea23fc47d834b034604ac3938c4718661d2c53d822316d606ac58c80b90dce061c41c8859023a320c27f87d91a0a2c042dd849d1982038c046833f026a15443a384a31a6e1d9401c807716ea2d540598035191603f4519810500ad00ce47e8005040a00cc40086831192231c36083db012e013a01dc01311e6002c478401391e6000c47b8013032e23d4024803b033e0684478814111de127435880530dee167c45a88ef1156127c23781290fa203a42d24053893e23f2024c8f100761fe447b8003002623cc0128197173229ec1118b55016a023c56d8727188e30cc0a8848910b200ec47d835300aa01240cf81a111562c04123855700a6050423288d3024a24b41ee88ef0dee1ac431a875900be1fa426b8b470dca21ec0d2405f86a623e420c828f0fc6056c16b8baf157d014e69b8c331982014a024c0130006009402a83dd11f60d4c01d88f7032e23d40cf81a111e622ac00087f900be1bdc4788141125a012431a405f800623dc00988fb033e0684455835311fa25244784055807623dc001801311e6065c47a865502c2000c47b80130342067c4558055007623cc0cb819911ea23bc358865509a216f4211849d11f60d4c47c828f0fc6056c16b8baf1496174a02ac8f311de23dc0018013033213440cb88f50caa1ac43e985970b7a00ec271809f11f6067c0d08025080e22cc43988f1115600040a085b30ff223f437b87bd07fe03ec281806880931c6425b88f10322113c4cf8482807723dc0018013033e06845998d37186600946238b9911e6000c47b8013032e29ec1118b55016a023c56d8a751602091c2ab8c3b01fa0fec39381510912216459b82b511de325c47a874b16d6067c0d0805f132623c414588f91906050424f871d0b0a322c68a8b15113a2054660833114120c6456f8d0b1472224468d81ea80631fa4076846c802723cc009899311dd004e00188f70062064c0ca88ab11f2004c19b806c806334dc64180250e4e311c5cc8c3314f6088c58082470dce066c244885909fe23e401d88fd11de2d540798adb016607245af8b190b76345447988f516d62bc43a580fd1916072c01880a1014a277c2c18acf1a0a0a2c164871d00aa073a018c03b11fa23bc00988f111f223cc47b86b1009200c438d833700d900ee00988f7000623c401d8025002623c447b8141041e012403186f711e623bc358849d11fe000c0cc88f511f60d2c09581a307ee00c42cc865303b61b6c2f985ef0be2122c2d687f710a22e42018c8f311ee050410788ff115e00940018199006208642a281f680c7004c47b800311e200ec64180250e4e311c5cc8c3314f6088c58082470dce066c244885909fe23e45aa80f315b6) (ReplayFast.packedGroup 6 0x23d43a5878900222dac393871b11de06bc2578d0500de23fc05e804b1982345c5aa895714da27842808013007216bc641801f113627a44eb8a0f00ba22cc27587f90f0626e44ad89bb141500564ae845880170504007800b064202f4497809b032a22ac23a400b91f6009405e859d188e062c619800f1732008454781d116aa02d40478adb14ea1c9c47a874b16d601bc47f896d12ae29b44f0850100ba325c2c281ab0912216400b8cc1141e0cc4017800b113621ac6418d050029002e01780bd03160c8423a871b0862210447a806f11fe07cc302800b19061e5c08f88ee802b225c00a400b804a02f42ce8c47031630cc0078b9900422a3c0e88b55016a023c56d8a750e4e23d43a58b6b00de25b44ab8a6d13c2140402e8c970b0a06ac2448859002e330450783311596327c5048d05001500ee4298458805f021c01280bd0b3a311c0c58c33001e2e640108a8f03a20c8423a871b08622d5405a808f15b629d439388f50e962dac03788ff03e622c43fe896d12ae29b44f0850100ba325c2c281ab0912216400b8cc1141e0cc419a8285063618140a0803b1906226c5b78d05007a083422c88ef03e227a41d88037005d00ee2c28c971596327c5048d05001500be68a801e804b02f401282850ae6050447d88f500de23fc0f988b10dee1fe419084eb050a0c3438d8399058200bc138826f0c0a00ec259807d007e063c44c889510de21ac0d980e10ee212a4428844907c611ac1ed403f8ff20e6403788ff0c0a081c03e818f036611cc2548449018223ba01dc7f906421bdc142830d0e360e64138826f00de23fc302800f058212cc103807d0ef6063c01e820d0d7a1b1c2ae8459007e1ad405687650ece1da4245874e804b2f8c47d40218642049a00ac025002a345425780208037268c00d4039802616bc56581df003d009e01388fb11e200d600088e117660d5c4728ab08067001c0028be6804f23cc4788027000e23e447f8783113600344578141000209841bc80a3165e153c0cc88f512fe031c06288fb012a0002013c8f1000229dc47d401f8e0206dc00f401b911a006a005c0150069001e479800711ee002c478401b8036283c01982a8800f23c401d800104c20a1418e8007004e23ec1eb8bb314f900860de801f803e008404e4035807200d468a84af11f500ee47788f3132623e2012cadf1122006c012827c806b06f401a403995be224400d82a9004b05f40128d05139100ce019817c806b006c00f808080671c0400f4031892e159c292402f8f062f6c4dc402d813e1382013c2631431004e2c28012804b34c44d040219a5e060a00fcd2f1341006e69b818c803313fc0d84017966e217a009c85d10c10046119804c801b23f400088f111f60d2c4704007818a0572001c01f003623f408482bc8003000c479801300760004003800d0032005c47888fb06a6004448988f911a61fa4092869f11de2eb4371802c802f22bc48984050dee1a8c478801711a60494477849d0b32048c0a1803480330004478801900060004006800711fa005c4794019805e23ea00bc40511e2244c1f688ef0b320082006c8ff0076009c00988f300060664018801311e623c400c80051a2a000c012803b0002001c0138d3714f6088c58c80b90dce066c47d80a1014a160c37b8cc1060e1c9c6238c3311de2c0424e89df0b76093468287291072216400688ff007623cc00986a3000606644bd80a30c560f7a006cc8309fe00345aa8af9167a02cc00b8c8b01fa02c45cb81dd0326065445580d700d900c647c80a30d320474401843e8057246419483c28033000c4798025002600ec0008007004e34dc53d822311e22c6405c86e7033623fc45788fb014202942c18cc1060e1c9c6238c3306960fb44778b010b32277c2dd8d050042093438d827104de1ca44ed8839172e2d5400c885915b602c447c8c8309fe02cc07e81c9191616bc0e58a0f036e0634154817d0b8e34bc0da8d09039a1c741458acf01ea2db2013c01311fe001c47980030332009c47d801311fe001c47986a300060664477859900561254641402b804a23cc47e88f107da0d2c00388ef0b3200841378727188e30cc53d8223163202e4373819b13be2c042dd824d0e5220e442c80030002341405280a112d234dc68b8cc109fe003402c89db172e2d5456d80b10259009e47c889b162100861e589b300e100360128727188e30cc53d822311e22c6405c86e7033616ec12687291072216427f8007014a02844b48013198223cc54780790ea616dc0a6812c800f00ec479802111f6004c47c897b0fd2001c47f88f100021a8c001891306a623bc24e88d30c5604940068bad14a60a740664021800e23fc1448003000225442c388fa800f004c47888f300420014003871b004d001e00988f311e2008400288fb11de009401d80070dee23cc00986a30a0e1fe425b81f70012034c01388d101aa213c38b865107be054c5d6842d00e61364425871f101e1f3c12f402191f623c4010803b002600944798003033212dc0734027804a00ec00386f711e6004c351850700810086003803b002623cc22f87f9006d001e47880030002001c009803b0042244c47988fb11fa0d8435183ed005e26cc06d850b00a100864788007051223f4000800312a200840018001000e23f4144819d080205645c28bb08043)) (q (ReplayFast.packedGroup 5 0x23da000c0010a0e009c47b40018002009c47b4001802623fc0028007001a000447d8783115e183444d8b6f11c223c2002c00511f623c40488000800b001447a8009002e23e2004c03311e1001600c88ef000223ec1eb8261003623ec1aa88f900020f5c003800b0ff2004c47f8261001a1bdc4788005006600440048291062a246400a400991f2001c000831d04c20c4c00482c10489002600088f9063a09841898347002623fc306800d000e00d400e88c70ff2156c1aa83d7093a12dc00488af0d4600c4546856b003e21ac3c789030f7e2a2c0008261000e003437b85d901d60e5418a82d70051007e1ac88f9000208dc00988ff001a001c457881705820ac200dc8d311e1006647c800104c2107a00bc00104c2107a00ac02b07ba1d62009c8f1000209845d188fa8023001c3fc8007014a00b2005c00104b623e40058bc111e1002e01388f6800723c400188f5001e050405e809b125e0654455820b08b2037423a4003800602f4192400391de02f447d806f11fe000c302800b11f2226c1a588fd11622dbc14c831b06ae25d4007814119822d544f48011125e16240ca88ab01ba11d2008cb01001e050405e80b711f62f8c68280110e3628c40ba858f12320c9c19a83e505ea0ec4009400391de000c47e814111f6011400780bd016e33045f18d0516aa01bc47f8605001623e444d89e9002a1c6c5918475129e163c23283d507e22c0417a83b1002603742c440159602330405e806f11fe181400588f9113605040078011125e162404d8195137622ac23a8b9d065a294a009cc470e4e30cc0078b99043e05442448859016a345447e800b190201bc0478adb0166043c2d7801f141e268c64b86f7010a004a008c8fb17c6311c3938c33001e2e6410f81510912216405a80bd1a0a002c640808f15b602cc68a88fd0016320447c806f11fe07cc1ee80110dee020c0094011992e00642d7801109360e644a687fb0fea212442581f902fe1b44555801a8023345447e858301fe006a001c14111f601146608be3017a34145aa806f11fe181400588f9113632040078b99095e2da44a481a311de2c041ea89d704de09c44f4821f178e02d40a8808f15b6004405980030016003c4a4826f04e22f1c03788f9034602f447f88b1113618144f481f307ba047c01b85b90fde2fa440e80608007345c0018015021e16bc00f8a0f1346004c64b4015995632b44e08aaf05f626ec00a401380de23fc302800b11f2226c0a0800f11661e0c3fc84eb1372194c4dd803a801723ec5f18c47001623f40118c33001e2e640108a8f03a22c0406f86e702820fb42c7826f04e22f1c0c38adb14ea) (ReplayFast.packedGroup 0 0x11e623c40008003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100400a00000004000a000000004000800088000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100400a00000004000a000000004000800088000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100400a00000004000a000000004000800088000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 91, 107, 122, 157, 159, 174, 205, 207, 218, 228, 234] 0x4100400a00000004000a000000004000800088000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
    exact (j10.mp hpred)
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
