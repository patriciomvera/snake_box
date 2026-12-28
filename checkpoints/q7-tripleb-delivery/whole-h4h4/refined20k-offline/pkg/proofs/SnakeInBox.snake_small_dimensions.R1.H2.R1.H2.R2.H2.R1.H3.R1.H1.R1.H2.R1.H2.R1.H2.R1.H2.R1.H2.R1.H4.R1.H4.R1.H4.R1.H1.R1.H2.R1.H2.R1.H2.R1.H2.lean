import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4298)) (leaf 0x1822c456891)) (.fork (leaf 0xb615c2a853) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61dc3a873) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1538f6)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xee17c2b817) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1ac3284d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x87)) (.fork (leaf 0x1de2c45782f) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba15429845) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e3346588b)) (.fork (leaf 0xf61b43584b) (leaf 0xced96242))) (.fork (.fork (leaf 0x10a13f) (leaf 0x10e1ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239462865)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e2444788b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ca31461845)) (.fork (leaf 0xd219431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e8ec)) (leaf 0x1762d4598a3)) (.fork (leaf 0xb615c29843) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e27c4d81f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x12e25449883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da374668c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3d479873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c634c61883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee65ca)) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3446784f)) (.fork (leaf 0x10c16f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19e324638c3)) (.fork (leaf 0xd219422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1a615c2a853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d639c718c3)) (.fork (leaf 0x16228448889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66891)) (.fork (leaf 0xf61d439853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1548f8)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631c61883)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x1de2fc578ab) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1736df2a0)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c841) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1181df)) (.fork (leaf 0x15e27c4788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19431825) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x15222414809)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14f86e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe615c29813) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742d81d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ca38c62865)) (.fork (leaf 0x13625c49883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2344580d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619431843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1528f4)) (leaf 0x1722d452835)) (.fork (leaf 0xee1642b817) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15224444809) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b435865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac678af)) (.fork (leaf 0x16629c51883) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc558a7) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x63e)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce394718c3)) (.fork (leaf 0x11318f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437831) (leaf 0x12781e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x420740c815)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(finish h)⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d86a)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xe615c2a853) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10e1f5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e6f52a6)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xee15c23817) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x114a27)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x4f01e)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1508f0)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1aa1642a845) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x122814))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1161ed)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba1542681d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x102139) (leaf 0x1ea3b472865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1141df)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca334648c5)) (.fork (leaf 0xda19431825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16c6d129c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xb615c29813) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x13e25c4781f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c234467851)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3346284d)) (.fork (leaf 0xda1942682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0xd619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xbe1642b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123816))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2bd)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf21642a849) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d639c728e3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea19422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c457831) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb594)) (leaf 0x16e2d459893)) (.fork (leaf 0xe615429843) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232462889)) (.fork (leaf 0xe21a432829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d639c71863)) (.fork (leaf 0x1a22c448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x114197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6704e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c718c7)) (.fork (leaf 0x16a25449815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be344678c7)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xda1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe616c29843) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742a84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1a625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19a31461845)) (.fork (leaf 0xe61ac31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ae1642b817) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023045c8b1)) (.fork (leaf 0xbe15c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x85)) (.fork (leaf 0x17e2c45782f) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14224447889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c434831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14227c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4568a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x165ec4586)) (leaf 0x1622b448831)) (.fork (leaf 0xae15429843) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c63847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1d439863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1762b4558a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc558a7) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba1642a845) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1121ed)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xda19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16bed029c)) (leaf 0x1762d459893)) (.fork (leaf 0xe616c2b853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x104a07) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13625449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467891)) (.fork (leaf 0xf61dc39853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1111a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e72a2)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c48821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2bb)) (leaf 0x1822e45a839)) (.fork (leaf 0xc21642a819) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22c454889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1b432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c457891) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1696cb29a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17e27c4d897) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a228448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b43284d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c631c61883)) (.fork (leaf 0x1021842f821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x6604c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x173ee02a0)) (leaf 0x1722d459895)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846f8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e43a839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x19222424809)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1e62d459893)) (.fork (leaf 0x1a61cc2b853) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16625c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xba15426845))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61742d84b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436869) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e2844f89b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c929a)) (leaf 0x10e1b1)) (.fork (leaf 0xae15429813) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61d439863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x154878)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1151dd)) (.fork (leaf 0x15623445883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x124898))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631c61883)) (.fork (leaf 0x1be17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc2a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5602c)) (.fork (leaf 0x15e2ac5382f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x172ede2a0)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61bc35863) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x104139) (leaf 0x1da39462865)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2c45688d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca354648c5)) (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17627c4d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e43b839) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16ced229c)) (leaf 0x1762d459833)) (.fork (leaf 0xe615c29843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39471865)) (.fork (leaf 0x1a625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2ac4582b) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3746688d)) (.fork (leaf 0x1da1b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x152874)) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c29817) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13224444809) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x123896))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16629451883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2bf)) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a819) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d18f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c457891) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14e86c)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xe615429813) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61ac2d83b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e26c4781f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b42682d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842c821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x117197) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xea1942a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x6a054)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x176ee62a2)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f899) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846f8d1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be3446788f)) (.fork (leaf 0x10616f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1151c5)) (.fork (leaf 0xea1a432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e434839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1762dc59893)) (.fork (leaf 0xe616c29813) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0x10613f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc21742a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x112a23)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x153876)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1ae15c29817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7)) (.fork (leaf 0x1622bc4782f) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2844f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1541a815)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f3c4e9827d13ad10f65e184a5010a042221bc40f081a0afa1c3c9a9070d10d61ee83e305d90ffe834907886d30da476443fd86d23b1a1fdc3691d890fe61b48ec287ef0da4760411f823e37721fac11f1bb50fce08f8dd887e3047c6eb43e7823e3752196c32d1b9d0f861968dcc87bf0cb46e543cb865a37221e2c32d1b8d0cbe1978db087870cbc6d743c1865e36b21dfc32f1b550ef61978da887770d5c6a743b786ae35321d8c3571a950ebe1ab8d48875b0cd4696433b867634721d5c33b1a350cfe19f8d0e86cf0cfc686433199fe0d9c1988cf087530d9c67643a7978219d21d2ca27192e28aa1cfc90115790e3e5e280a7071712f40914389937a0e1e5288a2487071f7c63387dc86ef1bbc44343758eb61f721b9c7e30e961eca1b8c8e5159e246203dc07b057d0dbe17a86ab136a1a921b6c12717890dae76d8edd06c7240c1b18bcc86d33af40008ebe86cb216442d885d10be0bbc4d189a517b50d2e5e28bcd00a20f64030812686732f241898765109900be5e28123005e04a219bc08500fd0cce5498a95058102ae36380ab17910cbe6d2831b1b4d0cb66e187671b890cae6d98c191b690ca66ef8de1035306a43c08bc6823f374418f8dd2822f35e408b8d7a8017002c6c58d791af60ca4005835506ae362c08f8d3f1a9e35840058d8d1ad235ca194cd53181e355208fcd7b1af234d46028d3680170da408f83571aa20d546a1834b1a660cec691832d06560cbc19983370652002c83b90751965002e0058cc086530ca46674337866e3362199c33319cd0cbe1978cf686570cac683432d8672345208fc35706aa0cd419d833f1aca359c6a98d551a9e34fc6a08d351a6e34bc68e8d0f023e0cc41968cef19e233ac66f818919b9047e67f8cf919f6047c1b243699ad235da1b3c36719b60bcc66e4367865a337a1b2c70917890d5e6a2831d1a8d0d5619a834b1a610cd61aa8357066a0cc41968d011a0633ec6778cf119d6337c0c38cdc86af0cfc68843558676347a1a5c34b067e0ce4689434b8676348219fcd090006342a19dcd1705ea346219cc32b066a3412195c32f065633d2197c333065e3392199c3370666335a19bc337067241d48398cb08673002c65f43378652333219ac32b066233ca195c32f0656338a197c333065e3352199c333066a41cc8388cae866b002c65e43338652332a198c32b065a3382195c32f0656334a197c32f066241c48378cac8663002c65d432f86523322196c32b19a20cb4197906d20d632a2197c00b196d0cb61948cc486570cac196906f20da32aa196c00b19710cae6638329977e330a005cbbb196900260048c5f00150c9e0048c5d00150c960048c5b00150c8e0048c5900150c860048c530015001e0048c39001500160028beb000d0c7e0028be9000d0c760028be7000d000e0028be5000d00060008be300050c6e0008be100050bd60008bdf00050bce0008bdd00050bbe5e08bbd17ad0bb65df8bbb17a90b065de8bc117a50afe5dd8bbf17a10ae60058bb900110abe0058bb700110ab65d8800a85572eac00542a99746002a153cba100150a965a6800a85472d24005429d968e002a14cca6f00150a5e536800a852b29ac0054293922e001a147c915000d0a2e4898006850f2444003427d921e001a13dc90b000d09be484800684db241c0034267920a001a132c8d10005095e466800284ab232400142539182000a128c8bd0015093e3ba800684971dcc00342498ee2001a108c76b000d083e3b48006841b1cec001420b8e72000a0ffc737000507f639a800283f71b8c00341f98dc2001a0fbc6df000d07d636e800683e71b6c00341f18db2001a0f7c6d7000d07b636a800683d71b4c00341e98da2001a0f2c6a300050776350800283b31a7c00141c58d3a000a0e1c69b0005070634c8002837f1a4400141bd8d1a001a0cac681000d064e33f80068323193c001418f8c96000a0c6c6490005062e32380028313191400141878c86000a0c2c0070c8200120c1c0070c7e00120c0c0070c7a00120bec0070c7600120bbc0070c7200120aec0070c6e00120acc0030c6a00020abc0030c6600020aac0030c6200020a9c0030c5e00020a8c0030c5a00020a7c0030c5600020a6c0090c52002a0a5c617001105262f78008828f15ec00441438ae6002209fc377000904f61ba800482770dcc002411d86e2001208cc36f000904161b6800481ff0dac00240fd86d20012079c367000903c61b2800481d70cec00040df8672000206dc335000102fe1998000817b0cac00440bb832a001205cc193000902de0c88004816b063c00240b3831a0012058c18b000902be0c48004815b061c0024093830a001203ec183000901ee0ab800080ef02fc0024075817a0012039c0bb000901c605c800480df02dc002406d816a0012035c0b3000901a6058800480cf02bc0024065815a0012031c0770009018603a800480b301cc002405380e20012024c06f0009011e0368004808b01a4002402f80ce0012016c02f000100ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5c412d43578f361e74160435589a6150427f433585e6194a197c7950f1e0b02196c91f161625a2195c5e9179104b64da89b10581047e5e2836d180604b208bc45b08ae2f6208acf3107de3cca073ca2919362892005c32b0eea047c196833b1b820cbc1db83ad00160cd41aa83571b42363c6d18d531ad204546a98d8f1a4a039c5e141159a5a350408b8d551aa636446c78d351a6e045437c8bc4822f353c69e8d4d1ac635cc08b8d86875b0eb46ae8d691ae10ede6b483b71ae636240058da28eeb0ca46f5432b9bfe37f43ba8ded065637ba3bac33b1b7a0f841fa83c3865237a219dc3c30eea0ec46c4833b076e35d23bacd9f0762360c6bc8d7b1b3a36446098d8e87630cec6b48d70867f0cc46ac433b86620eb46af433187621dd43c0833b067e1dcc19847818eae34aa3bac7511a751dce3b98bc519f619c467c477399f2017c67d40079d5e001c75847719dd20014775476f9dee24ec77c476d8eda2f147d984c31f611db67d884bf1f651dae8078b152021171681c85c5206d1da682c832720b50eee830800920c50ede1d68d6307761d441aa8d3e875b0edc3b4875707591da63a88d3c8eaf34945e180911a4d09c61388bc88eab156c160892d14491d4e5e487651146214a3a8cd35015234da2afcbc90eca228c2af4087810e01fa3a6c31d05d91d0e1b0839306791d063ad87da8e7f217442d84c08e77265c5ed4739979a25d44bf86650e6e0bbc4c78bda8d5b1aac3568bc3179e1704249834908511cde4c6899305dd1cd65868afa8e5f2f245e286b90e4607dc428472d8fb21c9c0de82ee83f32f140f781f90e451ca64e88bce8e4f1f5410787d88e4b027c176471f9f023e0c22f8a09179d09e613c8bc88e3b2bdc63e8afe81fb112407e844e8e232f1c0d38549039d1c3e53f8a8105811c2e3d78bc68e13089411382be8e0f089c03f4705925e24d416047038a86135427f4701819a034415f46fd89be137415f43db8a7a151c5ec43d7979a0f5c1ed8bf5097e2f1237dc9a1134e0bba371cbcf11d228dc4d98b6d0dbd07ae5e2872503d61c82370c2d305ba30dc44346df93a62f3a36ec5c109a616ca36dc27104ea02b436cc28105d91b5e04781088dab3fd45698ff68da7281450582ee8da32a3457a425b84b62fec12f46c7861a1aee0cc84e48d6f1ea40e88c210395185e20286168ce7292c52b8bda80bf017c3398bcc8d632f3c202842e8be717742f9455b938e156a019c03317851aa640f881d0d47248c160469f938a1a7a350d03f0bc2410234fc923144d1a764e38a268d371f7463187da8d3324945498af68d2f23742e784288d2b21b45ed469395aa2b6c5ed469195162a24160467594b619d2346ce191c5d1a2e73382851cd11a2652c8a308d0f1ae4428468591c60bba095c12b178907f60fe8bc88d07276c5e7456b89a615aa340c901167e15c233fcbc9115e1afc41285e48cfb2e44263867b958232345624677978a0c34096467591722eca328c7611579193e81183232049193661782d28ae707bc2b9464b89a616c222fcf8108be3e0a324cff51fee2b8457182ee8c8f04b45e2464585de190e47189da8c8322bc459836c8c7f10142d5463d880a16b2055c0ab179118ee4a28980824f2f1460081268af31dfc57d40ab8eca15e2054c0a901562f1231ccf551ed118de7de83211f7d18d659c8b008c53410c31446338b8616aa318cbc5061a049a317c855179118b626985a88c5723dc17743d5979a159c1ea45ef8bde4132314c5ef209510be2178bce8c4f2b345658bda897f298425f8bcc8c4b1de43b0851c8c47249c4b046218b6230b42d3461d90b6215230dcb8d115a2eca30ccabf194e2b0a13ec1f504fa0bba2f2c5e51791185e2e085aa8517171c11485ac84fb09f4145895e8c27204439e46118b8e16b22efcb9b0bbd10be2168c3f085d09f60fa827c8c0f2ce457c46058ef6226c3f287dc8bfb1f943f48bda8be708a42d945f193fa2f6a2f7d047064a41222f6c923138a235446945eb8eca2af22f4c8af0bc9179e589891f0f122be22f2cb910bbf1d9442545a1938616822edc82510460b020ffca8715fd07f60ff81fd10a9175611e82d08b971dfc58045a193820b022c9cbc910aa3214426458d94b228a22c4c23105a515f63ea8c790fad15ee4c2898717b515e65e48b91167e212c4128823098e0b0447e8abc8aef23ec4ba45758a0630fc282456b845215aa13ec27d05dd15ce14982ee8ae32f344bb8c9112e912862508bce8ad7170c2d74565937a2944517455f979220845c8884a8ab72714160455796261dfc2a8cb390a97247c57c4545924e2be21ecc3d9179914ee19285f28a5f0c3416d452b87020dec15f4491871a124228fcbc91726212a28ec31b10321d1439e45158ec60b0227dc2e504620b5a27cc7610fa913de18d87450f0a1cf2274c22305b5139616d8c3305a9138622e845905d9133e5b58b1d175d13360048b3b171a2eca265c979191a25f2264cbc3011e0b9408644c7951e2a4416044c19312260c17744b38c1609140dc82d0895f29245298bda892b27cc24a44ad947228cc5ed44a7883a107c15f44a1887e275c24ac9f705dd12461c282be89071f7c63a87d888ff04c409982ec88fb2e045b885ae88f717742d34475935626bc16044718b4e111620c8417057d11064bd8bcc887f) (ReplayFast.packedGroup 6 0x36022e2c76d0b89193e327895493471db44aa49a19fe2400a4cdcff3200126667f89000932f3f4c7f149959fa63f824c9cfa10e7526467be8f92931f3dfc7c8498d9efa3e424c1cf551ed525f67968f4292f73cbc7a149799e5e3d124bbc3f91e2d0da6746836892eb3a3c1b449739cca39e24b2ce631cf1258e7328e7a92bb38e472643f59c76393a005c00b1c4d0f860058e2486630f841988d5a87c3355c6b743bba0a20eea1e1d05120a90cee19d8e0e87570cec706400b8676002c708433f875637da19dc95d07860fd41f0833f067636fa4aec3ab1bf5256e1d58df88777414c1dd45efa08a17ba2e2d0350b89255681985c490db40c4436494fa05e21b2327d00d0c9d1db6805864e8eaf40243ab4751a00e1d4239dcfaf0e750ff67d683fc8c6f3eac31b876d1f6d18de31b8fc290573c7c3b8c36b1e110fe676c83f887e73b5c1f943f19daa0fc23b7ced107bd0dae003876f0ee23b3c1b58ede8ee31dc4776476f8ede3bea1b4ce9f06d10f2e74e83ca877f3a6c1df43f79d2e0eba003c94d07ee001c74a882b1d49001e0038eb2929b39fc4a1ce6b1283395449ace3f123338b43b9ce1707cf380c1e2c3291be10ef66ca83a886531dac19483e7078a36dc6c983bc86530ca46f1476b9afa1da66ab8d6a86cf33ac1b343ff99d20d9a1ddc3ff07761da482f43bb8776419a1ffc3ff0ed61da482e476b87764192327c64f20421dac80b464f8c9e40aa3abc757203e1dac80a47578c9e40a23a8c751203a1dac80947518c9e409a39dc73b0eda3eea39dc6371f8d0ff61fe876d1f710ff631b8fc487f70fec3b68fb487f718dc7e043f987f20fec1b58ee687f71dc477a43f98ede3c0a1f9c3f307f20dac77243f98ee23bca1f9c76f1e010fc61f883f306d63b8a1f9c7711de10fc63b78efe87bf0f7c1f8836b1dc10fc63b88eee87bf1dbc77e436986d20f7c4158eac87bf001c75d43cb87fa0f2c4158eaa8797001c75c43bf87f60efc4158ea8877f001c75b43af87f20ebc4158ea6875f001c75a43ab87560fcc19f8dbb07bd0eae1948de687530ea41f883cb077e36e21d4c3291bc90d9e1d787510eae0eac1b383a90ee51ce60218bc289872a143a488190e7912fe25f84c317891cde42c8bcd10ba217c42d873911ee0bbc33289790e6e1cea36dc6db179111c62ee847082b70c6c0d7817902b5245e171816f04bd1ff67c08f830e3e1ff248ac001125a23f44694913834e1dd23a0c7e30e81244617a808300fd1d0e00087428d5b1074356490f85ea030c050807e8c971704325490d880a170430b8c330b61242e17a80a500fd1c1e17a87068ceb0bd4042840700fd002600486748d031a045e645ed800217b230dc0090c350dce1b98bc686730c1c19c441b883611ea484c2e509d10dc60028370810f036417a80a3080e08bc04349078de6204c1b7490588a6300c2264903944e31bc51748fb85a6308c16b41d1820a04f428141cf978e073c60a81d091df16bc62885aa91db16c461985aa824f049c095462595221892060c31d0181214e4298bc8909f213c5e4485190a22f22426c84d17911ed63da8bc6885310a45e748e58002234a192c325174d23864ba8bcc8c2b0c9c30a410d821a2f0a46ec9d9179d23464ea8bce899b295c266417b8ece2efc0bd433d80020cf2364c0a917821b22467c9d7179d1a3e001868e919b0c8453944cb89962f32465c97f179923264bc8bcc918f0c6c0ad4427884e2f3a215c42b179d10b62168bce886310c45e744d1864213423bbc31f0eed231617a807e822304445e1410982122f0a085c10b1785043e0878bc291870bcc0184379800a0de22bfc3230afd07560ea8bc69183073c5e34079800601e20e5c1cb178d1ece0e88bc683a7074c5e3473d86361cf2139c273179109d613a8bc884ef09dc5e443d387a62f323d8c7b1178d1cae3d98bc68e470c9c5d743d187a22f32390c009176504960928bc48247048c5e246a585ea1a9232ec72b1789187e3908bc487831c8c5e243b18012187a021c0430cba2f1a19fc3c1076236646cd8d911b1e35a45e18139178a35e46bf8d6d067e219e6a986f11aa90ec61d88d7910ce2f0c6b48d6d067e354c0658d54917f088c45ec30705b907360e68bc691730e4c1cc82be916f28946498a2a91672f1418a80550245228670987eb1c29227626b82be825304a45e2465385e62484336865286eb1f8c1ba489589061c9c3f382ee912327fc5038bda90f72ccc439cafd192a2bd23b9c77319f90ec61d88d828b8b171481e486d8b8a40ea433c3b11b091d5e3ab8d288ea31d4469c485584ba306c130484ba0322cd480d484582da02ec12f43e59e620f9479946e5863a1abc50586e49083399c4308e6890633e044fc8f82905f24ec1ca8a26905b1fe410f82ef000a0bb2415cea306163a82414ce751cee399c7348e5b186a394a400cf3113163cca3feca0117b51f2e4258bc88f8311142c08448820f2f0c0848c09020d15a62b48b4117991efe5258a248f7b038430682dc8f6f2dac5b38bda8f5f12b451547ad96721c1457a47ab93ea27c45ed47a586a6170427f47a3834e0b8c16c47a197921b1428f479f8ace067429b47818cae2582189c7850f160b02185c30b06262f2445b8bc48eeb0b9c16945e985ce0b4c22bc247048a0afa1f7c7650fa90ede0d382d2875b))) (q (q (ReplayFast.packedGroup 6 0x28fc2498902964b031c5924aed979a26245764a73979629cc1764c2397222a1c5b14c2185820cbc60ec6ed0cd20cd246ac8d511e6239260ccd910272363a5f5cbeb15893056249848c9827035c06a8a26981f2f14602c6e90dda0b0227bc2c10d221d8c27b4adf95be2f22600c0571801300e53e8b62980300d44614ae597921ae45724bff933e2c144b44bf9979a2ce4337832f14c92f7e5e48a8717222cc43ae8bdf15892ebe5858bae97ef2c4c2e54bf1979a2ce433788e097df06945e347e3814a01fa04cc7e30eb61f5a040c09901012fae13d8abc83f3174c2da85b283e307c40fc4be985ce069c16a4be781720bb25a6cb4d12d12f961f482ec86e72f1c3f1874b06e631843da4097812e02025f1c085121d2f8629c8bd896830c145a04bdf849e214a5eec7e305dd235e46b88e48783023c5d341f183e207a41e045c98b9214ea5ebcf751f111a1e5e484c10e7e1a1a5eac6bf0f950cc66b4833087ff022c4ed436787fe010c1b34bd39e1e3c923ffce130ffe38525e8cbc703322ef2023c10d008e04225e5cbcf011611742174bc19c26082470a4bbf9f0211bc7c14bbd978e0bb44ed8bbb807629ea596cb2d17992ee65e6898915e12ede3ad8ac504961f725dacfd91fd12ece5e280a702452ec643782ee975f2c4c58a8b81178d064e1f7876503252eb670987f91c292eae71e8e4484932f243ac87dd049218ba5abcb5715e92ea65e4875910a609243ee4ba782de09625d2c5c30b652e8e09580fd08fd2e860998bc497132e243174b9f9cce21bc73446d39f021b4c7c14b8983de07a44674b8583f607cc4674b8182de14125bdcb1315ed07d634181f50dbd08ee46c88e484730e5c1c882be845f08e411d82be845b08b411782be96e72f344648c8b08812dae173819905a92d9e70987f11c292d7e76583591d9927467d289d11f4d2d4676588eb1d992d3e3b28b3307de064e0c987dc968f21645a34b4d98c2259a551c66f178907e60fc88ce865b2f2442d8aa2828b23a41964025804a29ea0a0cd911b1e05040a282ec96971cf41604b49978a0c340914b4790be2f6a5a2cf791f19020604088c48e5b05f40ae81950e592d060d982d09623016c4ff45d5860e175247acbcd09820bbc47a88ca960f2c1c5888bda95e32bc45e6470b98e21c2a59dcb3307dd2cd67ee8fed1ff92cb64808b3111952ca659b8720964b0b9c3634b2390ba0bba590c30717892c7e1cb839108ad2c66589877f16662be258bc7790efa0b0257dce451cb52bc65758c8b15db2f343338b3908812bae5e6866716722322574c66f0d012b9642e885095bf217435e885095b72f1452e8bc50d8a19bc30f4ad985a2308416b4ad796262be232ac65506692b565e4875910b6214a322c24f0422214a250cbcf09421254357864495a7125417788e311b92b461188acd8b8e16a2565c5430f3d1b0636086a48abb157429b4abb8efe1e643ba8bc685c30b8417e84e4956b2f243b286c517361f2a558ca1917912ab62d385dd17912a9e06780d3057d09ce1398c1d04e92a961608a6f06692a8e3ae8852942308f45084a9d960a2bfa54dc88d150b1dec4434a83978600ec0a2810a94f72f1c4608c1703a929ce5e7835108b210c2434c5dd0c41218e260886910c529c659f83ee94df1e443c682c08347068c15f46978d2e2f3a536c0a9014e187a535c4b701921232533c30505b9299647088c904da1cb2531c7870f060b02530c6570669297e01a86d6882b10540678706948f1e4c59c8af4948b2f3c3558b7f14872f3c47484ce8c3b2f243ae861c94770bbc26088f7119528b653c8a7b0581287e46d88e4943b22343c4888694331ae442e8a178c5e31dc4284a0f94f2283a508c0d513a909e65678ad105dd09de5e48277180e09e2507c8df1229227626a889c8daf2f0c17886d694132f3c4f689db011610ba503c345067927fe01a80d30336230a4fec16b03a527e62e382370b5927d62ee85a713e7090c12082be93e30d2419e49ed84020814270417982f2231a4f0cbc70aaa05bc4efc1cb183e07324edc201040a0bb24ecc08f0851275e2e085b293ab0c14173819905b91c1e05280830e0d274e01b81b7118527462558a43179d272e1cd839d057d270e5418a850581218e2bd88630981225e49c8a2484ab099412a8abc899f2f3c51b86de864f28f41938897099d27065e1811117fa042a4d3c08b021926967eb8fe687f73f347d483fa92ff3e147cb49559eba3dc24a6cf371e99250e7858f208edf3c2c79343f787ee1dba4a0ce6d1d0124d67368e8692331dcc72b48d39c82395a415ce411cb90f9e1f38e2e86530ca470547719be6382a1efc3291c090ebe6f98e0486d7001c4158f38800f001c3b88f22800f0dac1d783df000e3b4a1b5c36b1e190ebe46983af129a3a62469c8bb12863a0a45dc82d128239ba416c773126a39623b9c7731232390a3b9c3e70ee638c2403c001179a23f44bf894511a50f9e1e283e71c350f1619483c51c0d0cde17a8013086e0cda194c3bd065237d2018c00f001a0bcc02b852b00611db625f8a6280ff0bd40668085047601fa3b5c7f1042e20b2309c78d14f60c6c3b087490c251da644b832714822c745be8bae8d9f22ec3674679968a19e22f1cba917090ea65d4880682ff178c0bf4331866235fc1d4876b1b2d0ef619883bd0ed2) (ReplayFast.packedGroup 6 0x25fe4c583ed17990fee4bf83fa9ac726dc6b14d6581ce358e2028bce9ac310145e746a392521a8a6afc5a9189e16ba6aecbcd14b219bc4644d5b8dea1bcc3484d59978a296430f4d578f362a2c57a4d51923e2c5457f4d4f97921af44378d4d90a231cc4274c5d9eca263c4ad89951332268c2f78c5d0c52253c3ab8ffd1fda3f7447583fd1f3a3e347bd8f61080a3d1c7a84d4b978a0c1c094439f96620e7a6a4c1a1034a0afa086c10d1785351e5998d45865e2bd26a1c13b05d901be12c806f04bd35065e48e51108234fe72d8e709a7b173c0478262877b2f0c6b483bc966b25dc744897d079618e41f9898d1e26256c79489951e7e26647a989a31eca17bc7bc8c5d1f1a18a47ce894f07fa1d5c4758b349a77019c4ed4a5f866624dc47246d984fe1b62069cbc309262f0c0698a5e8bbf177c5e44d3997921b0c412851e9a6f26ec4df82c09a6b26fc36186a482372f0c063811b138134b60dd800d071a00dc6964be18a7e2f82414ce771052394472d4d33880a177436e42d185b2302c1684d31937a34be52a88b68baf0d8420189f085072f2418382830bae029c13a4c8193663202696c2bf0e02230a695c77d0ca5036606c8d2690ef399c43b8e689a532f1c17388c08433086410e8bd89a4f028c4624d258186031415f4cff8a2e0bb45708cfe9a4723ac7ee46e3811e1b8a61dcc3b0859348637a86f30581347e5e7835117f934760478091099d30260918c090249346e51f8a37085934665c98b629883113c620844c97fb2f3c2188bfd0855345e08e82ec87ab01741ea4d1586c631d65638c751581344e053844e9a23014409348cf919e02460488bc29a132f1c2a48d089a1f20545b88b629a1b20845c88b629a17000c23482ec9a1301040e64d0780a204aa682ccd30255340e05480a70abd33f625e8cfc9a03059c12c4cff80060bba67eccd9089202a42af4cfb91fe239267ccb6f16c51d561c48a5112661d5237bca510d0100f637b8ba10079058e0b18cf785e2096250fc16709fd043e4918a1e807b2f0c01e84a5021d33d65998cf3924e2fda678cb13160133be2ad8b6299db0b0426388ff19d7248c4724ce98616214a673ca77171e2d8a5d0c6ef17422f0a478c8f10bd933960b887b280cf0db403381228de31bd42ad402f99c600bc07e82ec8197032c3788bc48d831ba43604ce3978a04c404e812882130424036810a99c3183c06a8be899bf14e42ae447b847a11ea66ec40101aa12d460a4cdb9c26385410b821f05d9336625e80a70891335e0e680b11181335612c80b304b9334e09a813717b1334609f82ec953722a454d4ccf9262264a666c0a50ce918b62e0862c99972f1c0b78039199306940e649f99992137c4fc86fc9993171c2d785b1046a10da4fcc43713f1317e24984ab145e24721dec331077a30646bc47878dd61e1c3358a60884f2f3c62f842699572f3c0478cab0b9e317e626842896bf2f3c20289d18b8e10a24c9ca590dde289223cca3f097e11e4517484b863e0bba2e2c84b0b89256e4e8899287f7317c4e883fa8ea3212c3a8463793a218da45dcb5f12b50fde5a883f687e32d441f8436796be0d9c45d8e8687e72d441f9497796a225da1d5cb5f07550cfe5af833e86530d9c5af832886772d7c19d400796be2d441b3800692332d7c1b38918905b2d7c1b3882c86d70d9c5af8b5106d63d321efc36716be0f7a663c36716be22ec74043e796be0d9c1f343c596be0d9c1e243bd96be0d9c1de433196be0d9c198477396be0d9c3b98e5c92bb002c4ae43f580160fd24d1c84b1345193e425864e8eaf212c3ab499798be265a4cacc5f13290ff64e883fc8e7727447d1873a998b317c7e748eb98be3f421acc8eb06b22f3a484c3071211330e37489c7144901260e6804903a533060d681b1057d304616c8c1105b532fe0dc81bb057d1eb63cc87ac997b1a2c73a487996062c245ed487790f221dc1774cbb92622f3265ccbc5097a04a41b680a300ae0afa65bcbc705ce069c0e64cb591521e4c443410d821e2fb4086423b91fa08ea643c8d1190e233a659c4631963046417649e1978e010417889e0995f13842174cad979a19bc59f88e088d7399c14f8e6888c7118c2358bd899572f3c04785cf084d32a617288fa993b06843ba4c9997922e443b28852992f06cc649c30505b1324618380c705ad323e1b38b5f078a22843464c8d85ce069c16d4c8b85e20422644c933190b29445184c81946e289a5fdcbc302162fec087426181120a0413046d79786010425286d68783173c1e0423f901e20545e4823f060a0b6a63fc3e51e4a3c147874c79909a31fc3e54c6f96622af447e8c6f18e30d5c57a4c6f923624841604c6b81aa0b9430688fa98b712fc52c83d087c32c2c57f400b96be0f846358e0118ce316c0054c6b8756002a633cbc11bd9317e7e48a8d1f952d7e6d981711b690d9e1b38bc296a32d445af8bce93a32f0c4e84c5da0ae0eea62dc33f06752b4e5698bce98b31ba435f86a496d7031c1868b6a98a7031c0d28c0097f32f3452c8bf8988b1bb43348a60987f2f0c06882e7006a042261cc8a11bdd30de5e380350a8630be0b781cc985b1d643f887dc83bb2f3c3578a0b0e5101360ee81c50c3d00ce0268033118527f624f84a917b11cbe10089fc8a2b2f145e486b90e5e1f2c33585149857)) (q (ReplayFast.packedGroup 6 0x59427f4e8380be015c2204e81885201c421849978fe21f5a1dfc997077d0fde4cb83f68797265c1e54975932e25d21b4c99706d1001e4cb800686d7265c1b54e7f972236c273dcbcf16e21b7a31dca930e3a18ea73cc0d51b6d18ee3378a59138a2a4c59c863a9097212c176463b922a23f431d4e7782aa2a546a247d98f2622a43ec4129978a031c09c81289cdf0d7419e4e6d950e39ae5988afe8127113c22684bf06c6232a03ec09300fa074a732c0d517850ffe218842d069a0ffa731cbcd14b2299272ec03b043e34a272cc23105ca30d272bc5bd0c2939563058b409c9b231c721c4450b551f263e187c9158939065e488af0eca1ae463c4d4b978a029c6a54e3f978600ec4e04d4596723512204c409136e2f3a354c9290d512cd64cb8e4b12c6397c1b48bab166938ee229806b089138c60ac81550cde36d23a4ca810e9138be11b8419014624425d5ce75105221045d54e2d8bba1d8c5e44e2785aa19346744d8d8b9e096264bcb15152e2a3427f4c0b8cce36325a0cc9718162d02401ce1310063852712c66f11521c9a711c68b1ce12b6e56d88af17893886499866d11c1328655e8ca1157d386e51b891d145d3866457876510ad2f966028d308fbf3fd47fb8ae31afd1ed67988f33022a2f922b4c7df0fba017c2b483d08e571ed4630872a9117222c4498bda9c2f199c3f387d89c2305440a786f50ea9383e3f287e9095d383600282ee9c17205454d4e0797920c1c13a80ad04e138163d588cc9c07031c5e24dff86aa15046fec0b50a0d270e3348da88ef30c1c138474782a205543bc87470ebe270a6fdc2e300dd35de04d8d769bf3026c3234de1927237826fbc927146e240a1b7c81b06dd37d63cc877f186a0b8c5e34df3960a2cac5804df19032206c16046fb9e621bec7994deb978a031c5e14af18616228c27d472d8e5a2bc26f4c7630e79379e4938c809bcb1bcc1ab4de3901e308a2b2c9310ac937863768d96870f24c41c34ddf814e12dc2244ddd97922e2c42f884e932f3a4c17b8e908677265c19d8c291c110cee19d8e209853384c70a8c291c01376e7a48f47081226dc5e74d7f9fea33fc7fb49c393862d2a399c8af1afd1cc6398873305dd08360ec820d0581123e2468499091e2f626ecc9290ca9375e4938a7516662c2c5804acd886e2b326eac1ab1235041e5e184a50082041a19bcd25066d374e054836313d612f422446eb8dce1bac1604dd1840e080c5ec4d7f81c22f12046c2ed0db20234036c06d1afa35fc0604c7b95fe31ec57a4dcf8c1e06cc16e4dcd88ae36044634dcb9bde1dc45e38e1d1c3e2f0470083ae9b930354173864d8c9a0b526e3c8b114ae37165cb87209b872e444078b6f18053706171822d05a536fe5ce8abc9b7b236409688e49b77101408b84508a7b14f42ae4db997922e44407832d1646214a6dbc0cb0ab628926dac32f0fa936ce3378da894cf088c53349fb86160c14428467185ca1c0416945f193f617c202fc67100be2f126d8c76516662af26d7c08f04b136b620489b3179d36ae17280d505a536a645783ee9b2f26f452a8a24986b0b4c60682d892e7170c6af496392e6258c7338e691cbe394c61a8e50981f182c37e85a696a336042e088ec9573102420088b6956f28dc4d98a3094330b94475c23105b9219e11e8c908e772f146bc8867066115c65e68bc91432132c26088630eba214c55c8ab70ae10fc639d88ea877f0efc1f843ab875638824cbc33b1c4523ae475899687f323ac7ef43f387e62d441fc8f188fef0fcc78a43fd87e63c4a072cf9f07f9038e07180e48fe7117c5e786d30fee1fcc3fe42f785ee2f0a06bcd2101ae0b541868c0e947728ec5e6470f8e1e365a645c153029e24e46a34bf796662a1c5fb4c4591720afc44e85d69803183c17280d50366299a55dc9b31a1d2ab60688bc293b32f3c2e789d88efb1df4622472f8e5e2f1a48dc0c5180119665e186570cb2322c5e3423b923608ea508c7931575274e3068a108d2f236434b4817902a205c4048aac871b0e344e944c99786124c2644337801a0cda5c1c5d1170513de0ac84f68d8326fc3604d2b8cae34aa67fc51919fd135626a840306921d0a643cc87179d369e40686a70d6a1a92507c9b1141d1dc645d87709b4b0c2c45284e4934f269c5e14d35901a34d26d1c30b060e31e663c8bc89b4324e449b82c0824b2f140958c0d0249367e37e85a89b3b182c2d44d9b9f3a0ff26ccca8d150e16a202dc05b1185365e160832f0ebe202c3a440e581ca0afa3a4c7490e7936565f582ee9b2718342d64d8d8fce1f6a6c5c8f9169e0bba6c4c30b169d23162d488c51b01361e1188d8585ca097268cc80f1a31360e27b82c09b03136426d82be9a6b1aac69a4d6d8972123227bc15502a2202c27b40cb81962f0a5f9cbc502522fcc09549958e1e1c724adc95b132935ae6b58d6d17b12fd61e283e70d1a2f047004647978a04a45fa86469aff0194034825c998b3e2431bccc51f3218da417ca37105d18c65e2805d0c6109ce1398bc89afb01c403b825c80db01b4039825c9aef008400c8bc9060e1b6a5eec7e717b935d645288869ae7207c40e82c09ae3008400f8141178535be4988a59144935866b183a5146e35826b6cf3112fe3cca6b5cf331e620fac6b3cbcd1001312e7988c4b1e650fb61f583ed17b1) (ReplayFast.packedGroup 6 0x99c40d84ab1be223cc52f428f86a60a3a03fc0a5080e01fa255c26702ea206c0a981870c1609bc608822b1a6629b2147c5c10a0d062e15f8701088a242a0bac1751785061e6a38b331b42082c5f5417582ea26cc5e784a50b3d05d64d98bcf1786061c22e8dad138a07941368c1104ce1f8c0c5881902ea37c20c5c9b3179e27140f2822b000a023c17289271a8e062c51f8d8d10aa32ac0b386d906921c04023418b92d2259c58a804318c232dc0b78bc6830f26cc5e7808f03ca271413389271a8e26cc6d6826d179e10bc255896912ce2c540218c61196e05bc5e341758e7624a417989b3179e27146d681e50456001444e8187162e062c3cb818f178e259c2a18a0d099631141478165007605d44634187925226cc5e789c51b5a061c494877d0cae2f144b38307018e284c646855b142634aa646ca61179a017c1c74187978e150c6a98bc70a8624a44d98bcf138a36b45098a0d191a010c0c3828f0995354e4b382a7030e0a3c5e68b3f1aa505d60ba82ec9aa723dc2204c8d925230743298335178a2f3402f8307018e0e3a603c451180e114a147cbc704560b9c3f18cb7078205946f882f3188909b6136828f18e931762e0835309a6141a219c4e1080a10ca146ce67051a39a25c0c5c304bd2d865e1808b094a0432556c307034e0b9c063860b05b909860b782608527134c2e18b8084df09bc1498c7495070c1c0638c8c84c30bc4130492b894a167a3e4c16b0f651f1e2f68bc51af630641e2415b82ce056a3bccda115e91cee4958d46877b0ef42f6cd5301963552143ce471cb6388a133c267050e31d22b5cc110ad61f245b08e931d2a2ccc5f5820b0ece36c48028c7505263e0c0c1817d04f23f541478649000a3f94820887b0f2a1dfc3c987c30f8e1f143dc8def1cfa380470a82330c1a3e5449385ed205a2ab478283ab067e382470e8e3707ea38a47198e4b12c60da44bb8f331ca6397c65e8e8907960ff44bd8dbd1eb2376c2ee86390ef22f1439d8e77075e3c743468f291c8e3cfc72d8f531c462a0c62e4aad9a8e070c17a8aad1d1d3a562e0863d10f53a4e5b08b3317d6082c2b58c7505263132748c66f14ba260231ec7950bda08cc2ee863c9d1f17742028b5095073a1479d83bf17a5070e599892715fe2c5443d82330efe2f1c3cc87951a8e083417a81e50386289c2ee8405146e28fc3bc8b511786197401a82e717962a0a2f6c5ed1be13a3651b8e83825a240a73bca5913011de6053877896c315ac63a82931822134c73b860b04662d8451b8bce96c31a0c5b0841a9cf30ff47944e778c1608cc6994d938b82134c3168c310b6133ae4dd8cea9703150c5c04cc9924a24ac16047c9982215ac63a8293000a23e42ee85c30456134c3e4822b0c1634ca47cc22b1666170c43d877f0f322f1c48b816f05c61b640248b15124e2bfa3e4cbcf14da26cc6b185aa8ad73044137827b045615ac5b087c9102629b23e4cc110456001443d8b330f321dfc2e18bc7122e05bc17186d900922c544938afe8ad7304413d822b000a1f242ee860b0ad51f2659985c3124e33cc43d871d178e1e6458a891702de0b8c3e448138c1634ca3e4c0490db10a2e2ee84050b8e16ac62b828a8c3f134c3048413174911ee62a85ac84f72ccc5f5820b182223e42ee88f7179a23cc13d826f06c60014119847b046637c45b0881b1256351c305881288f711ec62684050b82243466c8d9309b2136c5e28c05124e33cc43d871d1a8e2f1c3cc87c50f922c5417a81e50386187c15f8a270cba12fc5568a3f1c762f0c01a82e71507335c54182ec989b2f3c5368c8b025911ee269847a902734cc536447b8466182c23d841b080a29b2408c81110260b02608cbc90eca2ccc5f54bdf89a625ca55acbcf0e52326c4684a6d979e28dc3414a67846636723bec9290ef923260d98a66909718346d547bf979222bc55a43b785c608c41db459f979e0d4c6554487978e00d466442ab88d228144254045978e00ec02281ca854f010c020896684a72f0c0998e3e84a30efc7388e848157094c73b8d45138e02ac1538bc281572ce463d8af50f2a094c2438d450f322f1c523825103822f0c17380aa854f03540638a6c854716942cf82d2815702ac18584e484a32ce457a879504a6121c5e485db1a8a271c17a879918f62f1c523871d162a2f0c1738e7f0cfe308c5c888f71b8e1d945e282ab0cf6139436382a3054e0c2c0558bdf19321ad417786670fae09440de87f917b619cc0e987bf146223240b284130c1a28fc11c8d6c9527100c15f4a6d8f5a2f12243c2531a8a271c59c8af50f3231ec5e38a470e3a39dc5498bc5180a1eb4243825315262f1452c8e7716722bd43ca8e791785121e4e38bc514b228c43378b3905c613a4326830b090e120453685dd08920d8c4c0894695272a4c0638bc29527291c1838b3915ea1e6463d84e9178d0ac65e382b10bf2180c10c88c08f5b30146b7463b989a1122129cb3902b2055c549871d148e31ec3d68bc70c76094c6084c4d989a112a274c2e309d11ce639c896698232f144e28a9300022ce4608891511fa2f244a88945060e28bc34f84bf0196029c0918e83045e0b8c16d4c11952623f473f42538c762f145498b3918f62f1c523815702b21eb4746825305c6304473f8bc898230c1c1118c109d1b271454989149d0f)))) (q (q (q (ReplayFast.packedGroup 6 0x38bc198830b179239446e58765191a02bc2438035162a29ec57f81ff151a2a24348902d0a0208340e0873b0f9608645ce8aab121a3fdc7ab83b50aaa200478285ed1e360f2448d40af97921d945998b090b8605bc0c887991b02284c764850102862a1c54486910ada08340e0856f0f9605fc5ce8e4d015e05ea1dacdef067e0cec65e83f5178e2f3478e891b00620ed47828f310bd93b464068c589d9f031c48442199f023e0c6de846d08ca08621bcc3dd06f13a8e48f8ea29d9b3a947fb4ecb8d1a391a64bcc9715f13b261f08aff162a13fa763c68d11a53b16270872490db2c5457c47519f023e0c5df82aa8c531d44436862890f3177443c4ec39e223c92155ca0b05553b067ba8ebf9e7633ac7b043e99e620fa47994ebd8cc61f5a6a0c1931b2901861ec806108951fc67098e1519b60c743f849599c8e2562665cbc705c6332a4acce511a82396c4ac472588a6113c1af87249d0b3a141df4ebb8d1a391c72d4eb988a638ec6684eb786c2112275ac0a71c0d3ace05388b28c672a345438632815724c40554eb186c20cf2584ca7507c116e62e985b90b59189e53a8c77172e189a43ccd811749189e58488790c4e2e2c5624eaf8b8605bc2aa8d8109fd36565db8d949d5b15545094eab95ea2be43688a751d532c545094b29972e2ca2753ca8d150e12726edc2e30462376a752c5170a320bb2751ca7516620f82750cd8112e53a7669083868a5b1bbc52c8e928a5302745f9438d80aa03141c643358dd60b04335833488f72a1c23d4527951208ea23dc78919e10c0e181836c8483090423d451b8a5a149c28d85291d392cd659a82be9d3f2dc46f14e9d8f26375c4938a130b862f1c5fb82311abd00c601b8030892f104c24b80d509193a6e0538c089d3311145d24e9794a224c45174e95818e0b9445f4dd98cc2376250fc5c3143d3a4e51b892714612df65be8b7717b539de1f28f0495a72b4c63484a09cd32a1c5c78d0e971321745c4494d92862532733c8d919f535be06a80c7019635bc5e24a0394060c92727cb9b1b1636c26d5c2311b552aa6405880d058114b6118852c91cf239c554452d9786393c29685291cb22f146fb4e4f8a5a212a71ccc091789312e3828c4a9c6f102c6c942919cce0a447344c4d82a2313271ac8ab0e4138ce0b388c699e3247c6784e2b8ebe1cf244ac37505de198c44a4e299146221a6aace011aa91d263c7875f0e91388e22b85a694bf240452f4ddb861a1ef26aac3df1aa936f65df82ed08d33e042348f829b1b2c2c48f8b009aab1a3461c83709a173e047c18bbf1a161b4a6a9c8df11fa23923f8c7f10ff20bba47bce67053639a23aec279158e19ec47b875d05dd0e7e5cd839e970b10fc5c282ee98bb31741774d2b82ca32da626cc4d0581187635f861c98cb2f342208c6511952fd657082ee966b11143a1494f929e18a230fc5d116da13fa2f6cddb0c3e2cd21b8c3710bda2fd2647c3710bda323a4a6cddb12990d9e2f6837106cd260e6ed89828c73376c31c43298bda0ca248cc5ed06e22462416c5ed06e220b21efc5ed07bd331e2f68371198d0f9e2f6837107cd0f162f683c4866317b4198468d86e21a323b9c3710bda1dca4aec37112b9002e1b8800b1c72393a2f7c61f0bdd18a630f862899d7376c7a84cbd86e238d2646c3711c6531d66ed8f5298c31e4c5858a7d123e18d262ecbcd11ee28ec6328440989b1a443b18abc98972f3452e866b11c130c62da85d30b61306e2d88c310b512c8e42d8b22982300e40184a6582ca231a52fcb9b1b61284e0b785c309fd0dae52e8bf0800f0dc46ed85ed000e253431e836a941b1a2c72847d98cc61fe43ec49599ce638f446949358cde07ac532492d94b2242e4988a2891f329344454829950e21ea32fc65f0ca9204e49a83be8fc72f1c0208bc702ca07362aa81cc8f8b059c6c647c3914a202450e406180ea01846a143b189760ec23cbc9270e391cee05c80b503a91a860f58e628caf23a4536463d9e36312c78e461f8c3e40fc5ce90408c3f1a845e443f586e238d41fa459b9cc220a21eac3d517990a46430829117910a6e14f829b05d915ae5ce8db0893b08c44b9447b82ca05e21b8ce29046638aa158cbc91ca6397c65e427b8b82102c2d4426f88261774136c47b0b4d099e2838c1b0a0508ae02c82ec84170d8415f41c38bba187a0c3cd231fd905d64968933058101c6269808c806700cc0ba8c110456134c0c381750066099c608822b09a609bc03885dd0c2e28dc3414187811a2f3a0bec18302fa09e4570854118b902362ee861680e3182c20d403396662fac10582670ad609bc4938c4d0af22f1c2aa826702ea15ac608808d04f62f1c136826f06e20d4c2e08c7515c213f40b2816b0a0e249c5998beb0eca082c3b38267000a21ec38e87c30c7a1f144ac860d0b3611040c380330fc62f0a019cc8b124e36f42c8859b0c1a21ec3cc85c106a62f1c6c0852b00720ac443d8799006603445e140338066070c1768ceb00e2019462042b18cae109c2158033093a116c15846579b7a12aa046c5c7178e05bc11582e3011a01243cc887a8af32c4c2bc41879916061c10681e5144d12ae270842a83571e4c43d41759822001425588f904ce3044137817514da08ac40941a38356068a2cfc94107ed023600286d9011a05b412f44ab82ea) (ReplayFast.packedGroup 6 0x32322f0cb9d0bc22f222b4cb89179108be1148878831708bc0c54383870615a2049cc41012530866d08c209a231e746884c119e122f3a502ca05179d2ca64588b2888f72cc423d4c0194f2354a556c23d1559070e11481c2968739745e349599c422f32490c6ef1c151e1e5a18dc68e93088c60045f7936a372a120c4db048112662fb8498818b202c3a44031818a00c21fbc0c31c5d0e9e4908786850f017c1d3417f850e256206bc1a5182102be0578b3301ae3c8c0bf4079807604cc102804f00f109be13783f68a271444289847e9e5b1a444844f23924e356c37a86f31aae2422688c66d11462cea664cd8112cd321651b8c8486072f14669830317b105fe5e38f23151a2a1c2e1816f1516035c71880af166605fc66485df0452177447745df9792207c36188a30bbd21d65e281331a21198643a8add0649096611b808304b1195633086549e4f020c4874ef39b22363c7798140976f2e6c5db4f2381ae06aa77cc5c30b510d6e1ad833c9d9b066c0cb82be998f331c1fb4e359d9a3fd26d5c93115e92fb65e48b9b11462fb25cac8a30f7b202444343bf972a38d2143cef9050d0d9e1b383be841b08f418387bc81af02bc5e3820d1786035c18282e70332274c59284e5178a032c64a40d7815e2f245cd8bc717860b9c1068199164a2f143628dab1e46183406a8edd1b4a08cc3e5876301ae2f145448c0481af249c73380d69e4728dc49389029b5702bc5e38bc3041a2c945e28199192a18346d54c95946e295451549678b8210dc60d495f92ce32544af4ee58b8636042d44b2d94a22cb2625cbcd1202312a769c5c11abd3aae171823105b1393e52a8e92976f2edc7274ea78ec2130a67fc32f09ca1b0c6d14ba78b8210dc6cc49e784962afa4a0c5c3174d24266648e67058123ee6c08a12919f1a3441547bf91a61fc4346439f860e08f456c426f92321a2c4a0420d815e2f1c599820d178609bc06382e7150e1efc5438b8f0eca39fc1cf89e513d62f3447d83c68f7f2f2418384e50f3221ea137ca87178e2ccc5e28df704de1efc5e2860d1bed1efe6e4879910e50f1e51b8927145d09be5e48f230eca22bc3ca86690fa908360578b33041a18345e38ea704dd08365e187bf151a29d45448ea7178e0b9c4938a37015e2ccc6198e31145e240c60989dd14a22f145e6820d0bba0c1c769808d071e06840d283c7088a3ac4476818b0ba2233a106c9e513ce249c5e48765157e3cbc75585c302de2e043ca820d182e01bc6a78cfe8f7f2ccc0578bc3124e28dc484426f8c1a2f0c17380d504de2f243df8b9b0eca36c41cf8bc513d62f3447dc76501aa0b9c3068ee514222b641858da3067223ec7938d9484df183411e826e8f7f2f243df8b9b0eca1b141198a111e593cc652a8c0514553cbe4f38bc90eca27a44938da309ca1e647554f2d97921efc78f88af046621345a78d951e4f21bc5c04909945e240c57a89e713ca2f143cc8db112122f22791cbc90f7e3c842ed436b979a24c41b54f21973623fc5448db086d72f34480836a9e3f2f245cd86c5115e2fb63b28c7897af2f5c07247b383a62fb43d94ceb9e7a33aa78ccbc300820b9c085437d8c1a0df278bc1a508e11f8e5e382e703421f8a78ac6f31b4138a63c98e289df33be47384d439a86114a789c43507652fc65e68a5917e13c362608d5c88db22bc2364333866602aa387c939126e1c3a502c8e3140a29b260bc507182e1402608c0dd182128ce5198a4b145d154e5e280a71d36017c2a94f0b951a06aa784c6af1416321a2ddc5d10b821b7a2a9cbcd089200bc1b1831f0982110206fc0df089112662a985bb09320be430a48fb85ce035476e88fb0f32064a772cb1f18a63b92783c69110e53c0e558832d05dd3c065ce8b911dff104c1364efd86161f7277dc31f0f6917b62f68bc49df321047294ef7961629d457e474d8cda1a4228bcff51fee192428c85170e993bd63b58a7a9de700143984ef185a2139406884569d373a6c5e24eef9a920b4a120c19704813bb618a81229dd708f4306826c9813029c18a8c089dd3145c28344979262328a1fcc3f91fd90df625a837d092d293e16f82dc8e6f2d1c52787369dcb091c12284571b023b92281c50318aa13f2773cbcd065e32b647e8cac9dcb11147584ee386c618ea67fcae319fd242606389089dc32f1c17381cc9dbf1c043ba4edd81aa1dd276dc035178513a618384e89db325643458e709c6328dc4938a2688db1d7c71844659f023e0c232846d17b107365e380410399314e1cb8c529daf2c541334e8985fe0b6a237ce8907950aae23782aa970305bc5c04ed599ae10d26a1ce3b00c7018c6a14e1d9c3a3232651caf919462bd210bc2170d6d3b4e4818a27178a032c768c30709c918fe2e3863e9c9b1dac70a4dcb8d563b42555cf3b19d51cee0208d288bdb0c541c7456f8196379a2b6c2290bba18ca1facbc5177a11fc29443c9946e34841d243b5875e1a320ffc235046e0afa0bfc793192e06aa057c0af178e2ccc49387931d5505ee03480771881052e51b8902815f02bc5e18ea71666052c3cc8872829736ac72c8df71789050e021804112c102be1188e7d178e2f0c1788fe51eda37bc19f833b197a0fd45999005029618342fc8f95124e28dc5848eab1206289c6098fd50f322f146bd819109ca05bc2e186c7060e)) (q (ReplayFast.packedGroup 6 0x7e45e186ef178a0e641fb86fc82b707e41ca86ef178a01745e186f50de6032c1bf8a3707260e6449d829d0ace14244d98c75097e131c0ad8bc91126170c0ff8b350c160c6c0b38a1f1a422364280853f122a23945a684ed06c60f4c1818319076117fe07f83d28a43028c45c450983f20e543778bc500ba2f0c37a80cb06fe28dc1c9839912760a742b381ff1f5a31d425f85c312e62cd429085ff0bea0c6c0b38a1f1a42354c46c850904b630041b18b4d02920c0c1e94fad825a0c6c59a4fa1923a32127b2c27f00d933de0b78cf69e5b26dc4d98fa081e72f141b680f308fd382e51b86a3120537f623a8f2c83f307e45e1450b8a1614446694dcf9bfa13fa0fcc1f91f2e2f121eac9a91c1503ce07983d49087131c6f444ed89da052412d474b8e96210a0fcc60b03f1344e548873c83f3134c0fc849d136637da0fcc4130462182417284d3036603546e78cdf05fa0c3c25a81f9091d03ce07983d08f7b22943de47c38dde1f0a208c4111ec9224e4d98d128e4718e44c646459baa0afa1f4c24f18da19121f2c8930e45045655583e507d2045447b859e98eb24ec51b8a2e8f631f9c3d84a4196e21282494c1ff1df108960fb865c82b72f1402e831502b638e405088b880db1b6403682ec82b708940ad4709857e1c240ad472394822da4391478192521e020b0c16102e631d27d5c17b05d93ea652c817501cd34d63798d3498d3295437788b6836f128424a8c68835f06dc0d74fa786160cb21f5c50d0afd0c0e5e2805d12fe0fac1814c83978a017418a848c909f21344278c83179108de11b8910822302240884d538dea1bcc6a94fa59b4228c2036c08900d93e8e2ec8bd89f4308a42ee85aa853b134c14e43b18bb20ec27cfc235046e22e214ec231053a182c4b943d781e204141eb4d3f9c8a34fc7424f9b8a921e7a721c5dd1c850a7614e8f9b17893e762638cfa9f372f0c7cbc60b018e3e5a7ccc16d04b602ec2824df9978a04c46fc43a181e204141e9427f84fe0e82246cbc5097a3a6a14ec29d0dde26cc718429d853a2f0a0d7c1af057d0e860b6825a853b104c0e18bc9146e0e5430489b306b22c4c49380d5096a12341d0829d12d123e625a848c853b249c5898789150e34345808b65053a2cbc7cc878910421bbc4528e9311f20dda7cccbc51f2f06cc1868a1884cb1bbc496423b951e08ea12bc26504ae2bfa738ce7107953e4e4358e0d053531de1ab8f06958f2a3457a4ac3958e31dc561441f87fa107a7c8c9b506ae2baa7c6c9b1136a0d5c3684f8990c202a450bca1717913e1e44c88529f0b02a443088509eff2f0c6b487c6977b08cc56c4b5d96ba2bd21cec01b17790e6e1ce839a977b006400e8bbc9efb3cfc4c14f778b3e21046634f73998e2464420859e9ee323a45094f6f978e150c7adcbc705c63d6a39dc73b178d3aa66518af515f22a347544c97992e2bd24b0c8e912c13dae54385e49ed32f1c1788d08952f2a5c4b0474d92621d346a24f6797921d940c98f5d8f963d744294f6587223ac27afcbcd1e3620044a645e597922e443b285e51932064c7aec1ed17d53d6e0b781d29eab1c3c6514f53973e11ac65e4f51800a2c8a6c8c7b5063a1bea65bcbc70a8605bc65b4b999b223e32399c30b0e662b62458c5c3046216a2390ca53173222c43904c2f85e230ba5f5cac517d619141774d59845a19c2551caa31ab10f0e5e38dbd043200ec0e543bb87860eea575c92715f106f65e68aeb0cce06f27a7c8d9099d393e3778e4e9e870274095439b87363d0a7a6c4c71a193d2e5028c1105dd1f5e3fc87d69e930bdc1294f478ba22dc460d4f459792228c40487ee97772f1c6de8219177530362098c0c9e87115c76e4ae9979a29745744f3d8cde07aa606c4b718191a2637786889e77101456846a1979a2f144548a590d4135b60648d6c9e73069c6e44f378fee3ca2072cf8b01c93bee77d86fa921f090c48742f985f2395a3f7cbc90eb2216c3f74f3589be1bf4693c4451a4d3cbe5e684c111ea199c5b94eab834e212a28dc51b015d1e4645187910cd20fba5a5ca6f1695387e52d8dc498db31b43174d53945a043c1604d1396da387a2f9c5c7080a17ca1f2cf1d179a3c446a98f251e0a0f9455541bd837a1f6a606c5dd1a250ede0d383b7181a3aaa791c5d116da357a784ca6f058219b445183ee9ddf335c176484390122c8c4214d9591522f242af876503262e4435c8d949db32db46864ed18ba22db42d44e8b8eca2faa72ec75b157d364620e8f788c2310143084d8f87ee1bf23f7c62f18da2b52398cd910e62363a3f6c7ed0fde2f6a726c05f0fb538be19883ae883f3ca420ecf3f1711038e20e841f01c63bba649c199192538866028ada84bb171c047825c9bb706646ed4b3587ee2cd270fca771a19382e5288e1a9b9b38f4722882b1db1372e7bd8f8c9b8f384c10d8e149aa71dbc5558ceb10023c744a14cc79c7a20b42cf8a0d198d29b651b8a6d18d331a446e4d2d9da22f2265ece4d1c2532366a484e498072e4c60143ff979e12941ff4c75802e004c6e643378026005419b484b8462212a3a3c15910461d1a4bac011001e34b21f9c97507e50da61b483f292ef25d44bb45ef86d225da1e1c5ef0785260e63a8982973b31d47b34b8998ea3d921d5c3ab19790cee19d8cbc87973a2c1e548799c3e) (ReplayFast.packedGroup 6 0x63c4c046598cda1a0219ac933137a1bd46448bc3190a1e7419a8bc5179e28fc0478e110192196432943359202054c0a78151066a25247484eb389da30947674e698f26336a733c77f19b538b607680f5085135b6269860b093919ee2f08e2d0cf523ae17188ea985f0d647b8468582b62f1a341cbcf0d0630bc3424c37881630da689c66f167e13e2676c119027e13f2647cbc308fe33b417643c185e20f02613c5d31f452c862ee87248d672f1c0b582010f651a9e35386b30d490ed61de83b486e3323c1b88bc683f707ec0f7884c80732f1c01c8cd68e63060c0c08c190e622f12552c68b173e2f2248bc5c30462245a530c2c10cd22a92091c05f0cde2c8409146f78dee2f3236ec60b0db90eae1d58e1306760cfc6f78ded184e3852484c6a314c1210e0a88d6c836f06dc5e7447588ea242214cc3570531016e008805a87cf0544421417f87ce05fa08ac1151799095e12b8f9098a3055c7ce4c4b93663b62071cc5101c5300e4de8c0294f3053c625499f89a62a34599857890cb2e3c4cf42af855e2192413c8271a250fa653c8fbc842308441f44e1f93523e820b0c00f02c137561bf8f9a85f312a417c48ad915a387a1dfcb3d077d35364d58e6698eb26b473446578cae2f3a636cd4d1791243e207890e98b3022c63a40818832091c0668080963b271c62c4b11979231b44294743882e1d0a38cc30b0e310f9658e83e4872f0e5c58849b990de3e4a11dc9b90475089e1138f269b830e646ea4d8d803a00644fa4d558046007c4fa461b94b62cbc30d4a9d964e2a725f3ceb317891ede51a87b694db276c3d948699662363220aca6d179d01ee0e1807a872314145f381d280f71224245893b082a21a41c88485150e01ea1c8c71d16262f1c1c88b3910e61e646e48bc287232f341c883971a923702075cb130efe2be203dc5dd1dd500b6075802d00f521a624484851aaa3fa44344c85935232127f4c7931051105620a8bc29aab2a340d549df93be2f1a1a2c345179d2de611985e116b6169a5bacb7516f22f6a1dacd5507693ce63078f389fcf134c5654fe3833a2f1a5f3c04917cd0d161a284289fc313c40b584ef17fa3a0466849a78262269a625cbcd1662312a727c9a91c9d3f7e3778fdd94b2039a7edcb311ab636aa60fcbc705e205bc4098c1f039534ae6958af89faf117421640d9810a03627e9cbc70a921cea031ce8100c610c2487c085121d3f462098eea9f9f2f245a38809142d2dee3c48b7a9f9b2cc44988c7a9f97005c00884450bba11220bcc223035a059c0bc4fc9897e12dc5144fc79c0e0bb27e2cb0b0e393c365e6891d1e193f0e26e84df0b463b7a1dace01178e37b445083b49b5f0b942e382311b5d3f0611885c719a919465458b330ca1336e53a8cda9f7f17845c985a69f7b236c67d4c59904a31627ddc77d0c4a0b02748cb3f1d213ee61b189010899344e3c18d129f172ccc5438cf299432cfc650417f82fe3a121aac171068e0d522bbca510aed18de7c586369f6f1d8c4f64cf9902a33e26ffc3531bfd3ed602384e09a4b2f1469282bf00aa047a7d9c08f02c619127d8c3f70c893ebe1788dae9ebf2f0c66b8f5e922b1bd437989149f5b333c3cd879d0ab53d7e23f89c0922b131c160855b122933b6045810c93db26f467643ff93da0ffa322c8b90c893d0e2ad8dc29ddb150c7434ba397462f12741cbc502623d0a730c085057d0cde0518336914f2dbc4de8ce6899b229c2664dcd861609c26b6c761169501b617886d900da05a412d4ab7923a2ada66cc5dd19b1310e62183d28c4723a458586229aa71514695cca515ed26765e385431a550d961a28d5286070c0c4ce83649aa714ac758474389ba1d0a68dcbc3094a042266dcb3315f9331e6d08e828d770b9c35d4cc1951a2ccc63d4c3b901638aa02dccc100b52eae4938a291786022c68d442b979e30ec21542b19c8a0ac47308baa991b0b9c64642718ece1d94138409d803e006404e84e1089d0196032806b085532465e68a51126224044704a61858230145304c7588ba027409880c08ee72c5458981d285331c1419a417f877a22ec7048e1d1c8e1dcc0bf8298988f2f1c3bd8372986f124c6b64c2f83d207bc6434529978a04c429440a1978a028477647b38f662f1a600c08319ed2cd61a889da94c72f146bd8c1907bd1c2644e870890cb21944314a459e0a3d7a1eccbcd07a6311c1ec4a0d979e26d4522449b89362f0a4faccdb11422f1a38cc0a90e32048a4cfcb910bc22f2405380fc925329ec66b822a91b313845fe482d889e12fc4704813985e2f1a3e4cbc705e230da3decbc709c227b43e4468d923e2c542a18e6c8a13182c56844ed85ca088c64841079786023c178810686cf35a45e18bc51af630646634299877a22ec7048e1d075e1a346e68e3d105a0d9c506881283f332fc74a415b89a607e41bf815b072a2f0c49d8a370a12240c513876918ea032c27688d9169a0a646418bc910122f1402e84bf169202a43b288a3142e1f2c15683028a432dc47a6450983f20e4c1cc89b7136614240fc89b51362298c0ad8bc3111a13b43de8f97178914265e4860b13e913b637784ed0dde2f1402e80cb1a422d2418d852089db12f45e24303968e267c1b2429d8dde1ef20adc4d303f20e4c1cc83951276056c640882f136e14d4494415b82b6))) (q (q (ReplayFast.packedGroup 6 0x23d26bbc05d097238e26bac4eb09e21eca69dc1e31a75333e078811908a532b66568bcc995f382470e4cab825a386a226c0f1089932965e7811717f9327e75a8bc899272a34543849c870b36843488166867b0e1419e407b80f629aa542c8a31509130e18d851d09861cf415f8bc702e21c0a632c9b70826240a622c23d19251b8e04886e297ef0e545f5ca8703552f665c789ad16c52c0e17d830917b12bfe11087eb178d299608581091251281e5608ca5157d27c659c893115f1125e59c84968d8b22bc3628c789327397c73a4077924e3f12034c06900ee113a4b0ce131c2a1fd43fd8bda913329d45998ac4885722644434277979e10142e3842a80fb02cc03e827692672cc44988afe8f8b249c58444bb89762f62332c361140d074e3328960816702cc05b81d28d432c542a48afc87d335dc5e4435b85de2c8c35e885686830d041ad43a785821a8c1f4434586ae0a62167cbcf011e171c1a242cb96562c0c57e42c79262291a159ca29193e289a015c02b09b2136c3808bc285332cc46d5424b9262147a0e6cbc702de07320b3c79316662bd2076cbcd0cde1a82015c299091600aa056c11d175d00ae14c893b01da2f34056840900562f0a056c9931bd500ae0768bcd0196031c5e28a590b1a28fc0638bc5019a0b1c16787c5179e3b4c0768bcd053200ac49d82cb0566023c2e78cab06920afc18d8e3302ce36dc131824b074e02b45e38cb7007629ca3e2c29912760b3c16380cb190225ca076c79314ca2f0c4f88bcf053224cc1c982c705661c043e282c7059e27c45e78ed3102a0a6449980cb080a03b44468cb481db0e4c380899d01ea03b2532cbc5018e2f0a3e2c08f0f8927c614c893b059e0b1c0658c8112e524ce16782c712660b1c16788291da524ce5e7856f12e503b65e380cd179e00ac16582c705660e4c62285431266267403e80ed007632ba2ebcb131cc90a6614c8bc5018e2f0a14ccfc1179e0b3c16382990b82357a14ccbc30bae2f3406580d5125a333c7d689311b5a271c4e28a8716622c045e689311f822f3c4ab89470532319418d836313e21c022ebcfc1179e0b3c16582c705662f0c06880cd124e2a1c7f685d7057e249c5fb8bcf14ca3fac5e480cb0f26229440a8b910ece214c558831b150e249c6ba88351846156c32f8b3317d52fde5fb8bc69fdb0f040478bc70f8a31145bd4feb8b8210142ee85b29fd30d24208458d923a1632100c20114f539be1a18e6e9f833f045e14fd780de0e427e0c2cf058e3f044db89b31df13f1e04787c518893f0606580d51c613ef64988fde9f6b02a40538bc511521bbc5514fa38b823a94774857502d60bb27d0c3631cfd3ba61a88ee89f3b2f3c7cdc5c114e538ae5e7808b1fad2c5e17689db007634a21ffc3ff11810a4658b8e2a851b167c148828c9f2730143518a289c7f2f0c5e38019003a00ec4948e3e991f00846474f918192032c512492b92562f3a7b8cbc7054e25a458a89de88ab101427084549e7322a418588a3071e2f22798cd81057e1114758c3471d610ede30583b69e4f04b41e44eeb90a607b43e54e5d978a1bbc52c81ea96f318bc5bc884c90ef17845c7826c851b210443b8bc900060a3417646638cc61f9c2414ae395c6397276cca371e6135365448d4c9ccb249c73249f786160c345a749ef8d7a27dc4f74c5d979a2ac4196868718b93a465cd8901157d39b64468d5b1c51016e068803700b539963c48d2a9c232a2449b8afe98d708c46354d75904235d26f0c4570b6518563bf8b3315f9144e2898cd28aef15dc5e642eb85d618525b0cbc302622d82226c459089937561838e9a99e32944670c9a9078d0b5618588a305a933365e485e10eca31e2644c24514c92b7e56f84c0990b28d45a343e99a6e0fa2638c2ef164621ac118825c910b2f245cd8f668bcb2f0c3778bc50dea1bcc4c0888310fe22145568d6d098e2ccc2f244ab99aa12aa61fc08f1f81305622b862c96d7124c6474add987e10da4c4c04f023d2606377860b0196069c5e2830d11d51e7e45c879e92c3262426548659f6a10b204ec5e11722219404e8fc692670afc44e8a64912f08040b581d68e070d243814787999a0afa3aaca3712c1132673284c88c6b24c431a46819a921dd230ccb150a8234aa2f8c15b1baa2f1a28fca87066b2cc457a424b82a6053c5438b3118e1063e185830d14e1063659889bd14a2063c5b58c1517921a0419a893312022e3c0a78151112e1d54517818d147a28d44c0824b130e240452881a703662f1c53887410f0e3212125c24b0e422f243b28bc30a3e2f2452889bd0f9a261c4808b8f113e2f6c2f884c115ba1862125ca51120226044c389bd145e28f45c78a710f0e1d9444f87db0be2130412586188a3f2f240638b8f05ca14bc11988530a3e1af44314c85913e13042f8c6bd0be227ba44bc9bd14a2063c0c8889696d72a1c44b8b3116d530560c78a51137a2cc460a8bc3066a3acc3404c15950e225c5b5c19110e51a060c78de1178919662008c14831f0cd44de8a51031e1964499815302a228c4602819117862f145988a51137a28c40658a870c1e33c45e38f3919c2244c5b5830b0466179232cc933150e2cc4518819115e9063e499890114a2063c5288681072a1962340c60f178628dc5e78a510cda3374340418f9cda2a1c598894715ea) (ReplayFast.packedGroup 6 0x131c4108ba1026a04c409b813d167e134c3b288a3098e101430588210a8614fc29c8bc7184e0a443bd8b2713ae23c411e8db8827b04f447e8abc827b3484537825e807b1bcc37a84c7020a2f3c15588210eca170401e82ab0eca228c37986f5098e04145e789c5124623541f28db90f262d3a01ecd2114de130a018c10500620e345e784a5080a0fdc04782cf03fe06bc15f803d04ee05cc2704031820a2f3c37986f5098e0aac41080290196340c451876502fa2f34018827f027a3baa018c5a309be137433a82bf197e00c20bec4d305561d944518105179e1bcc37a84c7104200a43c9813d1dd62cfc451882103da2ea40c9817d05dd04f60828bcf0c1617ca082c2ab104200a40828bc3055e04f430582ab07ee26cc1c688930de61bd47a686fd0ba217c42a089e1179a099c18d8763104e0d5415f42af8de61bd426388a30eca3bac13fc8a30f262ccc3b28d4084cf348448a800106b2287c15f413d946e3e2c379813d04ce09fc08282ab04762f1c41080290dea26cc7a684cd123a34845e18b6916ca1d8c0b785431cae0bc41578f7084ff2f1c0ce82ab01962f3425e805d0ace1bbc44986f30dea26cc7a6839305262f0c2e88fb109a6150c35982f11d0e04741fa4267978e041415588210052157c0e0826710421d944518eeb04762cfc09d8a6f17522a440c981ed05de09e4570829284cf2f3444986f513663d341498bc3098e1744269816f0a860fdc1788dc10c3e0474130800103fe068c7eb4261914629bc5998f66827b0aac37986f50a4104ee59f8f08820b04145478a911a4104164d981050556208401485d116c5041626982290bba182c1558029019616cc20b841308321bbc6258abb1786163c3b281050556032c30582290bba16cc20b841308321bbc5e1858f0eca228c0148abb0dea1bcc4108b3f0476386c6908a6f169612fc27c83ad00be09ac74d410596662f3425e8875114609fc13082ed020a017c50887d4820b2f341af84bd014e3a6c09583d906020c5c1358137020a04f409d82670a762f82130ce8304c2017c2be8bc68b1f314438442ab979217741558bc304520fdc2c7841719d5163e30585c309a616ca23ac6f30dea131c30986f119f101ee249807a85570aac5e68a87058d0aae140858f05560a0437986f500522f2426381c308ea33844f286508b1f2f3c2028bc90bba08a436e4455804611521f2c23d0c550aae1408bc317921a546f5841919d50a0654381aa805300a45e14243978a01742f640df979e0c7c00d82ef0556190a030c7dd0fb6017c79c404b97922f140538307193e00ba014c0290de61bd41c286ef178a2e445e480291a4200041fb8cea80530c6c3778bc5171e2e445e480cb0f36090c75780cb17222f245c786ef178a37e45e38ca716b617845ac879b0636029c5c68b870c16134c025860b17222f245e282430636272c45c8bcd00c224ec5c88bc9171e2f14121831b014e2d645c68b870bc228cc70d83e5097e037c25f8bc5014e2f9c01486a70ec22cfc2fe8efc81bf111406f82be80c317cc5e7404b9d6e24442c785a508261114312827f0ec21cf41d68281009631443b08b3f0c0a24c431a8a33160d012e5e684bd00ae012c095835f00c124465c88bc90bc2244275bc4d30c162e445e485f3179d3abe7ed8bcd0d2a12f415f80571ba9012e5e282ed08fe012c0934c5199062f9c6288bcc922308a45d24243814e090c20c89109bf32e443778bc9178a2ab465381aa98a312fc70d48d997920c1c6818274883726cc20d48c7978a031c1838df891132f14063887482e7057c0b984df118d16860ac85a118a115265e7840511b10d365e3834d0a923bba36cc16d0db234f2215c809111210aa70bcbcd123a3cba362c6c5179134ce5e48809114a2ac2315c60b1a65147628e8dae83db2cfc5e4855f19322e443b2819303da2ea43158ac885230b043a2829099d7182c0fc4943955633ac31e894298172ccc7b54985897a261236fc6ab0dbd2a8e5e286e90d7e2a8a51dc015068e3aba39aca750e6915ee5e684c109962cfc3338a3a855f2f241578f870af514864d98520964f385c6398c0a85ef0bdc44682d68ebf2c9c5828b008a3b1d7c28e486b90d60a145e44a019f0228047c14e6b9e3a2f344bc897d1cee0ff222ac01d06be1152231c34f05d9088611084629c0f24c47354deb818e2f24183823d19b2029c2ee84bd06be381c6d9805105d91b7e5e786df0a3501460998051025d1b7e1ac86de881310244d98deb180d0e4e5e6836107253ad60d3864c9977115c3058912920b114448280a90bc21f2a1c9c39307a12fc665d8bf09ceb38044508cae9ccb0ac42374e5f911a3b6c5e345ab8b5a315c2d5434582a6053c1a24a4f85fe293a45fc2e3117d395e2698c2e91a7296466146a7897e296471c467d938e1a9a12fc73d02e215d4752867c81672f1c0b480b304bd0ed61da88d29bd711645e74c378bba30da6d9cbc9013e01a413a4c37880a3b124bdc79316662c02291c93b162a148c38e49598f26375a2accbcd12022cfc4ac42e985d217e42ac8e5688f311e408640d9880a0afc22b80d892f325e44bd863d1e51261e11c8c3691c32e2c3a94175979a296447e817511c1261615f84451d6d218e59f8db28d2b12f405383611f950ebe1de83ae855f261c4c282af0d2a218a47acbcd123e)) (q (ReplayFast.packedGroup 6 0xd5c6f44895978e2f3c2a186b31f3522465e3888d188d1dbe788876e90f33dcc522423b979a23f45478b3f0bd62f2411d883b179d21a62a18a128bd72e442f5483f8b8237823e4c9b71366169a203c40715250fae5978dc4842b08541f547b585b6309416b43db978e150c02441cf87b6073a370c7b51acd19f61de8e751bdd18f6700867c8a37107433a84d78c7a3c92126cbc5097221d20d1c6ef1b2d0186305823d00c1057e5e28057071d01864138061112a20ec5e7406190f2209c40a802b0f922244009801709ae06e40bc8e330ece2ccc3c98061107617740af81a3111a248414086e1178a093446c41a3902a2f3c4d9879300562f1c7b78a8705c621a40d187fb0fea343c3708bc50c36146c5c3883f06b212b473d4895936600a441747c98f9221e4413889517851f260dd87c917852256008800d03f224845e248798386209c5e188791f15224626985dd1d3121e6111802b178e0f044348bcf178a26cc6fb42dd834e0b8c16e4869834e22fa427c30b1129210e2ee8fd0907708f4315482b8c16134c29b47cd90a21f34427482784522f7a411cbc50266262240ecabf15c62fd21dec3bd1c3a21e461483ae90330bbc13c88e68fef138421647d5919e0944302868b0d9d1e36216804719611e0e70e8c6706611dde5268a3514611dc65e7840114e502c67e980b11a111db65b689b31a19119e4ed846108ce37423a2c05d0fa91cf601582dc860311bc735428991222f7204dc3010512026c13a472b9aaa36421c5c05d07151c264748a3712d11c0e52889bf14491bc65e68a511c2d1b7643587768d9f394476346cd9792228c3e546b1897e12dc45b46978a0a30f42804689851e373c66846858b863cb2076cbc50dde03b2198c3311c3a21e46148e2e8cfb0aa470488791cea37bc71746798b663b2c4508dee8213257408443698bc617b44b1829106d1130e40c84c2813b2e3c04e432985520ca233acf41171119967a08b9c8ca33d044c146439e7e2e7231ac7f712f1187e3fb8f2a87fb0ff44bc461387fa3caa1e5ce73079518167398e8487570eac72445f18756392a005c3ab00150cee19d8e488bdb0cec72545e38676002a1b8c371105516ce1b88e46877b0ef43b845a3877a22ea198c3310ee112ae2558bce8b43301c482458f83322c5a0bac8091cd905660ac817486cb00541b241e783ce34ea2c4c81f103a3c222afc52b1e6115063758a608a770564421439b98920e6a0ffca8903fd14e64d98e9e881326f420445219aee2f1228ec6e90cf901ee200807a89f30dec75844cd934e2f0a251c4db191111d653a886888cb37545e2405b8702016a22cc5dd19990f9e41183e68807054c2d043f5802228ea174c4a305d10fbe4928d4c87cb054453c421184222f220b0c1ad02c103b60768bc487a3295469b8a30875b247451b812d0d110e4e5e7877d025a3d3c160438d8f122c4c6954355896e30221a6cbcd16723572084c96306a901660848059069a3c4a1c1c2e71d690da6237836886ab39941b443178efe0b3e589892715ed0ae625e804a855f1e4c24b42ab9792394c345896485530cc445d429b9792394c345899285232f24728884113250a1e40481550f061d141f34281911a20240148a8484ff155444b427788061992133cda1160108660ad8fe284270864109821508c9098608e839084bf1e344548d12849f0b8c2c4424396622c2211ac72b178d07fe4978cfa8347150c0d1853683db1c0c32241e98de634846d08cfa835f3bb4322419795961a120b1c08f0b8e08d40b1417d978a01740504173802a00340ff8c00805300a43778bc482bf00a43778bc4805300a4140413d978e05940cb8e87166a1eca05dc0bb04b500f601e8bce820b07a40f9885082071acc23f40538b823ba4561402980522f0a018c6bd13d223d2014c105179e0aac41080cb0dde1bcc37a84c702fa00c4690876300523e5c68188a3167e29bc5a583ef02e2017c095813d1b5d00f622c8d1e805300c4690831b02fa2f34014805d0ace0e4c7d88f8b178d00a60188bcd05561bcc37a84c7104200a401e822904c100f60828bcf0dea0aac0188d210ec61bcc2638821169605c453783f70b8e14745e38dc1007a3eba018c17d020a2f3c065808f07ee171c37986f5098e1bbc20282ab104200a40ac8001138a248c68688d503da2f340298105179e093c01482ab020a00c45e786ef0de61bd4263817d03da2f3412f8567138a34342e38405104216645e6805d01961bbc1218bcf011e340c3a98bf310762e8408184ab04ba0e8414d40538d621a5c715845913da23941b18cd902be2f340d7805d0ace0f641e888b91f3e05cc176847f00a62fea0afcd0311461d943a9855f19fa3bac41d85990d923ecc3668bc70cf21dec5ee84830706017c14388b90256000c23f829b02be096a12fcbcf124627142498a3f145e131c0f68bcd11aa343400083f70b8e20844518765049e17742cc87530abe3bac41d82a913d21b247d986cb0d9a1b3c5e385e30cf229a43bd8bdd1a82120c59e8287032a1db45a682b911b62e0a127c40504621b720f6c8fd0eca2cfc55e417d9f2e182c0828bcf097a2f3448e84bf0de61bd426382ab104200a4451876502fa134c2f9417d979a2cfc3a98eeb0af62ea41278a6f11fa2b2209ecb3f0dea0aac3798105179e00a423a84d30eca) (ReplayFast.packedGroup 6 0x2f3c5e382e70926100417c44279792187c20fcd6d00cd0aae00582aa875b28fc249858c81ef2f1c5e28241121e03da1c5cf05179a3c6c400841e81ef2f1418a80f685f32f1c0ce839d11290ad62a382f88207138422540f7979e10145e28bc7033a150c47385c1007a040c69283490a920e74102882301ee109a087c10f08e909ce202864a84c728fc7e4420987162f12033c0670bad01a63ff88031595019e0338069179e2cb42ee890d151a06aa069cbc705ce2f3c20285c1007a2f4204fca4d146a28a2034c263165a019c2ee8fd1178e066411e80d304121bbc4938a371c620d9463289b5136201a413683570c0617e415a8d2b162a1cbc5e1839d0e4a119c69480431666355c2a04069813e01a4139420984c62f0c2fb892704110d9625f84b501cd098e069806719062f0a033cbc300ce2f245968263179e0d92131c26300ce2f242fb86ef114a20244938a371c62039c4d88a5b149a0d5c14e842b1aa6223c5828b4716fa2f6c5c588530ec6331c32f8f030d26280a131cbc71786034c0158067179222944048b2d082618341cb826286cb249c45287931666082436886bf08b22432104cbc7033222943c98b330eca06ac6958d5715121a4458a8c210cd2010c3f082091a51098e1738bc90462170c0b78ee5010608dc7c482628533139c2718a6c84c32ccc74541e78c86135c33241358042007c00c8bc301922daa033cbc7033200ac5e2830d11d62cb40f38bc501a612f402e802b1692028c186806711b217e415a8bc3179e17042028bc7033204d409b803d13b6040c53d854d006a309c5a841e781a62f1c5e48bc5097a236402e802b169202a45e189070332202449387930356228c6a98d5b0d22285c58a8dd91ea2040a0bcc71f14021fb2094cbc70b860bc40b78baf04c2284a069cb2d179a034c09481e717862f1406380d3014e04a43c48bcd16622cb411e85dd1fa224c43688dab1fb60d945e780e7097e22cc0bc84450c65079e3c4823d0bba3f447de8365179d04a65e18b2d01a617747e88bc703322f34598823d05ce0e7409483ad1f7a09945e78a3f011a17045398a8d0a5904a6069823d179a15c40698bc5014e2f1c0cc82e7073a00ac596823d060a17747e88bcd126225bc1208b31053212fc35388b30a5204a402f8445105a00bc02584490aa605ac1b181e68ae32f3c3c983648a5b354435943ad882610147de8bce8533039c37a8caa84af1e4c30341e7923e25bc7518b3110ba1b9442488470d6a31bc5038a8d15123a941ab854b0b861412069c0d30f122f340f3860d19260a62069cbc717860b9c0f380d503322cb4306825708262f2440485c1046205bc069808f11d623141318f0106163e121a2c7371799095e5e68931179e2cc45e4880912de1fcc45288ad14b214b41d68257068a19ac58785708fe72f1c0f38ddb17891fb63f687f283cf2f340f38bc912622cc40ba8c7a83cf2f345e48bc717860b9c0f3840512622024118816f1a7a218452387bd8ea617843194773978e066417387bc83cf2f345e78fbd005628dc5e28bc7033224c45988bc305ce170c0b7879313e23f6c3688c97175e1dcc7e4811d03cd1c2678d8bcd1e6e2b8a087cb0b0f3a1e6c498812d1e4e32ac3848a7f12da043a5a6c09f08ba31025a5c1611f391e1e1cb8993048227cc3c3482d979a3ee44164b3d8996110425f8ee2966b1e4c5ca4b2d950e06aa593cd9117312aee72d85b315763b2a13fc2e7008209fa1ffcbcf178e01041ff4a09978e282453d4b17804600843704b0782ba05dc37d41858306061437d4af78032006c3704427884e38b4077c0ef14f52b8e20e8800959738344fa47bd979e101425280410aaa10c41ce87bc959310142708c4095872f3425f8c4318b52af65968bcc957735547794a9380fe25d46074787954e1e1a548c3f71d411f365e488090d7a21743e64a3b9a6e28ea381c6f30e052a1635589af190d29e66908e1e94d31ae45bc474b82ee06143a54a618ab6289a1aac355178929065e48b9118b928ee6d382c0919f233c48a4a318ece128a516c9431ec11e0e7048782943f2f245cd832c93cf2d1c588420f841e279a4eac23d00562752491ce5312462f22050c24101420afa4f6c88115e9278625f8a591765275e544881086cb24c4598824b0da2023200bc405002e13641b24609872a18247f3413f827e305a4e8cb311e0d26b6555866491e32f3c4d688f093971b84555407580ea10ba4c1cb6f18051c6638c8c6c810b2f3c2528085130526ae79b86748a373c3c28d41ff935607fa491cecb1245269e76588ce932713647f4419f833e067428f461f93663a7a28dc61f0a3525be5988d5692d725ac4b78a289313136c7434431979e0d4c2e08430851708a41454983979e0d4c2e084288a0f360428340f181e204642254533951a1e642998af48a972c542a54979962a150c38e476d94ee1db24b4c9b316c524be3048e36924b170c7b2457b8d4e15ea33ac41d18fe19d2345c68b1a7d248e72d89158d16094211ac171046924464d484a087670d4c1d94111978604c40884905811e2742478ca41179d239e5e385430d6523965988c908443384c70a8dc7044227d22dbc5d30b6e23b246dc2911c7a0ac246cc02b0c61184e7878612917f170460d474580be1d1245dc15502a228b429d444b8896313c22848978582))))) (q (q (q (ReplayFast.packedGroup 6 0x13c377806714aa01545e38053124e007c00c8493019e01d203cc45d175501ae02a801900ce2f1c0328bcf009e1bbc52a8927003e1704035819b04822f3c2e084931d020d244f98aa7012e3b32035c45d175501964ac8055178e2f3c03385c1009e1bbc52a8927003e01e40328c69137e26ec1ab8d2b162a01ac02a8199178d01ae359855280cb01545e38bcf00a61e1c00c404f8032320c029401980ce3c7c00c401f8816359200cc05500a62f145e389590142150c6e08019179e17045e3802100f204f421b401992b201545e3805301422f3c0ce8543124e019c5e48b9b178a01743e682b511ce1704404847f00d61bd437980cb1ab6013c00c801f00ca2f1c0ce8543124e006400f849f0116131423c89bb1a6e163c18d817103da15d43d984ff012a37442118149018101960958065012a103421081ae80d701545e28bc700a602843048bcf124e019c15a85c1056628fc0778019003e030c202806a809f019c5e48b9b101201545e382ed13b6000c01d8ce50b1e26ec46a804f1f4e0bba035cbcf01162f1c2a1819d178a0174740842f069201ac23b84730c8a05943d98dd1098a0c6471c40ef978e067447385430aa501966ad80cb17922e6c1b6812b061602a40328c7906b21d8c0f440a1979e014c2e080ef00aa249c05086b3162a1e4c69540ef81de00741a8854881df2f1402e806708fe2fb4054802b0ced028602a8199178d01e65e78351072d014e0338bcd00aa2f1c498805300f2068c4e982ce80f3019c02983e5179a24044988a511662232c26b805f059e01e43778931166201545e38bcf00ce24bc1318d5709120f444ff894712663844348881101de1b0203cc2650e06043434884a91602251a029c06709ae017c5e68931166224045288055178e2f3c5e28079137a1a34543819f050e04d40298355179101e602a8067179a24044988a511662232c26b805f178e2f3c4ac818d01ee2f145e785c10926102c24c80c904c612242408601131627fc093807901420d2460b85131fc2051c27f40f781ee04320c6c05500ce2f345e4818d178a2f3403389011262294459888cb019201545e38bcf09262f2440485c103320b9c12984cd10fa14a43598770831b04340c68d5b14bd06365e38bcd126224045288b311196135c4b58d65147e0b9c17c410d979a24044988a511662232c26b818d02190b3e0338bcd12622cc41a0418d979a24c43818b311aae29443ce83571a6e1a447088806821b3f6c695896b128d01d65e7808b00ea043200fc01f191d015602a8921031a0b3c1828bc500ba12f40538e38859f01541408bc8831b019c02a82cf137a2f34528891d031a0a1c3078bcf00f62f12143c0291449063602a8bc9005201541678067137a2f3c5e68a51178a24747c88c5f061a0e24205823b12020634143804f14763e7418f84c109950b3e02a88150f122c4c1678aeb0d322a5469087d1143901562eb80550876182c5e784051b2510ee3e18bc880ab2f3c2028bc5061a175c3058067178a015402e85d7179e192c5e284bd088e38e202acbcf080a175c02a8bcf0b82134c3058c1a80ab2f3c20285d70c16175c5e7864b00ce170402a834908762ff202ac5d7179e192c5e28c1500aa2f344988bc91012019c52889010886111c71c830b099a2cc446546d98bea0eea368cf75160e3afa194c33118ce0ca235acfe513411a267ec86888d5b3c6c5e6897d10011a9e4d28ffa8d4b348c4cd46899a463fba32fcf7b1f1d193e7bc89908c873de47c7400b801625922f1c5e312c5187e00589628c3725744b14607a05a268a2fdd02d0c9d17d6816894e852b289414a8a268b9b024435245b790ca2f3a2d9cb731679163e34888968037006c36c4571801a349a2a9c58f178d09fe0cc827e83a7074c5e6454b94b22b0a2a3c88d0e9514fe5428bce8a77203c4c1452d880a16da294c5430a9514764828bce82b3055c0ac44a382aa14ea175c5fb05d50ad62fa82b4842b153410a409b81362f221b8c38d06e10dee40d851c84ef0dec13b44298342128a02dc00d00b50f9e0aa83e6883f26ac384438d877a16ca027cbc50266013c08f41cb871a29ec0e5879910d90a661a88298872f04fc68f405392b21acc029858e86832f3452e81d3179220245cd841e86530ca470e40ef85ea090435682be819f033c1cb8bcf0816124c12085c11b022a9c11c8341069238b4740842913b603ba280c639131d0ece2aa83b289af23945e644cb89961f4c46544cd97922e6c50f8ade895f2f2440489e682fb182c4ea40f38ace0acc51780cb097e05f445c84bf14a203ca0f4c6f51a6e07a2254c6ef14aa1e6c579879d1a6e289223ac9cb1ec110c63448430889312bc7d24263881622fa033c26309a6019a20fc8a518b9098e1318029083d109e52c8ab7179e0eb455c8bca84c7107c033826300c22f342138a59156e20ec5e7442780ce098c5e28bc3155a2f1c131806700c22f3423d841e85d714fc2e684a905d5098e131841f05022f22200c3590a01098e20f8bc9172210040338bc70892249c0d98bc305ce0e7447389810a86109c5e7881504c6229404f8793150e186c20280d31f3a0a743af8081075a223c5a38bcd10a628c43cf426380ce06cc0158bc71786249c17388e71302109c5e7826301a51126305806684c72f1429482630999100603384271786) (q (ReplayFast.packedGroup 6 0x34e00c80cf178e066435d82e703c629ea035c5d30bc20154306860b060a2f24064830b003e28dc48189b5136217e430180cf178e0b9c0cc8a59125a3e4c035880b15161d8c37c832d0d0e381c54e8853161e2d1c19088cd1ba227241538a7a80b704e400c80cf178e0664173839d026a18342fc8603003e01543f1827f0aaa1cec02d80f7088a0bd406680810d762f4421a8467060a07840ef835f069e0de42888bc90a96034c7528dd10a72039c47684b10dda0f4c74686910cf504e600c81350c1a182c00f80cf178e01545e68b3114b2039c37486ed01961a4435d8e0706160c145e4853901922a7451b8e8d161e0d14632880b0ec6214c2f085c311d904d600c80cf178e0b9c6228bc9003e14e424e40f78fc6157a069c4ef1dc1007e00f8926812f137426f8ede803f025c00f80d1019a360200fc019027a025c2c385f90c06034c0678bc703320b8407b8bcf080a2f1c1738199026a329400f84e3027104f604b813d019a03446c0413d8032033c5e38199049d034e5e68b31019e025c09e80d3019a03446c0413d951a2f3c2028bc705ce066430585871aa20e7401e86b30a920bb409cc4e70102121c6c040d38032033c5e38199049d025e09e80970b2a162c00c860d0bf2180c5e78405019e2f1c173819900aa0e743b9803d028e04e409a814d08b632941a4814901961c04698816102ca034c7ce817b01ea172427589de8293006409e86030bf2033c5e3819905ce182c30680970b161dcc5e78405007a051c09a8139029a32941ac845b150e2a742ca80550d7608fc1858305179203245c881490dd21bb40be8bc91f6e1e820becc41015201ac4fd89c510b2308c3db890282930c145e4835908b610140678bc705ce015404f8d31188202a44fd8861168e17245878a3d09d613c40a189de828f00640678bc705ce066402a8bcd14b22cc40a381d301961aec11f830b060a29020a3cbc703321a3421386b30aa5025e09e8c33179e18fc00c8bcf0a5a04f406785810272006473e8097019e37bc5e38b251af20cc42f685dd052211bc1b4813d0c1a3e5430590051fca2f3c22f8f5905ce066402a8bcd0d5a2964598863903a61f147ea839d0ee6145c1c5898f12b6266430383bb0bea1d5c7fe81871b362d1478f8f6c82732f3c2028bc705ce06641ce8773026a051c1708203027229ec1a480f516961c020a3cbcf080a00f45e3819905ce0e742fc8603194a27f408b834914123e74217803502c2398209ac39d179e10145e385610a9a081c359813514f63e742a4857f008628fc1ac897f12bd04f6067813d028e03445e78405178e0b9c0cc85c1107e0d2409c41478032033c5e3814703321664168813d0b0a2f3c2028bc705ce06641ce813906921c040b084291f3a076c07a8a7a82730e745e7840502722f1a0a3cf3b179d04f600c80cf178e066412741399c5a08042a44135873a35d42a4410d8e0217a207bcbcf080a2f1c173819905d20ffc1d1854f1949033e493801901ee08f472a8305019e0154589806505a2183408641278dd20dba086c10d0f0a014a07bc0cf179214e46b680f6821b014c3c58e8c81ef033c5e480550bee13dc6d080f715122ccc63d40f7819e2f2402a85f709ee36841898d831a5622bc3b28b33183a19a43d387e081e72c3473340cf819e249c4cf40ef897a029c02840cf9f16033c305877f00a5033e79d8bce819322d452d83ea818717e42de85ac814326a464a4097867e0aa46f68b251af10256802875680f324c419a406b9792032c6028da50ec631e2033c60d1db901960d981b51a55017660288b680ab00645e280c7061a2c945e38b13124e01543058d2b03520b94272405580322f14063830d09f5014e58989271aa5006602980670032393a029c0650032019c029805500ba0154033801919e101765e6821902b6239c5e38241178a017418a89a9146e249c079405580ca014c033801900aa056c26b805f06a901565e3860909ae017c1aa405380ca256403384d3178a00644d48bc9101201540298bc7033a150c359806b179a159c02e83ef19c238c46908de5097e032c6ad8de902e201e423f863080f30e840e885ff0a0501ae02a8067003233c2029c067173626a40ad805309ee2f3455e84d71d3a29444808e97032a07fc54488d713de27344e7854705dd01560338bc91736006469a806500d62f1c3048bcd12022cc41f78c4d00a901ae0338bc900ca00640ad84f7179a0152032c0670032393c033801900ca320c03540759e662c1c4a281b680d72f3426b893112de017c1aa83870e061bd41c24065978a019c00c806500ba01ac5e48b9b1a6a20244d4892707de33847188357097e292452980cb1ab63484695875f0ec62c3c5a38719095d01ae032806717922e6c00c8d3510122f1449383ef06ae34ac5878b0500d629245298a1b168e0c34215852116fa1eac5ed80a9064a37745578ab315e901ae493801900ce2f2469a83ef06ae34ac5828b0f17362f144d48e930dea31dc597830d003228dc5e284b9019201745e4880900ce14841b680a9027231b442c83031c0a2d1a032c06700322f34498896f00ab0fbc53c4053927224dc69a8d82809f2f14064824c803300642698019151a06aa00fc299178d006600f8055178e05f400c401f80ce013c52a86ef179e249c2e0801f00ca01e40358065179e) (ReplayFast.packedGroup 6 0x1b145e280571a09016e054805a899706ec0dc80d8898f031c0658fdd1789052e4d9814a866335e41988abb178913166028fa889730b8c0d3873d0f4512be59989c2800f27d400344a9824616ca004cb8d001112664518765167e32847b388fd0b1112065468a7715a111e6185824e88ef0eac30f44758be2187a239c2a90be111ae3c988628847117c7b68bd3083e108a231c9a708c5119e2ed8c0a88c72454367860481c7038c151445b979a1e3c3828ee6833b2ccc0ce443b846237ea21bc5e1172218421cecd9b07390efe52983be84c72b1c28f826287e3275c4f6439d87e20e72217cbcd14a21562213c30701b90dbe78d8bcd1d860dba211c2991d7e0fb21e9c9991b360f4a210c93116620ffc63d43d3830e0db41bc85f50775082e7ea845f1eda082c1e94265979208f420285dd04c90ffe5468a87047a02321f6cd9b1eea0fc4662839d873a0fb21fdca8701550fe63b78a2c87db3f5404a43eb89b2105c27c438f9b360252104cbc5014e0824726838e87cb17d428b837887a73dd41e943e3848a091c2af43d3998a025634486b506da02541dd43d18cda2aa21c6c7df07190f2e52b8b28878b2bf457c89390d210ec65e4880d0c390ebe61d8778848309046d440958bea02547f28bb486eb1d046318374851b2c5c0c2828c874722a44088a1c86d30c2c4548ad881cb117c6628bb51eda107c4aa829907f603943538187134202541b4436f935a20020f4c9ad1d7e0e8c0f483a086a3117c1a8436986de0da41dd43a388be14021d0c95b0713366c1c4439783d20e5a1cec3f913420db41dd85f50daa0de21cbcd9b072e0eea034ce3d021a01a21c4c1870d4a0e241bc86d8872f061c1c6c3790be904a60a9815702510aa631e82a90f0502567ff809487133ff42fd43799ffa02521b7d0050c510db6802860686d340142e2435b8c72193a1aacf7d13190d46328898e868b0e342cd43419d96166a19ac9430cc90ba65558f6284cb09945e4410d85d2043210cc809043101ae62b806a865735cc2c7401b8046006a194c8a30e6506660cc8bc68337150c0cd43258f2637d2190c0130ae10c667cc8bc285d30ba433c4315966e1c82189c3530b8215544c480d7086d0b7e16f8e88861f0cbc4f8430396720cbc7aa42ff886a0eca031c06307650be63f88f7285131f943f4828885d30ca406942e191be176a06ec0dd178905e60bc87fd113e1f72167c0c51e850a9e0b5839085333db422f8b44822f0c2c17f81170b410a4e5e488a314ea1e4c12741b5898e06d20bec5a3077a17b41c6859b08de146c20e817d02fd0a461c68e5a850f1e3c753427f9792203c5c882611e05099625e8c9f1d89093e5998f66849b116477f4243861e0ec2120c71508b108fe5e486bd10ba31b210ccb9b0eca228c1ad420b9eda117c5eb4207923e090a101c061105108061f7832f03a5038e0d080e283ff1c6c19541ed9bae1e547a141e988be372a0f3c02b119107964358bb0822b05bc2e1806f022a3ab20f1c54d09fe141408e850d05d907866b8837083330b8c0cc81d480d338f46f683bd1c8a2f1c1b883c504a211ac71e87d504a22a94034415f9eea2bdc75f414d8f122b5a08ac46302da211434b40dd81ba057a01fc3e3007d03a671e85a30676034c1588e511c8a396c5e48bc71c0237bc1d7814d1e3a39e40748f0f1e4a04540f341df8d22351a0edc7990f2613a20e9c69110f5014e3bf8052836b06d416041d19b2a270c26341c989a62f1c4348293023a150c0b785c30462069c1718fd6836b23fc2f541af8ff23af20d1c41d0cea2c5c57b88f704a1067e1858744833b0cbc4e1403f807e0eca0cdcb150f2d06566628d911d8106363c98b0516562baa074ce3d01a639147008bc71bde0ebc0744115822a2aac58b81850f7d05f658b81850fe105ee59f87650af905863ad8996829b39c42358e7107962e7c65e8ec682932ce453e8931028f2c342e5410d81d204344678c3906e104f65e68935178904e654c8a96826b07640f283a4825323f42638b3f0bd5043648a80e881eb199c3eb40e99ca2396c5e482511ea61f52069c5a30cf9033e53b8066813f2184674406796e2203c5c8896880b7199c2d9401f9b362d143218bbf08ea3dd200cc92700b600640678bc705ce066400f830509ca03440668d80803f00640678bc700b6136c26c87010d76078c00f4055813e2d1a00fc019019e2f1c02d801f1792134c0cc82e700aa17dc51b8a8d01a6091c03389031362351a069cbc714f600d46c0406b89ba137c086405b924e04d4306801f00aa28dc63289031366034c00f81350c1a016c51b860b00aa01ac065813906ca240c0678bc703320b9c1ce85f90c0616042e98129008603d40748623027a2c5435981490406081c6e881c909fe0d646598147054d052658a8f5a8253007c09a860d146e182c02a80cf120604a458a8c1e825326d44d8832f1aa5034e2e188ec80d7007c02a81350c1a28dc48189b318ca05240678bc70332007c02a81350c1a28dc481860b027217e430185d3027a2c5403584b11ba23d6a035c019026a183400f860b00b628dc06980430c46015430180cf178e066417085f90ba61aec0358903027a04e458a8bc7006a066461781291eb61ce404081db03c2077c1f6842904160f4a0a4c5c311d9051e1f684d0827b26d44d8832f1aa5))) (q (q (ReplayFast.packedGroup 6 0x6e19f8caf0be238bc1a0846f1eb2117c7b684750bde0ff4391895b1ad2394c4918bd31d7e3dd4072894d04de006c0a040e59eb23f94072409f9be233ba04bcdd70efe2f1c3cc8959124e2ccc584800300fe1774202860b0a3e3f0c2f9406b8e6232f202dcbcd178a296459c80cb1b6e1e5409e4003803238045e48e511082249c0018bcd00b6034c2f888db00aa01ac4068809012e218c52c8ee680d7000c5e6805b00320fec5e4892700aa0f2c7008b3901a617c446d88411ca201ac04b8793114634440c68aeb1b56356c56389d1161e24342f084590ea6071414a8b46812f38045e6855707f6081c7f28fd5018e200478d8f05001625dc4be8bc705ce117c7b68f951cfa11bc73c835512b635ec5e682071faa30642ab8def178e200478d8f051c0235a4129854704a22f4c4d682991b36082c0c382e9134229141b68f7307762eb41f2406b979a2f24457806b10c5016e0018bcd124e2f2400c876500b608cc40784050c1618b202dc05b0f26228c59d8c0b00be17042698405121a36742f08459056e2b5477580a90af5016e0018bcd0032249c02a8b391ada3e2c5438bc7034e0b9c5e48b91018e1d945e6860b09ca244c16a8e271b4616647ae873f00b501ae5e68b39124e2ac452c8ee707623c3202acbcd17922f1402a886314b220347734055979a2ce45e48bc5115e2ac4337815915462fe2001c927179200640018793114620240158b330eca064c59d87dd00be015400c80030f262f244518b3b00be00ac4048c0b022e10143058bc50c5a135c14e82c50732397c461405582ce2fac58c818d1a562b1c6ad8bc7162a2c3c48682e70bc211643a98eeb01522184591800500d6249c064805480d72f1425e8c5904a638e43b582ed057a05ac3d94003924e2f2404b80c7097a01ac04f880f16661d947c58a8717222f1c7d08e7f12f22b1420282e700062f1c06384d51b8232ea001c8290f3213941858da30b423d746e9845d0006165c7d1410392f2121a04fc06b012e12f44938b33022e2c645e3809f151a14cc26d84d912f2036401a8812813f249c58c8bc705ce031c04f830b09ca1e640d081a51a56036458a83491425027e48685d90bc214b400c8e01024a35ec4938b191bde38bc5e38f0517922104728800b1cfa17bc239863d11b611bc1fe876516663f942e084051faa031c22f8f6d1f2a1164054809f0466203419b85a90bf2040c0008a891a9236fc4bc8261158a0b7c1b188fd1dd235ac6dd844b1e3a1fc42878e791d76305c1aa8251084a3d642114103966617046da832f00be34ac0958e83162a04cc6698fa303c62afc0b583630205027e7008d7b1c5e2f244208e51001617bc239863d11b611bc1fe87651832117c7b68f95065a027c77586fb197a1f7c75d82510c260d544ad899906da0eec2fa8379030e366c14c89ad0ede35a47b941259792006459980c7124e13345e382e7024a243429984db09b2139406c80350235049645787651666178422c86bf0e1a1c5438d8db504aa22da08bc405018e2f2417584d509a6182c265852d121a135c6e08399178e337c266812480d72c2c04b84bd018e249c5e4840516661d9453a8dd70f8a172c3cc860b178e244c15a8dc117d208cc122824700d617a418888b906c214f408b40bd818a07b204bcbc9124e2ccc05e8a751bae2c242028cf30f321e545e382cf012d02f65e480190eca2ccc5e288af124e02f47c58539101e2a1c5e38c0b04fe25e420287990f1e1e5400181af0ab61ecc615816b1f3902f65e28bc9003239f47008d7908e618f446d846f108239447828f95080a170426680bd003213345e382e7124e2f2451b85f7120626c40ce832f03a61a4430581a708f102f67ac803d1faa117c0058e7d0bde0ff47b6872312b635e46f78e2f178e3f946b4833104a2146c14c8d9b030e268405e820b06da0fe41dd85f506f23fd47fb851915c2050417c40978c1614241188096817b2f1c173840509aa182c26981a70a86305477882730a5a034401a83990bb22704532855d017a27f2266c5c1080a2f243b28b33124e1df43bf8b130b96267c57c8691121a299c2f084cc8a8f35ec31e8e0114c60a461488c391d750cc61988b671d75027e5e48c59013e338a290c0c70c163cec04782311e69147e11e838301a2303a274cbc514b23cf210ac21519a5138e5e4876505de2c8c2718e0309d22f22268cbc90eb22b5426888af1c050dce55683728a2708c448945118cb61ec2286ca37122113365e488af17a9084678f8bc5018e2f243b284d305d63b4c48684050a5a08cc12382450bb2084426b88b90376337c26643739122031c183823d0baa0bdc0d4837287272dc4357837b072503ee5e28427018e0c1c4338695096632e407d818a888f2a3c223419f9d06067c67144f98f3233fa278c2e7046230d40d28a9089df3c7c5e28bc917361d9435e823f1b462ef2275c5f713861a42274c8af14d1138e5e4885d0eca069c173891305aa08cc12382450c5e3bac55888b9015217845e2891b130911e626985c104e6101426a8a670bc211e477844d789aa3052092c5d9178a12f402b8cd30c820494054845889a3216c1728e26888f17dc7dd44439c823502146cebf051a0fe2108cbcd167e2f243b285e1123a1bdc5288447088608fc5748e911e5e017c71c830b042113362f084470886) (ReplayFast.packedGroup 6 0x366c04a8cc5078602e45dd410382063e547828f571eda39445e48841179e28dc49389031af638c402e8fd50aae37bc7008e2f0c7a35a4148825108e6236c237851b001617bc1fe835b12b602540928fd51b1a2eb428b86a506da0eec2fa83791fca061a092cf7307f23dd46628f811f062efc5058d7f0d4a0db41dd85f506f23f940c341039b362d143218bbf08d23dd44fa8f7307f103760018077179e28dc4938903178a2ccc1188325158e1272003ce01076a167c1fc8f750cbe366c04a8cc50c6e2efc234800712a9024e03b89271792210472880751eda39f40018f57179e3e5400c8e01179a2ce406985f111b611bc1c580dd136226d41818d45065e3f54546849d0c0617e402a84eb183235a46bd809281bb000c7ab80751eda39f400c8e0117922104728807701a617c446d846f0716249c5e78a371f2a38c4481805d178a35ec7ea8c1909e2180c2fc8d6901273c14700800b0bde3c6c5e6880112fa0d6c4ad85571bde38bc148825117a63afc7ba865f1b36025466286371f0211a44aa822110f101de5e48003179e35b44d98e9e80eb000c5e780091e3a2f344d488311cfa28dc7ab8f051f2a00647008077007a249c6708fd51632034c6098903097e29245298bc71bde17c423a8bc51af60b9c2f78c190126231c44483071c6a13943cc88291a5635a41a2846f1cf20ff40be850112b601d40c08b671df6040a03acb0f179e20c47ab8e0100ea0374081409380062f3c51b89a900ee249c4818bc516322f1c1738c1307de2ccc5e48765173613e46958ac7162a2f3c4d48ce113ba024a081c17f17a63afc6e58fe5071103765e78bad12c22ddc2504093985e105203bc60b1ada024c09280770127000c5e789a91ada3a7c5e4407780062f3c5e384d30ed208f430589a9146e249c0498ce10efe2c4c609890300ee2f1418383730baa0bdc25081b70a4a17445bb835909fe383c11a4077978e196c3f3870b020501764938bcf146e283403b8b0b027206244ca400381ba000c02e8beb137a2e3c3c9883b005220545e48753172a20d46f140dd800601744de80dd1052249c7c58a870f1e2f1c38e813d01ca2f145f2890312a2100a09ec0dd00ba3e2c5e382e71052000c5c78bc91e3e1d945e280c71e4213e206ec0dd047a18aa092c383155a032c6988bc481bb000c02e8f8b01ba2f1a081c511178d0176081805d0035040e001805d124e2f245cd88090ea60efc3c981250032000c5e4805d1e8a228c3c98b4f04322fb435e8d8b1666040c4938b9b10121d4c42c8765077e179471482b3157e223c51a8692824b06340d58d2b1ab62c3c64282b28207000c02e8bc70bae182c10840c382ea33d202ec003018601744938bc702de2f1c173807f07fe040c7474117847a1dd464e8533034a259a072cb330f8a0b9c49385c1018e0c1c487886709ca323430185f90f3214cc1a48c17192e05ac0e389c10a1611fa02ec927047a170458c899f19ea182c6ce8a891516358c206840f00ba32fc5e2830705a1030e0018bc91736249c08b80191666249c7828e7d1c022f244208e51001617bc0018f1f1af611cc31e88db08de0ff45e280c718322e6c3b285c11f2a030c17380dd0f8a2c647ea8def1fca3c846b4825309f2151c6958ac704a22c545828b0f01ca2c545998b9b0eca3c147008bd30ede3c747b989011d222eb47d1831d103a2eba072c4bd01ca2f2418a8f1f178a031c5cd8765149227a44f28b470672281c6718fa281cb33847ac80e50a2e38d44fb8ce2822f2f3455e873f022e249c58c860b0421045e5e38117024a1b0c4068c6c824b2f34528842f0dee2ccc493874d0d2226ec4038e10822f3c7c5e280c70c16144a072c6131c02146c0f48351162e06144ad87f1133224641b6828d072d037678f8bc5018e182c28940c3924e000c78f8bc5178e045c58c405d94aa017205cc7990a5102760698e0107be0a4204bce5117923c141fc8ebf0e563dca049cdd70f1e1e545088d37018e032c6978bc4807b2ccc3e2400994a2247451b89a9145d000e00c80090006025c00d8beb00c200f45e2809d034e2f3434685e505ce0c1c7da8b3f123a2054015807f07fe3e2c3c9897b01ba030c18d84a30ec205c41ed84870f66227426184070aea161405c84e1005e024c4a38fc881bb247403f82f30ca6010c4ab899d1ebe0e947e482bf06ba1022061cbcd1f6a2cfc48e85dd0ab629843588947095102767c58bc6807b2f3459f891d0dde19bc12f858d11a635740ac89490a81006e11e883b1e160232004c00900062f14063830700362f3401e8eb307f500f603f8e8f107600442ab8c8d178d006e0048003178a0c1c063807f01ba12f443a8e8f097a029c11e85dd080a099431d809d06c60ffc6d84009800620ec49383ff10f61c743c780e5080a025c2e08003107600641ff887b0f1e249c6458e8d007a2c645e382e70e3a2c3c58a87991bde2a742ee823d1cfa3f5403f8f051f2a38045a689f501860fec2ad8f1d120628d44a38f3300362ccc004871d162a2f1c64585c1101e2e445a38fa11c3202a435f863b1a8e12fc0008db70d0238fc2ce82a71591006e00d8d79018e094c13240c3880a170401e8bc705ce177411e807f16a2185c13680c30022034401a84870c06323453d8cd709ce0bec176821d194903965e68bf1069a23f44a38c051259)) (q (ReplayFast.packedGroup 6 0xe600b87010aaa010417384a51a3610f407b852b1a9200e417f409982ca35b400c80990bee249c51b8903136206740ef4099800602645e2408d818e101411e8be3060e023426c8c8c82cb35b4077415f81ae0f8a077c9271631025e06380ee8127024c6b6803c8127024c5e48003012e2f1c3f182e70aaa0fd40e68ccb1a92020c0c5415986b216ea04bcd6d012d040e2ee823d04da105c081405d9eea3f541ad865f12b60e3a028cbc90bba08f418380a7193e12f409c827500a2106402e41038e02040a077c30701dd050649884c6827f08f450882d3193a2b1c78b413d978a2f242ee823d084e111403a406b88c601ac1b840b988321c1a049c0191ada02e45e78093018a02546b680b9179e024c2fb870f0f2a26545854139818e0c1c34a8c8c81272f1405c8093178e0b9c6b680030fc615540e68ccb07ee1e642af849717990496230822081732f3c05c85f7003222bc0498bc7000615543f182e71ada2ccc06f83eb0e02073466587991a9211142758095010608dc1d7818b015220e40fe4103847a1774340841904d903e600c8b33115e031c06b83e3088a2844120826c81bf2f344318a5908b503762868bce8173024c5e2809900050276222834f06be03f43e084510b2204fa04ccbc705ce07341fb83f51a9101de7ca85011b9601da04bc9271631025659985f709d61de2049cd6d00a501f67ba8f57179e3e541ad865f12b6366c1ce8187198a26847c08f83177e0db4505838d0775019e7b68f571f2a107c5e9835b00ce01de4ad83d280cf3db47ab8bcf168a190c0af875080bb03f47d5404b9792182c00c82e7034e138c6c48ef0801710a40b2876703ae1fac3ee40038016012c5f5800b00ba0184005804b00062f3c4d98a37179a00a41d2405d8032002c5e488a3009620543c98c0a8097012c033823d0032002c6b68793124e000c5e78a371632059c6ad8d2b15122a2c5e38a8d1c620acc0738b15025a0b9c6b189b5083612fc03b82cd0586177403a8db300fa23b445485410cd217440218953090629ec5a1876b03ba2c82025c067047a002c0158d6d00062f3c00c8bcd0bba249c7ef8bc507aa291c51b8d5b00ba35847e4804a80cf2f246b6800b114620243c9892700062f3c0b38d5b1c62221c6b18231106e1ef202ec927148e34444b78a891e4d002e0058003179e01744938067136615bc6fb8bc5060e2c645e382e709ca1e64414406780ba002c0018bcf00ce358c4d889b5065e15b443d4075978a031c03a40778bba08f413685f90c060cbc5998b1903a62b1c5e3819d11da2f142da80c7060e029c25e8cd9091a191c01783b9079a085203ac2b91789019e02e8927001601d42ee823d00062f3c51b83c71826240c25f8bc51a960c1c0538067178a029c18384651826177411e855716722f1c173839f09ca06840d285331c8611142e887c1005e113c1b183cf18222bb406f4067979a1a5458c8bc705ce323427282f508320c843cc802f01f22ccc1e2816b162a085c0258765041101760058003179e182c02e80930032000c5e78075001601742ee823d09a6182c23e87c9146e0c9c03b8003179e01d4005805d0c16019c0058003179e24740a58eb31789019e5e680fb088e019a03bc077179a03ec312814b1c160e4c37481270d5622dc38b86ff0e2639ec643843f14b624fc49e828909061a3c577809905dd024e5e3856f070501de30585dd047a28dc48e84c7029628bc5e284bf060e175402584b30376111202ec4d3047a177430587c9146e09b420b8419197e0b441838bc5124e240a00fc19f1789002e5e48003179e002c4d98e9e801701dc49380dd00ee002c01e8fd48017006470080031cfa01d403b809300ba358c5e789b513620cbc04a8def124e3c145e488411ca2002c2f78f6d1eae3e5411885c302de3f945998d471a5613ac3198d99158e325c5d78bc51af617642fc811d183212f431e84731c5e236c23783fd003e380400585ef07fa2f140638c191af626d44d8832f124e34ac5878b0516661d947ca83cb0e9a35a40bc818f013a1c8c671825113ea146c05c401f9e3a39e400f813d012e09446b48290812f3db47ab8bcf0a362f4c04b835b1fee0e7428c810281bb2c645e340b99ee62d141fc83ec812f3d5c28d813906b60e8204ac9271631017600c8e0100062f3c51b8077124e240c6bd8f951eae01d45e480931c6201747ea8f051cfa2104728800b0bde11cc31e88db08de0ff405c8f1d1cf22c646f78e2f01ba17e43018bc518323db400f8095179e28dc49389031af639446b4809c812b09440d18bd306b604944ad8d9b1faa025451b8927120635ec7288bc91eda3c147ca8e0117a6050451b8927120635ec7008d69012d05067ba8cc50c6e3e0423486d312aa0884583894d1ad23dca09ece791eae04e41288ebb1c2635541098b2682733d5c28d8bd3024b3d5c5e78b450c861b44369401f9cfa05dc0c0831f16ce192475d825103462f4c1ad895b003e1a941b683bb0bea0de47f281868207342c0ca40b981ba17e43018e7d0032000c03b82e700ea38045e78a37124e240c6bd85571bde38bc7828bc91082394400585ef08e618f446d846f07fa2f1460c8e3100ba3f547b68f571f2a35a414882510a360d6c4ad816f02063804239863d11b611bc28d8def167239445e4831f16ce3dcc1fc8f750cbe) (ReplayFast.packedGroup 6 0x2e4c11f86f0802f2f345e28adb007e19bc511857680232f1433784e9142a07c2001c0030022002c3c98a871666005c0158037050214e45e38bcf0d422fac2528bc700820b9c0d380b1007100de005801117d62f2400b80610015005e008800b0f262f3412580170032002c3c98b33179a24c407680c70022092c5438bc9060e00dc4d98d0f044628cc01480a7074a2ab42f08b87171a09c451c8bc70bfa023201bcbcf1792002c3c98011179a20ec1254017800600440058281178e010465b400b924e000c0268011150e005c4d98e9f1792002c3f180370006002c3f18011002e26cc74f8bc9047a2dc402682e716662a1c5ec805b10362bd46a3879900021c0416d8307178a016201bc04b0156050401b404b979a04f46fb40378c160e0a005c011002e26cc74f8bc9047a000c026855500820b9c00c8b33150e1dfc63d860b034e2ab41c182d1178a0334068830b006e002c2af40178096000c026855500820b9c0088a87179e12942e0835313123e2c00b800300223e2c02b8bcd157a15944a54017802e10145e68085015612442698dff00c61c42026c011178e3e2a025c92700222a1c025871d1615012e0388055178e01340088a870006182c0d38fc3009601545e380030c1601341c180cd01a203da025cbc9101e370c0678b91059e09846d68bcf09a21e5413b804a80e301545e38011050e2dbc54389bd114e3464119881b1792368402d871d1615016e3058aad12262f140658d9680ab013400c8011050e2dbc5998a870efe03cc3a78b0d028e182c1338939126e08c44e3881b059e027c6738bc90bc203ec1ba837b0c562f3c093881901521f9c3318dcd0d35013600c8011050e2a1c5e6893102922f1c173804d0156182c0d3805500222a1c5e6804d015605245e38aad179202f202ac055047a0e0c16c830b00b501360088bcd02922f1c1738b6f150e26f41b588a71a3235bc5e2823317922a0c0264059802226cc6fb4057802e2f3a026c4970a761e64696403f9c422f1201cc8c106fe01640854037979a29646618625195a1312013c417068e0cf200dc60b1cb20fdc65f40118022013400d8003002201340138037007e2f1c00c846b179a1f8c01c401b9792006a01fc7c301022f24179807f1d1d00de00180110056009c02684a5003200dc3e1823100e22f2201bcbc705ce01040d380b10e2220ec59987d90f2622a45e48d33185a0bbc78c8d1b000a08aa013c027009a2f140b28011018e000c02684a5179200fc03a8bc705ce010406b8b6104a610f402b803706260d4c2e08d810aaa10c202bce69161500fe01f860b080a135a01fc05712e9009e5e28bcd0022013401f802707fe0b1a01fc04d080a004400180190f262cfc4988619018e12945e4803f003200445e488a30f2629c402f804d000625d4290403f807e125c7ed8ac700ea0a3c3d28b95178e3d247f04027809a037c202860b018e000c11e85dd1526303c01382e5117902363ee87db10fe017c4f080e681031bbc5998a9b074624dc1f8404d80221e4c040804d16662a34439408189a601360088003009a02045e382e70fc6073411e82cd1e2d022e2ee80a7091a09c43a240818022175c026860b104d01360088bc9009a2f1c6b680759146202450e86f30dea13dc1c2404d803200446b6804d178a2f2440486ef196a2f3c3c98b33012a13ac41e8c3a809b00640088d6d009a35b401b8bce809b2f240628bcf16fe1e4c404829314ea2ccc7348b971716059c64582cb1eaa3c540968907037e10ac3d78c87052e189a005c1a1001500fe59c87931792228c3b2803f0fb900de00c80110f262f24451880900061d9459987dd006e00fc5e6804d1a6a0c544428b11078a356c573885910be0a9425682b2809b035c3f180190f262f244518b3b00be1554063804105ce12f407b80a30102013416682c3013a24a4097404d81ae03dc04080a30fc611140af84bd00321e4c5e488a31676017c59987650fba0104173880901f209b471c85e1057a3bac77a403f8f262f244048fdb12620f2c12b8b350856039c152888f149619cc5a388e0806f2ccc3c988a31012287427b81750f521bcc13340119ada004459987c48023000c6b6809901262f240088037178e03ba01bc03701ca2f1452a8b33124e17041a985551312010417384a516323384045804d00ea033406580d1059214ac6b285071dc200fc7f040758aaa0d4c21e852b07660f7421a8a650a66373a026c179022d00de1b58bc501c900466b68093013201d45e48003166601fc2ee84051d1e0ffc0088b4d009a0e0401b84a505ce15540d283b3124e15e476a404d978e2c4c30a401180fe3a3c068801107fe2f345f88a590cde02347e6807911fa2f1c3c7845b0f5a3234185804c80eb2f2411e85dd080a01d45e68bc5011b02342108bc681bf091c19b4099800600646b68107012602640be8bc70236060406f80d1019a03da035c25103c201aa06fc8af179a2a8c06f418182fa2f1c00186d7012501ae03582508237010417380c7023613943cc8b0b19b5041e001809302fa2f1c0838bc482ff2f3459c872d18e606f20becd6d01e60262045c08b15ba3a020bcc0cd01a2332200bcbc70aaa010417387e30b820d4c2528405002e02146a4852b14f6335c031416b9626151204cc0991256000a0b2cbc5080a08f45f184271d1d)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7202acbc3082608c4306809909a63be402a8eab178e3e2a02ac0991f2e104c306823109a63be40498bc91042038457885c30f26015204cc5c3082608c4070860d1b32284443d40958b8618341188d99142221ea049c5c3082608c43068e9509da089c0e18d99124e2fac5998ee50af22fba046c043022102163be83a6810329dc5998da1028d01fe4d98df680f7000c5e140759786000c04785cf05ca08c466a4071845a340415f406b85ca2f1c6a481cc80c72f345e284bd0696338c176405b807608140cc4059826e127c0894057978a30643e38d7b000601a2026cdef00d62f1a025c5c302e500fe04784050b8e1fda01cc0b5017500de5e784930a3900c65e3803b043e29ea00bcbd3002d007e761801e805f14140ac8502803f26b473b8334803300a464040179ca22f2475f8a2d162e061417c40118a02372c4ad8d9b1332061c1b683790bea0eea001c0030c1a000c2098037179e00c400c802f0f26004401f82e7000603545998927146e00e41be84b500962f244048b3b169e1d9429c80c300be1f7400b8a21136a10ac00f8037179e005c4d889b5003200bc3c98b330062000c008804b17921d943ee80c30a7212d401f80d50f2213ac0e9832b03360e540d384d319be14dc0b88c310ac61ecc10d848e803f2f1400f8c5300ae01342f084590ea63bac3648b230ed61b2c4718bff07522ea4402404d98aa03542d38e23163e0adc1628e6f082223e408f84f3020224a200bc037179e00640018011005e1e4c01c804b179214e40188b4f101212d4599803f01aa01345e28c5300ae174402c8017065901665e78bc90a721d9425a8a371e9615a42d082ef06c60d844718457082a09347808573140d015e5e2879317922cec02f8765096a015412382b708ae360471c83610b6210e42d0405597923c046cc824e809b1e4c5e48b3b124e2ccc06486ef053a13ac3bb8e93111e37cc3898fce8097080c4214039806e2f3c51b8031003200bc3c989a9007200dc5e7802f000631d4421403997923d145f68b4f0d7a2b4a01bc02f0f26004400189271666170466e8395163e2fdc56385a8806300bc008803f05ce000c45188a917922f1410681a1027a00c45e789a90006004401f802f11522f1462988a317920b9c10681a1094e249c3c9887f155a08f409e80311666355c5e785331e8e22ac6958b0511362c3c3d5853f1bfa195443b8a370892198406e4031921e261a017c2310006035401f82e705ae0c2c0188bc9082600bc780876518f202a411b402f800600c45e480190022104c49380d5142200fc48982e705ae0c2c01780371e021d9463c80a916661f7459d805f179e14e451b8edd034a327425a8681047236041b0841111f2357c225835909e613d42e881dd1a8213ac00f812b0ed6040435b8d2a806f00c45e4800301aa00fc17382d706163b740d28c9d00322844008899301b22ccc5d38f010eca110c5e240318006035401f8c9d122628440818828805f006400180d5007e284417382d7061600bc0188bcf1792104c4d48a37166614e42778877169e1d943ee8d41049a36644f189eb0ba2083c3414031979200c44078c0a805f000c06a803f193a244c017810280632f24194827b151a2ccc2778bb6805f035411e8a11105100460018413000603545e68931003200443c98b3901da12dc0188037063e38940178bc91012228c00b8ad4806f0064008879300062f344988b3901da00fc1738037041a2f244518039158e202460588b0802f178400b402f814e1774183802e807335b4001801100321e4c5e68931167203b401f82e7006e08345e488a31012302a01bc011179a24c400c8793167200fc0d382c50a66205c01b801100322f3401f81a7058e000c06a8931167214cc16281a5034200c43c980ed096e01ec05385dd1bbe3034238812306c62d745a984411822130201bcbc9114600dc00c80110f262f244518c0a806f357c1368ed30ba217845e78d111fb61d4c5a7896f146e04b45ca8833170900c600880190f26000c5e68931167203b401f80311e8a2ab401b4031979a294400880190f26000c4988b3901da00fc1738039041a2f240bf803117d900e65e68a51002200643c98931167203b401f81a1034a0b1429988170096000c03d84710071012e5e48fbf02fe08fc47a403792621e4c59c8263179e3f6c70f4011800600443cc884a8023000c20982310021005e18f87270492017c0548ba2802300640088bc9179a000c00b803f065222c45468bc916723bfc2f0856b16763d9c47e83d0802f000c06a804b007e0b9c3cc801117920b543c78795179a2ce42ad803707f6000c06a804b007e0b9c0268017096e1e643bf839b14d6196424d8bcf0a8608ec4158b710dbe0cba025c04b04962f32025c017076e00fa00bc003179a00445e480190096015c3ca801700a9015e0258019179a00445e2866f179222bc4078b3912622d5c5728e6280ab2f144578aa3066501362d280e2809700fc755800280232f3459c803f05ce000c06a8383126204fc00180d5179a00fc11e893100320e7c5e2836914220e0c5e68b391b9214cc57a8feb16a6004201bc80f0fde00da008cbc5179e2f344d98a59179a19bc59c89310022398a01fcbc7124e3e2c4cf849c802f2f3459c8bc508da005a01bc80f006d00e65e6891f17722f3c51b88f0806f) (ReplayFast.packedGroup 6 0x1aa01fcbc707ea01aa010cb391a8a0cbc5468ca30229001e0018e3d18520eac05e809f006e003449880d305623e541188477175a2d9c36988a11bde2f1c70a8e131e0a200400489771eda00840b783c10b8610ec7ab876b154a001c78d897d007e05540ab89b5016a0f246b48f7f1af639f4026846f0e122f4c75f8f75198a0fec02e403f91422f1c00180bd001a170c0b7843b13ea010c4d88526800f22845e38003017a00342e1816f087627d402f8003013e22845e382e3046202f4006802117022eb42e1816f087627d400280991c2a384c3b58aa50e620f047ab804b1faa00dc0048f6d1c7a30a41d5893101a60ac423b8f0512ee28dc0a08f9516ce1b4c6f78155029e055c4da8135016a3c9c01f8d691efe2f146bd8e7d0382014409c804d08de394463686350a362e44391895b000d017e02189b10a4d010e59c89311a8a0cbc1878a8d015a325a010c037146e2ce449883e1092e05145408795025a02c44b88042801b000c05e88a100422f340e480590c162f1c0d38013001a00dc4988fdf07ee2f12010c23100c222845e380210c1612e4185805f010600dc30588a1178e0b8c0d3809d004202f47184083978a22845e38aad17921d941db80370006072405e82e316ce2eb46c68a3711d234742f28a270d521d4c77586cd137232f417780a904ba04c450280c080bf22845e38e151c261fec3fa80bd0042000c0e480370c16069c171805f013a020c45b405f978a370402f4083949a296c5ba405f87ee1bf47914021817a182c030809f11422f1c00189b31352326c4da89b11ac6072402f85dd17921d9404685dd17921d94450800303922f1c25c830b00c2069c05e8dc71c2a384c57f8bad1b1a0084002876b1dd602ac2df8d5f09ba137c0418edf013235cc06182f31b1e2f12055c4b90616177477581fb06be2f242dc800305c602ac6138461089602a442689b903e609740418ed10e5223a2046c7f1159e226202fc8a1000607242dc8bc709720c2c0d38dc71c2a384c57f8d550c4216ac54684dd09be16fc76f80ab019629bc5e484990eca0234010835f01fa1dac6a180a91dd60f64426888300be0484112408d91422f1c4fa87f11c762b3c68a4083834e000c26e84df0b063b7c6c28d7301060bcc6cf4061817a178403082310c1602344db826c811b02f401b8a37019e031405e8061146e385470987fb0fea22845e3800303920324474860b0bc20b8c5b38bad018e37044fc8657148607d465e808d161609f2067cbc5124e240a065ce151c262bfc4508bc71b8e02ac6aa8d8d06121c940928b02819300dc30582310bc2069c17185d10b5a16bc6b184df0196027445b82ad0191032e5e28dc1088903265268b7480c3018405e80d50add01865c88bc900c2183c064406197222f244508bc7034e0b8c3268b9100c22f22064c0bd136622845e381a700c23b3c6fb8bc4818b22845e381a705c6073205ec0bd1785030e5e48765115e1ae442640bd979e000c4508bc704620f0205dc1190a3902d652c8c0501cd01965e182e51626249c2eb8a371a5601943c58785025a3a346098bc5061a1392058ca37123a28ba055c4b10975027e5e088a1178d00fe6aa8d8d124e38c45138bcf147e00fa00ac1a90ef60b4a006c00d002a356204ec0cb0dde0b4a02ccbc3008635b45e6814900862f1c04e8003076e027c0b182310c162f3402c80350dfa31845664059978e000c1db823105ca0974047860b018e0b741888aad034e293c7cb80591792228c5e381a70462182c2028b3f0eca120421b849911021d4c7ae82a101ea073a04fc043013a3e5c5e38aad17920edc0d38bcd006e2f3c04f8f6902e2283c59f8589117604ec0a78f26813f2f3c5e383b7179a00dc087409d97860b94118809d179a2f1452c80430c1608ec05581b3013e2f245c880b5016202f433585db017502c6021860b178608c40558bcd013e2f2404e8a77172202c4598875c817714540828b1c816b0c2c45282d0815702740218bc304622f143058bcd0cde2cfc05a80ab0176030c0b08f6e81872f34021860b178608c41728bc50cde02d405580bd01620bbc5e28bcd167e060c78640bd978a296472e81eb01960b4a05dc149179902d65e68043013a069c0a48bc681632f145e6817702ba2cfc78640ab861622a416840a381961bbc654409f85ca079c5a0409d9ada010e5858bcd126229d438e4041808601043aa40958f32125a023c42d008e35f46584037978600dc20980d5012901562098bc30006015463580d50462183450884fb0616212c5e285c3013a027c5d280a3122e01cc1348001179212bc23340a3978e00dc599892701d5027e5e185c3006e08c442584d900e62ccc5e3892701d502765e185c30462183442588b109b201cc5e38927133d01ce0018c011a9100de5e1800304620b9406a809d179e102c2e3849304ba023c61f84c9006e01cc3c6409d813a2f345e18055178a1834269809f0386127405181a71f162f1a051c67f1792212c599879303a1027e2698395032e31aa04ec413178608c4269860d1df2027c04e8055178a070c5e481290cde2f2433f817b10c62f1c5378eaa813f2f0c0018c6b0c1a027c5e1860d0e922f2463584d30eda127204fc1c909a611ec24e409d9786035402a8bc50c1a0c2c45484fa81330a140f28bc8812709e45ee82ef0eb6)) (q (ReplayFast.packedGroup 6 0x2f34114893b00262ccc0078f8d0d09003e5e6805d179e003c7188485091608e40528236802720bc298805e801f08a4009800f012a20bc37e805e812b24ec11485c309b63cb47188167090a12246cc405f8a6a106a02ecbcd0046171c047805f00ba0474219405d80ba1e4c493805b0b8e08a404a8a8d175e34aa04acb7b07822f1a049caf919462b1c76b404d809a2be202fc493147e249c159805f145102364988a51070e242c6b28bcf147e171c0478016810f016c17282291249005603d8b0b0029021609c8bc28107054c0a7819c81030b945e8407f81aa050203ec003087501de1728486803f007c1b7407598d62f0a038c003122d01ae0018e3d0b460cea034c2b102120c02033ce0107be01a2001c0031785001e003807680c3001c03e405d800e0a2a02cc0070b5501560038d6c808f001c721403f800e25ca01ac00711dd00ce6b5809b0dc100ae5e3811d1425002e18286ba800f2a1c02d800700162f0c5e7823107820c5c5e34019978e00ec60f4015978e012c2e18b15183e00d46c088fb175e0c6468b4007924e2f0c00a8bc5018e016c17280370462170c0038019006600ac58a8b0b16262f1c0b787990eea10ec2ce83908067002c543871c800f26cc01b83c7097e249c6f38bc3002a2f1406382e5046200640158191006600ac543805b0b862f0c0b789410f321b8c7678e59054613943c78c7d03362f242ca8007061606d43b28d3880671dfc5e3402b80162a1c43d4029964a2f1a013cbc305ca008200ac9b3002a01546fb402197861e643bf81cc803700845e3401597d6002e00a8bc500162f3c01b89270295002e5e18029001601ec2e38015178a01745e480270c16023c0198bcd0ace01d40d982e5080a00dc118802b1b5e361c50c824302e20bf4023803f07ce016400d8941178d006e5e48821114a0ddc377869f172201844e386bf1456214452d8a4d10e20a8400d888a80c324247c987130f9e1f2a02cc027005610141728075011e00a42e385b6807f171c014808f004e01d400a8bc50dde0b94202802b008e00dc01f4047947e16da01fc69f06ae249c34e403380f6023c01485c7002a2f14013803305ca0eb42028b5f046233540158046806700545e286ef004d00a600a8bc5004e002c03d8bc304620f045e3815b179a00dc7de4027802a2f14005807b0c1608c45e182e51952034406680290066009c52c8fc7179900ce005807b178600a420282310b8e182c65480d1019a00545e280a3011e0b947e38071179a0d241d689d88053002c02a8bcf0c1608c45e18ca90add009e4d9860b001608c45e18015178a015405189271449006e19189fc802f02ec216401580163e5c5e1400b802e00545e18055001607247c540178f2601745e488a31042302a00acbc3006e00545e3823100ba2f243058017002a2f1c118805b0781005e5e78893122615ba00ac05d004e2f3c00b8bc51786000c17285c7011e005406880cd0035005602e8bc9004e2f3c00b8bc50cfe22bc53b87651786000c6d7817105ca171c04782311b0a1d1c5c8860b002a198c014886f18e209e456088f305821df2014cbc9115e29dc5c88c9901862d540198092803719fc5e487470efa0b040008070802f009c5e7803f00ba2f245e180030b8e023c1188d8505ca00dc3a380c7010e016400d84bd179e171c0478cd5080a2f245c8882100521d4c68185b7053e28fc34f8061002e07fc33f8f928037006c1a4874280c333545e78405095603c4176403f80ba2f243a3803f178601745e487650e8e182c0638af11a72020201fcbc50cfe0212013c06100ba2f2402a89b30e8e28dc4748b1b1786009c3c0803f00ba2f245b68a77172220944b4403f8d460b04000801b12062f12013c06105ca29dc118805d17921d1c5c8860b09a62ccc3bf8e8b0bd60d8c013801b007e2f144278bc9178a22bc172876500b608c45b689b3172207ec03380c3180a21bc0f988df04ba2342033cbc9178a22bc172876504622db45c88eeb018607ec35c81f310de07dc12e865d156a19a4170406180ba224c5e4405f897e30da02ec60b00ba2f145e1805f1d2a07e40dd8417045d0176269805c80bf033405c405d806e182c2f9807f179d016e0018bc28087173442a4017802e2f1201fc7b505a206e438040178266341a008ce011c5e043400b400d80b62f1a003cced08a6333c07f84fc800b2f0c006803d001a249c118800311422f1c171816f1282170c04489f5166600143cc80730686325a002cfe5001a2ccc00188a1178e0b8c1188b81175a250404489f5000a026470a8e130ed62a946c68e3507823d5c2e1816f16ce001c5e68d55007e364401b8927017a28dc7828f1d185238f41d584770da600441ac811d00a21e4c3ca878f1cfa3a3409685ef178a35ec609897d05520ac402140119666170c7ea8037124e3e5411880031c7a0eac23b8c970f261e543c78e7d1d1a17bc5e28d7b12fa0c9476782a91ca20ac457d846f04a2107c5e98ebf00222a1c2ce8ec880a334ac026cac7175d010e55282e3046225040488fd5006e38f43c987950f1e1ee43dd81db1cfa04b4728846f11ba2bec24a81ef04a2164c033403f800622845e38021001a00f2010c04b007d001e00688a1178e0b8c003802105ea00fc04a81cc8043001c00689310462000c4508bc705c6363401080010096) (ReplayFast.packedGroup 5 0x170c1728b3300e6323402480310616148c3ee87950d2100860028b330efe2c4c1e2401f92760bb459988a30f261d945e1801f01de2f1c0b7803b0396087c10287dc803f0b945e1401180062f0c172800516660084047801b078a2c4a002c05b007a2f0c00480051faa004400d805280233f9401b823117860b9471e8017136a3db40a782f502aa3c745e68f05124e28dc0438e7d00a63a346098bc71bde35a45e28d7b00d60f041de8c190d8e02147ab8069001b00440748060800b001400b89af17361d945e1805b05ca08c40798bc717860f044a0889901222a8454f84ce800b005c0028bc50dd200dc0504005804e3c145e18c19001a38047ea8017135e2e6c418815702aa002478e8bcd00b638f47f285c3075600141188037010e3b640698e7d1af60ac4011846f1cf203bc1e38e31178e37bc25f81d91ad20d9c038816f0782019c3b7801f00fa3d5c51680071c6a1f7c4448d4e804f2f0c02d801b004e2ccc0b5400d801a005c4d7815702aa010c006802880872f1476c40299786021c02f8028801b01ec3618017135e2e6c0048bcd0eca2f0c03a88a3103e177c42b8229050a003402786f300b9003637382e50085002602982071786005c03f80370462001402d8e3d1bde0cfc19d861b178e0bc44988fd5003601c41e08f051fca3d5c0048f6d1ad20ef41588977001a1e643c787950f2613947468e7d04d62f146bd8f7f00ae11bc7288c190a5e18d428d8ec71c0201847bb83f8801b170c5e3816f00fa2f0c11889311666024c57c800d0029024e498805b1666218c57c8ca3158e2c54022cbc71426170c0b78505023a2f145e182f10462031c03e831907220bb423f8045023e0aec01f408f96663bda041c083124e005c0e9878f1d19010600b8bc30efe1e640ea8040811b005c01b8927146e240c4d889b5065e02340a881d2811b005c01b8927146e240c0018bc717863a34179804b1b021a140418bc8810f005c37989b51c61017e032801680bb003c0434041924e010202cc7930aa1013659885e680572f24729868a802f005c0778bc680470424034880112f9005e5e18bcf00b608c41e0400f801e008c00b802b09a61a140e18e30802f2f3c2e38017011a17747da8549080a113200bcbcf011e171c2058493002d00ae007879312620abc12b8b150027170c59c8ac70aae00ac026400f924e003c02e8bcf0452004c4db85dd0b860162009c0371c61003e02e8bcf0026003c59985d7015e170c08e879300a1003e02e8bcf001e2ccc0098e9307ae017c3c98ea880bf05345e34013979a008c4da89b7136226a41ab85dd06be0d9475c8ccf1666024a007c05d179e))) (q (q (ReplayFast.packedGroup 4 0x8a454685c3000a177401a400580022f242e18a8915161bac54680171e5a38c2000c23100b600340298bc702de170c5e182f100de249c01e8001000a0024599803700222a34544832f00a20f1464b801f00722c540408391010601cc15d82c9017e018a008cbc30b862f1c67b809102de0bc4037804b002e28dc493887b0336351c3cc804900ee23ec4d880b305da360408e802e801b249c2e18bc3007e2a3426d84d9133e059c3388073178d0006006800100222f1c0b48bc305e22ccc2e1805b0072096c12c80b7002a36040168024802b2ebc00a8017146e2f1c49d8bc306b2050c53d879915d5005660b80411ded00460068001127600440028b330efe1cd42bc8a8d0d22170c0b68b13002e2f0c02d8a370f0200e4200400d9786022400682f100b62502006c023178d000649d8b33000200343c985c300462f1c0b7801e801b008400b8011006e28dc0018e3d178639f4000801d0dc224ec782800500123c745e68b33178e37bc19f833b0bc617bc4be85c302de012c1e08fe51eae1f147ea801f0f1e1e541978cc7040238445e28d7b1ad23db4042801518320032011c93b1631007e028811d192d000649d82ed003e00845e38037000a1d945998bc30b8602040b78083178a008c00080db065e325a011cbc3018e2f1c001804b02de) (ReplayFast.packedGroup 3 0x2c73c841d000e3afc5e980d30055002e0018bc31e0a03bc00d4009978600045e48b33002e002c0008bc90f2600241638fdb0ada3582005c00305ca00dc18380c709ca24c43cc807913e2125c5638a8b15122c5434287ad008a155a004c79300022f245998931158e08a42e185dd006900160008bc900f608a45e18005179a002c3c98ea3009a016448f8bc7162a170c004400b800a2f340008bc90452005c5e182e5060a01fc00584e512622f1c0d681b11982170c023400580f600045e480171786001403a8065124e28dc5e3804b001603446098d810d09002600c801300d900160008bc91786320c0d580011792)) (q (ReplayFast.packedGroup 2 0x232000c00117920c1c11880030f2600245e68b331786177405380970db6003c377887f0115000e0048f1d179a00040028e0105562f245e18e7d00060b941188037060e38f4433806b0bf2180c14d846f07e639ac2ee80a7050612f404b83e9193e00cc36d8dbd08aa3d5c0038b330f89001e7ea8e351fca) (ReplayFast.packedGroup 0 0xaa00045e2800501de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008002000000080001000000000080060008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008002000000080001000000000080060008000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008002000000080001000000000080060008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 102, 115, 156, 175, 205, 219, 231, 235, 250] 0x400088008002000000080001000000000080060008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
