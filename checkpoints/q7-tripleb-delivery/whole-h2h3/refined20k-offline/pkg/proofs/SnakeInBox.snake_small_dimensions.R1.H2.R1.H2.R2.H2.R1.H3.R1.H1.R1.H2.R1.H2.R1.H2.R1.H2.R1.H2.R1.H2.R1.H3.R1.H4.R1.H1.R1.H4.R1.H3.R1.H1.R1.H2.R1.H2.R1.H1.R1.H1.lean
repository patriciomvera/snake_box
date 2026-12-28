import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2f45d89b)) (.fork (leaf 0xba16c2a84d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23344684d)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2744a81d) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3a4738a7)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c434851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5602c)) (.fork (leaf 0x16629c51883) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d439835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2c45788f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742a84d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4780f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c234466851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844e899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235464859)) (.fork (leaf 0x104177) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a453889) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x14622c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842c851) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1941a825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19e3346588b)) (.fork (leaf 0xee1a433847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20230440841)) (.fork (leaf 0x1622bc48831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2744a893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc53897) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c63867)) (.fork (leaf 0x14224446889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61d439863) (leaf 0x12c828))) (.fork (.fork (leaf 0xda17426845) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744d81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10a16f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b875) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1541a815)) (.fork (leaf 0x1722c454889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10d1df)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619c32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da39471865)) (.fork (leaf 0x19e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0xd619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2744681d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61dc3a873) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd219c32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10e1f5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1922a444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45b899) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d239452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c31827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762744d81b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x10218428821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a23346288d)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x102151) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c634c61883)) (.fork (leaf 0xd619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa25449815) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1161a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x20220438841) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842e851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a26c4681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1d239434865)) (.fork (leaf 0x1722d459835) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc5782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0x19623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1f22e45b899) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d18f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca354668c5)) (.fork (leaf 0xda19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846f8d9)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f42e83d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122894))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc738e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742d855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e334658c3)) (.fork (leaf 0xee1bc34867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x18e31461883)) (.fork (leaf 0xd619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5702e)) (.fork (leaf 0x1c62cc51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca19431845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c728e3)) (.fork (leaf 0x19226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239462865)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x105177) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842c821) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c69853)) (.fork (leaf 0xf61dc39863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d459835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d42a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be36c6b8d3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f89d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e3346584b)) (.fork (leaf 0xee1a433827) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda1341680d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c53867)) (.fork (leaf 0x16224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a23346588d)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722dc54839) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c718c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62d459893) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10e1e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16625c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x134838))) (.fork (.fork (leaf 0x109159) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b234464889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e891) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c631c61883)) (.fork (leaf 0xe619431843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc598a7) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x6704e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be27c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822e45b839) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233448851)) (.fork (leaf 0x10616f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d63346584b)) (.fork (leaf 0xce18c23827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10c177) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625449883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc31853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c698b3)) (.fork (leaf 0x17a2844e88d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2e45a895) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10c151) (leaf 0xee19c1b827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646a899)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842e821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x16a2cc52835) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ca1b432845) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d6394718a3)) (.fork (leaf 0x19626c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc4c839) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c71867)) (.fork (leaf 0x11518f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x4f01e)) (.fork (leaf 0x14e29451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b633c6588b)) (.fork (leaf 0xee19c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1d432863) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0x19224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1da394668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x202304588a1)) (.fork (leaf 0xce19431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744a88d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d452835) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d236464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb0d5a2b2)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c6592816904b511be59187410ee111b6435896888cb25c45f3896e889b082c59241d983b22c8a21ac9fd13fe09ca219c58b164910b64bc842c886310241f7842f870a0e1c1294245848a2534216c97d051910ae591877b17a61dd2214c123024a09f220ec91b123e09ca208cb2504b62ddc12b424596522524122894c87cb0df41bc825287bf0bf4197438187060e0412943db86ae0d7413e43d79fbe3fba191c3231c390f561918e1a87a30c8c70c43cf8646385a1e6c3231c290b7e16f8d34878f0b7c69943c585be34c21dec2df1a5d0ed616f8d2c85c70b8c69343a985c634921cdc2e31a450e561718d20871f0b8c68f42e785ce342a1c6c2e71a110e2e1738d0686ef0b9c682437585ce340a1b9c00b19f50d1e1808ca4868b0c046514343860232821a0c301193d0cf61728c8285d70bac639433585d631c2176c2ed18c90c561768c6285c3315418a82e1188d0cc618a8c4285af2c6c16b432f88020fba196c85914822202195c07f04a50ca6151864b124e1902193c119163d0c96717886f1c610c8e70880011c250c86487891316690c7e0ea8b22863b2c7c593804b06a2010c08c4029963e0454014811a86372a4c5918057164d0c4e046808285df2804501827285d331ec63e809b8cae026c59442e799fe0a9468042e39a3634740bbc747164605dc59242df9a520aac69542dd99d633a45b48cbe8597334c07f8cd48017002c6728cd319aa0b6400582f1060233941658c95194a32dc005830105ca33941658ce71996333465f8cb319460c6c64942d999522d9c65542cb99aa334c6458b5d1919002e18e82dd0602329c1788c9905de32241758c7905d20b6416f82e305ce0b2c0058fed1fd63022005c00b182d0b2e1658c2485cf0b9c61742e385c630f216fc2df18990b6616c8c5c85d30ba463542dd86020bc417282eb05da32ec65e8ca91956329464a8c97191632346428c7318ca0c4c17082dd188a311c6208c35031e30ca189cc55189e31440828312863b0c0417882e5199e334465f8317196e329464b831b990631ec5ab8c7c862f32fc6548b6319550c5618a8c31054230ca18ac2dd18690c4e3728b1e8603326c1548c9c85e30b941778c8685cb0bc418082e505c20b7462b8c5918a231146238c41186a0634619430185da319a178c2eb18e90bbe17782ed05d231a2177c2eb18ed0bb662f800318c10bae63682a318dd0ba616c82e518b50b6616f82d918950b7e17182df18750b8e17382e318590b9e17382e91fd63fa460342e980163052173c2cb18450b9616c82e118910b6616f82d918710b7e17182df18550b8e17182e51fd23f9c60242e58016304a171c2cb18410b8616c82dd186d0b6616f82d918510b7e16f82e11fce3f9460142e18016304216fc2cb183d0b7616c8c2705ba0b7c7f18fe117fd0b7e0058c0c85bb0b2c60d42d985b20b747f28fe318010b760058c0e85b33074165cb1b1831002e58b8c0a801300245da800a859300245d9800a857f00245d8800a855f00245d7800a855b00245d1800a800f00245c4800a800b00145a28006855700145a18006855300145a080068007001459f80068003000459e8002854b000459d80028547000459c80028543000459b8002851b2c7458c8b3084fb2c6c58b8b2e84e72c6458e8b2c84a72c5c58d8b2a849f2c44005424d90fe001a125c87d000d091e43d8006848b21dc003424390ea001a11fc873000d08f643880068473212c00142379092000a11ac845000508c63ad8006845b1d3c00342158cfa001a109c67b000d084633b8006841f19c4003420d8cde001a0e9c63f0005074631e8002839f18ec00141cd8c6a000a0e5c633000d07263188006838f18bc00341c58c5a001a0e1c62b000d06c63148006835f189400341ad8c46001a0d1c621000d064e2f78002832317ac001418f8bd2000a0c6c5e70005062e00385e50009062600385e30009061e00385e10009061600385df0009060e00385dd0009060600385db000905fe00185d9000105f600185d7000105ee00185d5000105e600185d30001059600185d10001052e00185cf0001052600485c90015051e2e08008828b1694004413d8b460022099c59f0011044e2cd8008821b1664004410b8a360022080c435001103de218800881e310bc00440ed88560022074c2f10009039e177800481bf0bb400240dd85d60012063c2e900090316173800481870b9400240c185c6001205fc2e1000902f616f800481770abc00040b9855a000205bc2a9000102d615280088167064c00240b183220012057c18f000902b60c680048143062c002409f830e001204ec185000902260c1800481030604002407f8296000203ec147000101ee063800480f3031400240778186001203ac0c1000901c605f800480df02f4002406d81760012035c0b9000901a605b800480cf02d4002406580fa0002031c07b0001018603c800080bf01dc000405980ea0002029c0710009010e0378004808301b4002403580d60012016c069000900ae032800480530184002402780be0012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x25345944677854a05321cfc39f16510e861d08b28874b0e945944437855a10da1d1c3a3165119d6155875e8ce70a8c0414671854200ba337c2ab0329075e0eb8b22837b06f4590466d836e2c82039c00300e506ce0d98b208cd706e459041bb83762c82153c2a50e49095612a8b2484af095c5924007800e0a9a12cc25916490d2e1a58b268cd30b24586435386a62c9a1a4c349164d199e0048b12822f045c58f4115822a2c7a331c6fd163d190615186408c771c0458f438b8dee2c7a1a1c6ff163d0bb637d8b1e85b300242e2403f807e2c82068c38b01a233cc16e8ce919d633d43868cd519b2330c1768ca90d2a32aa068c63b0686335466982d90686334c31d80d105da331465683410c2e0ba419a83150c460cc461f8b4918810b6665f8cc305b20bb2068cca901a232aa330ced50b1e3b5a0dac1b516410c16182830d04a5197606c80d704a5196659181a102de0c7a0f6cb2302d207b40eb4657963e0a5c0278114888b1114129411b82362c7a326c04304f91916549863f94e22fac53446238c46314a1a1c34319b915b62b68fb28c7b15b47d8463b8686337a174c2e918fd185e30b8c8e8c732a145384637965221744db89488c6b1dcc591463384422dc4112440f9652103c42e89508c633e3c54a8f908c5f057c059822286bf3a0c1af8e848c1f0a8c1be860e8c5b3b544bf8ed68c5702a44e48b1e8c530f94313c40507e918963c481f7051a001413e45f19bee0a7c6fa45e59b9636bc6d3450587da2d841fb4373905a20121b7c69d10090d3e2828b2683bb0774591434582e62c9219ecb2705ea106c2f24317858a15ec23b430192f625dc59a42f187f610541fb42e78a06066c26c429f85ce0a7c4188b2285cf20d458f42e58362072446442e3876225fc59442df869e2c9a165c2a10be103f6741836f1d09002e312862705be0b8c1758d1905ce0d1419e800b05ca0bc41808cfb19d233f4654831701fa32ac67586a318f903f66418c97059632ac6548ceb19d2322c64680fd0dae2c7a165cca51926328c65c8ccb0596338219ec33d19660dcc16e8cc6868b0dcc16e83451996338c0058cfc8c4f34dc6a046259a8a354a1c6cd371a7d0bae1c686250686338c17583451999189667c834319ba334c66a8cf719d62dac674434385d63324663831705db0b8465742eb85c20cf465a42e18686189431382eb05da188c170462785d23202312c6171921188e59386250c462c7c6288611189d18965918c5100ba313a311cc4f00b63142310ce03000e381230fce3d000a38fa30ecb271c960c2c72644218c3a2c7c78784211e21187678789d51e21186e7c28a811f0d15b67d7856d1f5918667e782c91fa10d1e7eb80091fb10d1619e8cb9068e185c1788c94867b0d1430c82e90679186630b8c9284a309445924473887211ca30bcc8b0156323230acce919d6184e38c87130519183e04780828c1b0aa413e460b88860af4240460780020bec15d82b0896f3d8c25b8f648c0b29f4537460188de09ca0e5cb230eea08b40e5828c8bdf2ca42f68bf1129d17b64a38b28845b2c8c2cd822d0ee9096e12d8b248bd7019c035821e8bd301ec03a821e8bcf20b437b45e5964e0f6c13e804b0909178e4f689ef04e517860288348841f2c7c37d820f0bbf1c1c14645dd83f607f412945db96660a4c12e82568bb32d6411145d79642066c590815b03c606ea2eac25f02b608922e9c57304c608822e8c17304a1173e0fe80828b9b033c58f45cb89c6110c23b44ad895a12bc13e45c988ae115412945c7964e0d3c1a98b4f13aa2c7a2e1c90d122e0a322e0cb2910ba26944928acd0b7516f6594894d17c2253a107cb1f0df6083c37b45bb92922ca22dcc25f04b102761288257013a16ae130827c8b533d8c5228f648b4f26444c9828c8b4b2ca41468645085a253a2d1c9fb14d1168653e888f14d5167e10f8b53044516760ae848a8b371dc45914599895e057423e405b80b62c9a2cbc6490d9507565918b2709ea140c24f834903aa02fc044c08904f900c60188b2089a3134451c45938d12268a2c8c77917721dda2c7c98d130e0a322c5c88f140229aa2c4c82d101115d62bd839c83b72dcc0ed454393f227dc139434d869a2c9a29fcd6f1b0914f66dd82651b7914e64b98bc712d9047608e8b1e8a6f254459445318882121a295c571044512f625e8b328a471d045174521841a084437e451f9f320abc7cd451d9ec63d945288a530519047e14b811e8a37047c58f4517851a215c4a8450f9392119208ccb1f16b60462286c3f1173a0fb2055c0ab0cd62c7a284cea71d79141e78e82ad1e3d135e7dc84d68a0315ac2aa44fd8882154a27acb270a060d32275c92f12720fb224cc4991f85135e24c8fc08943128459444d5947e28f459a44d195de2b9c59a44a38876128a263c6fd17721bfa262c56f03fe155a259c7930e4912c62b785568947161c24344a187422e3c1d1449f9646140c0ec449b9ec612c47b244999f7a0afc7df449397420fd2248c7ab0f5209ca247c937091d07460e88272891f24d413941df83be2c8a16bc86f05ad12364de89a907e1122e23d8b8f08f9121e0ff8486848b091459444878ad61562242cb2706a22e441a64483912229b21a8c351164d0be615f85a8815702ac59242f385f20bcc129447388ee11fc05684ad04f9) (ReplayFast.packedGroup 6 0x3b8a042c0850ce51efe20d8b1e8f7b01543b342d585aa0ac23ddc40507dd1ee67a387b79eb63dba3dac41b0a090b8e171827c8f4f1b9c2e784990dd20e3426b83c6895312a459943f387e62e541f747a59b3236ba2fac64b0c810b2e2fa82ca8ca718ec5e382ec838b232c0e288d28a2f2ca4122842d0ca6145a3d1c5f90e0e1b423d0c42d051a215c33e479f963e1c1432f86628f3b15bc2a9479b89c60b9a3cccb2910ba2b7c2dd47918cca19023c7c4f309b11e3630186a7038e0bb23c5c1c9038a1b323c3cb2915be18da3c2c0d301aa094a12bc25516e6095a3c0c2cb04e51dfe53c8a728cdb2c843368b6f03791df62fb82ca8ef70674129477984a617743bb417182aa05c433b477782aa065c33b47758ca21c1436747739482290c146477183362c823b6c29f1015111659081e7007606da0edcb2303b60762221c44308890a46148829916651da615c82b08ecf00cc06a81990ce11d960ae81ba8ebf082c10482528ebb15ac10185528eb70af41584759853e20123abc16f0ced1146229845104a51d5659084ef02c21d4e0d98b7903691d460f181e704f91d3e04b839c8e9b11242b4855c8e971a5c320430f861e0c44129423993e227cc1394205840a055410e4235846a08e45174749965226942dd47479e7e3d4a1e7cf311e0a0f3a3a2cedb1ddd1cae1ca8eca8de73ac476546e59d623b1236ece891d3d1b6e1928e728daf3974739461d9cba39e22f8c5f10c391b0e6e08dd48d7737046ed46198c3236aa35ccd951b551ade6ca8db08b2b16546c2437586ea3582359cd491ac11abe1ba8d5a8d5b35246ad46218c3e1b94778461f879a1b7476e43cd872a1b6c7634395872a1b5c7594395866a1b0c7504335866a18847454335864a187c73a4325864a0cd41ca83cd1c4d0c961928e5e866b189419a86bb1bd9189631186b91bad188e30d86b71b85186e30c86b31b59186630c86af1b2d18662ca86ad1b0d176e5c18567164a15842ed4595876a188c6b843b586ea0ed46ae43138546004c1c0831286eb0e3c1ba8d4a805f003c00682a100a20bcc017456d8f0607bc31244b3905a1a64402442793d20a943a0872b09650eee21383ba85b7165416d42e185c21bca18ac2e119b20c5430d8cf0871f0b841c7861919b5147e28f856c8dd7147c37546e78dce1baa3a1cf611ee91cfe7af8f748e7b3d847b947399ebe3dca39acf391e991cc679c8f4a8e5f3bec1ea47259da63ba2391ced11dd11c867698ee68e3f3b44773471d9d4e3afa38dce7f1d291c267408e968e030f1473443239bc20c8a37fcde306451bf66db8dcc8df736e46e746f99b1a368237bcd8f1b45002e0058d7c8deb002c6bd46f399b20e3a170c6f305c232c2379ccad19890d1e7e38346878f3f141a343a99f8e3f2a1c6cfc51f9503460688d64866303446b1400b81a2002c6b342eb86623532068c6f3071a0f1c1d480d105d6345a379c3311aa11bbe1988d4e868f3f241a344999f7612622b6cfab0ad91bae7d4856c8c7b3e9c31e46e99f4a18f228fcf830a3d1b9e7c0851e8c2f3dfc30b45cf9efa185a283cf790b9d0f5678683d487a33c2c1e844219e12141c2108f168a0f141c79246e59db21b7676186db9d5e1b5e74e86c39d0e1886738861f864a396a1e2ce2d07890ef671583bc873738a41cd461d9c4a0e52192c3cd0c3a187c71183251c65187e30f8e408c3b187472743239be60c8a1bbcdf106ed0d066f783408be337ac19a43cd8d760f343108de90be237e2310c6211c0d1aee6e986b99b7e1ade6d486b39b261abe6c186ad9ada188e6ac83b586ea351a1c7ccef06290dd630d8623076a0e3c6888ced06e9188e69b8d388c37335c30cccad19810ba662082e887af30fc174434787ae0d1c30c8fd4868f0d1c7ee43d787ae186c30c8fd28c370d1c7ed451f8a3e3e5c30d8f8c8a3f147c7d046178c2e3e5430d8f8a8c2f147c7cf45cf8b9e3e4c30d8f888b9f147c7ce43d587aa108478d43d58a0e3ca21e8c3d108423c621e8c5071e4d0f3e1e784211e290f3e2838f22878b0f141e783251c750f3e30f8e48878b187472b43bd877a0f141928e38878b187c72343bd8c3a39521cdc39b077a0c9471b43bd8c3e39121cdc61d1ca50e561ca839b064a38d21cdc61f1c850e5630e8e5086470c8c1ca85f11c010e563108e0e86ef0f541bb85f11bfd0dde3108e0c86830f441a085f11bf90d063108e0a866b0f3c19a85f11bf50cd63108e0886630cc41e280d11a2a0e6a198cd371a790c5618a83bd072a0ddc68943159a6e34ea174c3410c2e0ba419a83150662188a212c9d5163e1094593409d813a2c920d0c2a30152173a0a6c2a5034205bc0a6440f880a103a164c2c91619020e151808b01050dbe416836e8bb30a8c06580a90105175612f815b0bb217522cec2a30b9d12be257859c8b732c940b485b88b2f1a342cb432d800a0cb22e2cceb0e1a33a2194c69f0f2a0ca2004c4ff001210642da85c48d571b345e086d283730314073847a832b0aac257816b03c605740ca41b7964206dc5b681b88d5315645d085548233046408e45218a422c7a064c2a901911a9e3ba8b228d4b1ddc59146a38ef22c8a1cec39d16511a6e000884e8d070abc55642bf857e2c22340c005110116fe16485be8cff0aa4340467d929e2ca233dc94b16510ac600082b08cf3))) (q (ReplayFast.packedGroup 6 0x33606688248fa7223c3e9492b8f2a192c3a54171832e05c2189c00d062521a644a886891f3013c47c488589822212430c86116511ace37786b2924f2c7c053811a924b229c45282729247217453e88ca922717242a9490f8b920ac2485c21b1213058459049079dee0f42482c9fb13ea154a481cb23152608b23adc75b04a521a630488689203090c146469b82f2246c435869a91ff2b7433448fd888e112412948fb88360fe208ecb1f02362d3408e43d787ae1cc247cc0cd0332198a47bc8e910aa2cca308c3b50b2a14fc0f58d54876f0edc3168b2880bb01743088b2291eb2c7c08d8b4f0a35019e033806b044123ce76f88f190be3bcc21042578042006459285ab014e095a477c1310e1a2c7a476c257164901ee03a807b044101de037807704410ede76a83b71dad23ae6758ce90262212c58f48e580de2392473cad90cd1215674188e71d091a6e2f188550d3523a67428e8306d22c9a1b6c36906da2cca473c36d164d1d163a283ce915722ac74248e580ee087a471c6a10d3e150a470c9f914d1237e59081bd169606ea46ec805179a20322fac41d0be90c2e1858b2681bf037c13e4071843a01c411148db9b5e37123dccef70dd20f442e785b50f7123667b785ce837f00e40f381be85df0bbc452869a8b57097c2d5455d86f615bc2ae48d78b0e07fc35448d5925a24c413944738af60b0c23944c7898e2c7a15cc2b9066512f67b18f65096e12f23fccdbb0ff236f2123c435048d07c60f881f51665221625f827d14a22212461cee31ede3bdc7ad83d1117f16d47a345c1812e170207cc0f901ea087245bc09b043d22d6328828c91671a8434f827291472ca4161889c9143025c04d8748913f04545af8116913b2ca41d28b55073d226e51c8bd31465127e5938b23009a140c1a68053093d22660258118912f0554590488d902e1954365488b869a0d441a7886f145d22263cb8ad1157d221e0a8825f0b3d2216001828c910721ac34d4881964a09645ad825490ff055443ec285043921ee0ac847690f3030413e4877852e0c7a1efc9e5048f2bcc55f4069864e01a408a42378b6e0f7a0e8c193046e07420e2c8d3038a091c146487589b61e3a0f7cd691ad607bc0fb827c8bbf1c142ef40a1843a02841104837824e04a4599481d81d209f227ec56909f9017602e8b268fe30b0423a42178432085c23b47bb8ad61fc21f2c3e50f75203e2b7839c8fdf26c44dd8b348cf72ca440e867a8c6318c43f747a78d0e203a175c7e71aae2c8c5908d4503d60bac6af8d728e5f18c43d343d7906e1cba1e7c3d7106e0f3a283c6310a0d108641b84208ddf1f9c37745f1895617c2192c7e709560ba41928e78873712ac1cd43bd89560ef2380c4ab0e0121ce3f382ea86eb0ba43f3837481a31f9c068439585d212ac3f383951d891b6e17487e709561b6a30cc7e705d2186230dc7e705d2186a1e6c2e909561f9c1e6433585d21f9c25583351d3d1abe17487e70d5d18963f382e90c49188e17487e70c4637522cac7e705d216521dac7e705d20ed21c7c7e705d20e3a16ec7e705d20b7237cc00b0df11bde00586f68e571f9c25582e90e551b9e31886e68a3f18c428f46eb8c621baa30bc6310c2d173e31885ce8e6b0f5c39a473187ae1cc21e8c83707a10f5641b8efd07a9217e1eb8f348b6b0f5c79b458d8d1a1a3c13942c790be0b1c59444f98b1a13e420f829b0b6a0b620b9c1730ced21c6259882d04e61a5c402402d836a00b40dd486d82ea0962434c6850ef9219e29e8dc88ffb2c7c0c28603041d1fe63fe87f90519218e424843716652046416881090c319ec5ee867890b32c7c067811a909f2c8401e82850ea90bee17d82ff04a5213659484050941212e675870d19d11a2e654868b195521261ac835b1665211e1ed82d106a5026604b80990b752116048826104490c562bd8314908720244068699092121067378b271d223a4c41fc35f1cee20f672c8e6090773a34747835f1cb21b5a41cc6311eba1fb43a186eb0b9e20d624c86e909ae20d2418c3f707e60c0c3c246f594fa29ca198c57b06f607fc27e400b8fce1bd41988d550f9a20c400543318662002a3e6c1eb1a850f5e79589fb1e590ba617485fb07ad12ae25587cd165120de78089bd1dfd20d67e6834690630bac06847a18f422ca2415c4fb09b120a6590803309c6209e0b081b48ecb078c3b24243848628da412c0510cc700cc338438b8cc606b41c5481f977e1b3240ecbc10a6d011e01880470ce118ce53e8632859329fc1644801857a0b4c1584243848628ba3fbc55f0ab91fd6058827c8fd32bcc3f447f386ca09f23f8c5870ab9029605280848fdf3d743a187a70fdb3dbc7b8849b1e9e3d5a18ac0970fb50b867ab8f6a85bb0b8416e83148fd7398473b41eb9ad207ac6b5466d964209f43a880390cd91fa6216853908ca219432f828c8fcf343c0b18d0c84632c8c39d8a3704621a8a3f2c97d0cbe25ba3f1cf431ead18ce54087d7164109c604882710c651f861c683c68fbf35a43c48d6a8fbb270c59a47db82c208723ecc56b0ab91f4e50087d28b4f3b542d38ed68faf058423e47d58a6e084c2dd47d390a21a6a3e8c3090606094a3e7cd690f0635aa3e6ce1f058e38823e5c2bd04a512ae70f885f1c4112a625584a88f9336ec3fc8dbc8f8f0a9c13947c59d9a) (q (ReplayFast.packedGroup 6 0x298c0058d8d1b451cae1bf8a6314421cd439544998f7e126226bc7bf09ad1e661bf8ea28d37298c6c5467194c63622264c37f1d49130e34d81c90992130c3d587a9141a19c4149469b8392058426184c913ea15ac23b8acd15e62afa338c51313d629f453a455b936a1e62265c1610ad612020e4cb2503920e2426484cb0ad6133a0e4cb25164e1a6c0e44045808a19c2267c55b170a154a266cb1f08360fb20e4c4cf0996132426684c310560a4c4f181c893830fbc5b283f68b4b1cec5218a02866300bc21741c9899a132426184cb05ce2c8c26785130a620584198856b03fe0a4c57f84810aa62914501889b02ee1d0439d88650cee163421782a104e619244e08289105206d401b89b510ba17ec2d281c90da1270632489b510ba16942fc85970daa03344e0469b89861324548869b05252a5e0538116952b055c33b4a9182fa05fc506402f806e036401746a5838e1a92546c037009d0a4e0b0856b08ed04b6149812d124d2a2e0b38676950f19741f6433594c60dfc5108e6f066920d63df86eb106929ee29e8da4815f2c840ad88df015e088a4a0cb230c061e244a04a6f93ea19122fec5fd0595299e35d834094cb29f44f58a6a80f301e402180de829f053c33b49dd82c227723dfcfb515fe3eda1bfce9906fe3a644908e9a86ff2ca41bf8e9a8def298c6c586f68bcb36d42f242e58d9e2edc369427b8d2a1a1c3df850c84db09b459241c985ca07245f588d084ef09ec13b827c8eaf055c3ab4a639afe08046c04867964a369c6d98866941315a41bd85528403080459244fd8b6e0dec27e490d9d062434742455194121542020c04104f9297e2048a2c94b722fc7ad477b833e1dea52cc5d50495295e36185f094ab0b142b4847e849716ac13e8095044908f611e824b113529365108b2103de23ac308426b9b7609ac6de4a4b9b2214f46cc88da948f15ac1114a4182c228fa126c4410ad6074a11fc23f049a226a51fc285108928ee432889b049a14e251ac41b019e0fc2516c41b019e0fd2515c38907d928a60ac814c944f26a44de83f69447288458f8cd310960ed212dc5ab04b50e3e1c78a2199521a5465549d99b3636bc4ec4a1f81361b3a50ec8011cf5285659489b50caa17b2509c569088213f45c2855a9423219444d8645031206143b98a510ad611040e98b208faf20dc08c41d389c61f5a0e7c1d3039e25b2506c88f112a09ca505c16112cd28265d38556940f1e4c3ca8272871f0e3c16e884b19a9281659489a50a6d280e51a8be7146d27fe20a83ff07e125260cf819d085d0dc609a8371086d1df61fe89488d231a443be49fd902e201a4f8c797100d27b61a08dc51bb127860ab847680eb0e7403a83a488431cd421087e709560ba430f8ef486831cd41a043c58e6a0f122f8c7350be10dde39a83768dff1cd437f43238e6a0c8a36dc7350db50cd639a833493bf1a244d489a2928320b435346319e9e217c7ad86310e863d0c3978f3b0b523dba027c0d9009e19c22b2c5650b7d24fe0ba84a6842739f4420410d8226043423e41c58426250449f81c493bb15ec10e49db950228144fd847693b314f46e249d78ace16fa4eaca2f17ee28c24e8c97d041a25ba4e7c7351e9e1adc6e28dd90682398473b8e8d1d463ad47648edf11e2217c7ad87430d721b0c2f886d70dba1b943a28f451eae3dc42e7851f09321f8426b863d0a0e27367b58f6d0b523cec3a349cb9ec63d9452989748fe73a0c74280fd0fe5271656683de938706140c487a09383177c58f4245848a2ca24dbc25f044525e6111821f0512026c36548b5815a11fa122c8b50489252e5948979129526ce3b98865147126be131825d166526b600b8011085d268605388f49337005c008842e82db2c9412f816d110126565938353169e0b7a4c8c813104220324c7ca79151229d22e1ce830b863a124c3cb270a16015c1a447158a26130c538470f8e1e1c5428e47359bce0a246f240d18e6a03444c08d5e81a303446bb49819ad235ac6ab8b7f1aa925d67b188851ec9144e2898b2692e71a3c3be423984721f1a4b8c1c70519113e0fd844f02e5259e04b8285043a06f65c0821a804f009c0de434f869e13ec51b496587fe2cca167c2cf0561258e44889e3152629f453a4961833e03324afcb2303360c7a4aec6970d3209ca4adcb2700ae106c1a441e583d20794599495993d6124455f49558c92190203dc96917de25aa03bc27d0b560254033c07700f6019c06449539ede3b347ad8ee3120e22fa4a8cd450d662c846b98d7503d63554356494788361f44286446d85ea251a02ec93508d9016e02e805b163d253e18d831e929b025c10e494b90b619ea4a4c4071665251e20083f6928b194438286d0927b088c5ac8224925b2ca41d18b59074924562bc85be8df71bec6d98da684231b3410886ca911715f456688d68e631a54403468b963e334c34582dc8b6b3a0c48a8e8487ab0f542da439b87aa1cc21a0c34107351cd60688d788b6b16d439a485f8b6a3d22310c4211db63bd21e2c3cf09560ba43f38620877b0ef425583c51cd520961de8e6690030ef473244218842217a1e8cef907a1144e549851316450a261448b20893f121444541d5893e07522fac17b0be90de6181837910011a6e0be869a8e9f2ca42bd874e8f4f20b43d347658eca2c823fec1830ff9) (ReplayFast.packedGroup 6 0x6640cb82528c47188c2f84a5f85ea102452f8bbb974228d25dcce7b1d212a360cc8a8c976b12ec25c827c9637206c40a84d4952f2c6c7b14a4994923d92477cb1f11de2a5a5d9cfcd068d2a6e1c38bb280d7094403582588ccf00dc47e449395f2199a205c40b09262a6a5d9c42f11fa1d5a5d8c9af16252ebe6e28a66825b04b458f4b6f86f62dba4eccda713b1183e054860e974f3b3c5d34bad8b562c4a5d3cee3120e0f5425588f11dbe2db67608ec8916f2e6c1448b6d116e1b2a340c42d0ee61a041464ba5892227123fecb1f030a1ff2197c37b065d2e8e4688beb11912e7e2b58b9d91fa154a58acee316292e6e2ea856f00ed2e6659383db172709f4166835097232724207463b8cbe19fa107cb1f0bbe18ec1074b8f81161f6e2b587da8f6f1ce43db4b8d941a21441394b8b91fa133a5c4c8fd0525245e48b860c970f25f433e453f8a7e1ada585cec91dc62c2a5bdc8f116f52e1630c853d0d8511b61bd846c970718242cd4593912227242c947e18b9e141c3f04a45934e1a245224b479ed6216e2e78b668d03219442d86808cd706ec5a3866a85d70bac3384b8192a219c25bfc80d179e201a5bece8f0f312dee7a1885f10712dde14f880c96eb1a1c5624b738d3e24925b8ce6116952dbe20083f496d70f6c1994b6999d604dc6744b678a3e18f628384990c7a0ea426b834696cb11fc5b7847896c7208c4054b618afa15a42dd456389da158c206828f0b7d2d7e22488fd0fa21d9a17dc03d09de102417d833296bb205c2c68806827733a409cc13902752d6e2a1863e96b30aac3f94b5794fa278c5384b3b967617c2306cf631eca147426084bf0c191d5e0cb875696ab0a5c08a4b53897e11fa570c8f110be1f0e7ad88390e863d0c79d85a915c11f063e087c30cf12d3e42f8f5a969b23f45044b3b92221b0a23dc47b174e11d2308ccbf1a8a2cec29f80050c2106c60d886ca910b294c4424b319a8a2c845918d5703d62cc25a5ce77166d2d260b084ed0aee11da5a2cb250a7a3712345c51313d618fa066c68b071e033465f4b439bba0dda5a0c5ad080e275a523c161148d178e2f18a7081bf014c06f4b3f9ae619c259eca6d17f229a259dccbf1a8a2c8429f84210f9e185259cc15502e515b62b68d6a899713bc2654b379d1a1e62598c6ad0a7d2cbe101820704a52cb65868644807f00fc01e88ca9657081c3e84b1d9ba239dc6ec83411cc12c6e43d8f649617241c76f8b0a96331c947718b1787ae2c564838ad68e5f3a4438f84c907ae3ae439c8ecd0e5d2c4e10f8b6d04412c4629f8d9a836f1d440db4b0f8c7e2c364ed8a6c961723c425549118a7e1ae22dace831d0a16d44888b3496132a045364b078c7a135a582ce631ced2c0e35c8a56960323c47308edf1cee2bf67648afb9d1a1e6475a4af79d060d947424af590761e62526cacd14991ee63dc84d695df35a46b581ef05521e22397c8c30e5d2bb60ff8b2495c722fc7d18ae295d73b244794ae9959a2afa573cdd90681021e043867295cb16ac1134ae39eb62b867b785cf106904ee09d8b328a0327ec4fa8500827b04f45994035806a06da37ac9e30de9275e14389d695bb15ac0b084ef11fa11da312c6250be12406118890095b727ec4f184ef05252b5e39c88bf0f6f1edc3974ad595020a4a43dc4bf098209f23eac85d159a1f52396c85d14fa1cb2393c7270e6e0a9a3abc2090ead1e1e7b184c11ec9192e2b5887a881f269444889a2838b102453e8adf0f0e103c3258a0d03892b2e4ae8ac4925709cc332c66512552b16416837317b2202236dc6db066a1b7455bc35f1cb12ad620685be956327d45798888943316042b085588e5b1cb450c4aaf8dae1b72428c8511105227e44f8b1e955b0dec509426d9b7609b46de4aa790ca2a9a333c82f0ccd05460a88a8a955700142ef4aa9884a272428241c983922c82553ca5114612a9643285389547281c4fe4aa18e76294c5014a9f8402201a0d8c1b10d9d105e20b83fd07e116f621686510b791336343869309992a6e4de89a707e1156e32a855a952326d442e88ca8e971924332874a8fc3147c31e87e0938b24744e24a639a8a108241dce6f164e398c73b883a93a7274c333414f82ce053a526c85d0b75252e4a582448f131e0c3c4828c889f055422740af851202ba13bcdbb04ee36f23fec5df0ffa180c31dcbc70c75291649289c913451a9e0aa86768387288436881a303861a9a510c1ad038e1a9a3cec37b0f39187e0b0861e939f1b442fd81b48fef247443587d2808b16043fb4031806201124e6c6db0db91f9e5248a4f16691f8624c84d70fc11efe7a78f5713991cd637484d68abf157c2c085588c63157c2b18b328c3f15f4566847689870a2440341c983922474261461194c62932255c7bf0c610dfe3df837f139d10865318a210c210f3e1bf8a63144210821e2c37f1442298c1e242e986fe28845318735079e12ac17487e70c3e3bba41cc7bf10711cbe3df872e8dbb0dfc36e432594c6288439a83248e3b0dfc38e450986fe14221baca2106e90e561bf8a2114c61cd41ca46db9442298c36d46199442298c30c461b9442298c30d43cd86fe298c510873507991abe51086ae8c4b288453186248c47288453186228b2b28845318594876b28841da42dd94420b7229fca630a7d1be653186f88017)))) (q (q (ReplayFast.packedGroup 6 0x215c12242718fe609c447b4b4b964e39bc1af8b4a8e3b194438e4605941a181242bc8570cf5209e1428826956b16344fe4577800609da1d4c57715690d1e1d4834696d722445364b678d3a2e422f1cb210bc6110427182928bc707242f1455d83fe157209dc13b19d51ff60c187fc87a33b7c1e848fb819e23ea5accb23105a2e0a5a3c8251cf5085610a84c6968b3b841e8495596b2170a2ecc20b0bb1159e2b3895496830674353443395e610cc2584b398cba23ea596c651170d2c762fb82110519113e0ce844e961f130c10e4b079cde2c9c73189171cee39641af8b36878f1ca4153438d871a0f1a53dc05b0cc5293672c8aae943726d42fb888c940b1e745d484b08f4f205c3d349d985ba1ab24e1ce910d3526e676086e492eb0dec20089c089630dec25849558ac220da2f1c0db0d16144c2f145079e8a3d5c7b885cf0a3e0ea41a38b070a0e126c7b5490d9cb2245a30dcd55164635145908b37122e243457b861a92a336446cc86b7168924a67678ee283e735a40f98d6a922f18745be88d79cde1b5a30dcaef0c36295a44ccf57168d224e7b58b66911710ec2b588d690b3364430d8a5714f6188a3eacb1f0d2a2b122f1c9b510ba29f431f8a6d13f622542f186490fa920e62b788d68fab2c9446b888b0ade16ea3e9c9a5140a1e265e1867c8c630a0c318457f8afe1584354409d814e02723b3c3db090915b62b68d688e4f35a43c48d6a8e3b0a34216867e8817269c20542ef82f205f417746ff93f21e4c39343bd8dfe0ef2191c32307791c0637f870089330c8c38043a989320ea21c6c49907191326264871c8eaf132475d469b89923ae2068c0d10d350dde6ef83768ce335d433844cd8d2a13323a5c1fb16711c565268b288d231f54594427b8d2609ea2fac18b138511ce010801d08e517c622487568ac716b42b144f189e22d022adc55b165117364498690887b2a0438a4379887a0de219cc9290fa50ac64ec8b24839f05ec0b28542809300e409281e7009201ca06dc0db1642144c44a81610ad62c3a0a5cb850be104d625c84bb0851036e28981350d1a036a09ac5430c7d042e2a18b8c81c32bec5d340db964e038427b851116a21d2c4fa89e313f227ec09a8b210a262c943ab80db0e9627ec59089e301c204d45938b510216144c4fc814715020a4a06dc28516920a4c0b0856b03fe2a043548223043a051c2198581045608cc4d7809b01160ffc20a87d110b21d9c5c887911536094c1fa82b105aa036c19c81cf12fe10da085c7950cca17340854147941a29b2085c14b0be9038641c8b210e9627ec4f189f50ad60a4c0858161169204d41428b23164e144c596830b11222c940ff8a47043a1aa4131825d028e2ccc1ff841511322e8407083f4913303844ff4859963e20dc42c483b963e049444c48398e96278c4fc89fb1642144c41c8a0d14da2a0414948398e9627dc0a58aa28fcf15bc4b342cb8bfe0b2a3dcc08b0bb11e6601e840916d51d2e289863e8dd326bc52345f58bea19940558b1f0dd22c9237bc2850fb51ba620d8b548d930dec20283f2826b144c09a868d0d1e150c31f46138d92270c30946c38fce3d9235dc9b5111a17dc503462f8cba183e30789468b2f012c09b832689af07fc54d8b9e868315ac2a94135964e3d3c289834116a2144427b8b210d7639bc6a2887301a21bdc34d8cbf071e25443388d9f0df626d43168b210616224444a8eeb16f636446cc85e50dfe18fc4fd89e313ea150c56d8f3b169239640b0856b164a369c3808479149607fc3ab8ddf0d520ddc21988011d8239ec384813509ae3d9450d8a53030217e44ba8bbf0b2d135e2b58fa31cde3ddc3dc859711563a44264871d0e3e0f5c39c86e709322ecc26b86e90b9e3dbc7ad88bf120e3b8c7668ebb0f322c747464135964a07fc2b58161164e130c4aa874b0eb2291c038862f01562c7c4d7841b022e045408081351726197235dc1610ad62c3a1a0cb210a262c8c32289fb13c62f045908b2306822b6c32243419cb219144fa8fa313c63cec4fb89f913f632fc1c78d451aaa1ab47378b2710e6034437b869b12a219c46cf86fb1e9e18b47bb8891141a3bac5928da710ce1bfc3808341112a281c5ae43419b22292c0b0856b15da14f46ef8b6506ee20047608e7b0e121aec6e88dd906822104264871d0e3e0f5c3618ec10c8a27d44fd8aed13c615ac35484330c923e8c79d89b50c5a20b43d1880914361ee2361ccd50c221ae436185f110761b5c3cc8ebb1d9a3b8c48388bf1eb620e43a18f430dce23c424c8edf17663b2426b8eb70dd21b7448b85ce8d77351443980d10dee1a6c65f838f12a219c46cf86fb10ce1bfc3808da7164a292c6ef8377100239bc73d87090a7a15ac59081611b223bac593862d0e96130c66a80710c5e18443f986b91d221aec26483411ba21c7473086c30e3e39dc2f883d71d1a1b5c3cc86dd1d763adc4dc4bc194da2a041494bbf851201c25bdc895111e205c5038806951b0b3415849179d063a1407e89171edd1ee67378b271eee0a24038862f1ba21fcc6ec8e9106821324730871d1cee1c7c74683d70f321ce475d86e71d9a126477187b91765286e7b2851d143625f40e749b99d9e3b247718edf120e2dea17fc2ff1519068604781a081472a5c7b740878146021a473c9b911cd2e9e7d18ba6977b) (q (ReplayFast.packedGroup 6 0x3de1838b2903ca1da420a84f501ee0da4467491589ca2452467c8cf125931767bb830718ba005415a844315193176129808f0379316e047839e87670ecc0f242cd86ca0b3416f49b381860b7a43cc08f03fa08722ebc91d165215bc5908b2516463ddc5938503033630b456383071272175c04a808f04fa1fd406f45d796521a1c26181bc81bf2c8c7bb819b185a076c06283a501be175a3facf77164e0c1c591891d165224e402d805518a6123c1528253056a0b3448747719646140c1508055047205dc4af476988060fec0f2476585862d92342c29f052e210c58f460b84be06520dec1610af606f44ee421b84c2086a2f3c5b70b0e1572171ced7076e0b8a2ebc0c105bd06160c48185152626ca1a1cb1f0bbe0a3432f8342836b2c7c30486990bcd02be3fa8b1f126a02bc591868706e621a424840af926a247449c87f5163e316c2eb82a116520b147bb84e105fa100459281b504021e5c2bd892d073a01d404d808f0886196c3b480c10c161a14057460b888a210a0dacb29058a13843b8856917820e741d28075164206d4144803b0eca09f40b0808f01d2182c32d45d7923a1fd45928939126a3ddc58f82fd1652100459482c51eee1384248856917821dc41ce83a500ea2c840da8289011e00ec01b865b0bae110c43c87688d0b066c59044458d0a314c36f82e4815f02bc2224c5b96520b14200874e8feb24bc7bb82fd1272247459484010b6e2702016c02d0fe911ae593830718b511a6235815d08d2227403a881c919f0b1c4674c5b8a06256a62ccb1f0836015c03444a9887212a424545bf8b5e16fa62bcb29080a02341ce4c55812a087a10dc09504352ede5db88ce804f1d4413e802703b1314e44a89728cff193c33f40878cba021a5b3c91916cd31460ff89af0445313e40b8a0717812f5e20d8bd6989b20245ec880498372c841428161104e2de40d94a6d983629b2625cb7903ad31262028a2c81bf01d406f83a484b7096c592490f921e094a623c08d0bb131164378348988702545894c419d9e1c941eb87390dce0d1c39a85cf1ede3d6c45f8907187f2db4772498b8d561b4c366809b137a0e724c1c2971649214e53e8a6a8a4727e45498522872b260c4c58b3485d3214c44142cf872a1d14174862d1d59020659285ab04fa167c040888085670acc1674c3d9dc223c24cac995069a012c028827d059a094a61dc297134130e604d839c986f094c61ac2bd08ed30ce559836e98630a24047877b00590226029808886c30d844d74b0f82c62c3a4a6c28512991116222827c95ef0c1457b4c2f82d22f9a616c1e302d20772614c4e313c12b3e5678c2898571fcc13388f6985324bc1ef4ac79646066c2818ac6984f20844178300984b09fc1114c238e821f1a610c2850b56019c0ad859e983f05842e5485b9e9e3d147ab87bf1ee2216a60ecb230a06015c5f244838906306e5fd8a6a95c31a6c7668ee30e3e241c1ea8eb51d923b7c5704c19861622442864c178d2a0fb21d3c2c5074d019658f82530cba0144034406180c201941f64c1586162992158c38f0dde357c59f82b0906b173c41a4c13880a23ea608c56b0876154a311cda70c451b0e3618f6296ab2c7c0548b548cd719ac5904c0f811621f2606c2c30ea128a621c84ad03a5196e2218a288c83196c3204b97964e0d2c5cb835083df07bc59046ed81561bb408a490b902e15ec04a8289121506d6590828902c206d2605c2010f2e2c4a2c9c9a9125e164a604cb1f00ae04645924827904e2c82414cb21050a20a2563c1e7009a076a164c81b158e0b22603c30704f52c0e6c88b251b4e14f45814c058032006c00e833c8f3f109420d879e98071dec27384d88ae3161c2aa44df8ae20be21d4cbc700cd0a2e26f85af05160ea243ec16110f930062db87b497ff05642cf410b883a042a45ac8b508ed2ff61a680bf0691129e16884a697f308cc2aa4bf790de0d225f9c42f150d2fc60ba8b2497df142438f4bed853a0b6244cc8bf1dbe3d6c4788f6f1e86226231ecf6b0c792fa62d58367135d2f9e0cd8b078ea2078257bc96104a50fbe3c283ee81fb2cdc5838af701fa09dc52b4be5852e19625f1c58508460b625f0c17713a92f7e437895a954b10b4552828c80cf16ac033827c970f2c7c4778b8697bb08bc11d82229453094c2ee8a2897b70dac13e413f8b5604fc4d74bd78cba0fd257ec8f115fa3b7a5bbc78507e90a0659989af05020882495cb77022903ae07580a08f13099c42445178f0a10241fc42798a2e10b43c44275883a24aa099c27904ea09f2089c113026619ba0b8c20302e1235e0b581e08107081c04147b5860e1ed236ec8d70db9031605e80c505bd019e048806697ab031c2d5493f8b0e24fa436cb250b0e21b22e3c0bd018a171a46dcd9911b62b9a5e9c4e705cd2f4621a888293432c7c09189a0979702f4062834a978f097c5e34bc9817a03144ca4a4994923d8a543c41b150d2f1e0af859e978b29f44f18a7497872c7c09189269783201c5e7880c977f205c3498806976b37141bb4ba9912a2d6a09bcceb19d204dc5d44bb393f629a25d4c8eb176a04ea5c9c5f90e0e1b3250dc68f14352e1e09b827c970b1c3407d4a1597de28525c1ce9109912dee0e480da967b21741494ad5967a29a453689fb15a92c365868a6890af1fcc15485c2848b) (ReplayFast.packedGroup 6 0x24de54985a482bf057c4db492d8bf2262a3c8ca9314d1193e32782e483bb2bfc5798558816324dc3c8409f8162027c0ee4217812a15ec5408a7d005a0b0c10b44e189c2072426c4921856e2a3231dc70512fa18ea3dac91d12420d02308c8950bee248a2cac0710059054e0a98a8a82e705640b9437f889624b2109c56910f6084c245815d04f9084e1618b52804f2c7c2db8307083628ac06b80d90b92009c3cd8b20804f2c7c18385b7083628ac06b80d90b9224e43da89c1182e37447758cd505ba1bbc068800b15722af45918d5513fa201c6c88289170236746cc88671642351437d8b430d5a0ef4308895115ce2094760891d004e2ca475682f10802100c2b78b251b4e2c0c72c81ff0aba16542ea853d1cc6245c2c28e7d04261d5c75a870909923b3461f8725120e0f544dc885509ba13cc26c877b01be39bc1bf8a930b4a24ea4dcc16118a126ce4488a64932b075c0d2831e84db1d0c283426b84da09aa4bacb31160525c675a8955166d258640b8a07100d154657f8af30aa109ae3fc8b25000609ac13e41df93ee1112020c0b10081077659181dd16a2077a4afc1ff0b3d04d609a88369277198400182e2925b139c17b882a862327841294031862200c248fc4af0ec90b9e18282e69237115c217444384a6110c54a4915857a172a469cceb0cb633a2467cec10c5a2b822b8c569087615c2423c84704f9148e2918b20919b2cdc75a8c40913723c442dc9b91dc121462db83070f71210e48e89eb15d11fd621d876584fa12b43b247d38e1e1b0a3e3caff0a622c923dec6ab042225c2334c9b515b22a0c40d86688f770b1c59e47b986f6304a23ac0c701d211d2323c64705c91dfe5db88d285f3098c17c44b98b6e284a17cc4b905f10c5614283148ee32c840ae81e30cd51d4e02382528e6715ec62a442188422c82396c53d16491c760c48181030e1c72394c2730c121e02060c16501811bb60688d4510e50ee6594897f0771050658f870d028107160e28b288d0b2654593466582ca308a32dc70d170d091659489b5048909e613c8b288cb324645224643883a2e322f3c1ff0f7501960328b1e8b2b112c2f34087802a021a158c595056103f607e8b2682fb05f45e8464192322e422ebcadf0e59174e61d8b1e8b5f30b45914573860e3052174c9e705d10b264dd82c88a470bdc5e94515965a2ca2249ca9d0925141e283885a888b246c4284419923a2ac21d9c5130a290e0e1c18c46875f0c2c62243a3853e1bb21cfc42517ed0da618487bc83fb07f43dc430d861a25821b2c91f0cc90bbe49d82ee85c70b8c76a43558b6e0bf44ba4353803a00640f7433d8046007c0f7432b950229b218bca850efd0b363678289139d0a663a8866a84971f4c594402d88fa00b40dd40bb93ba30c403b40258176009419542438ee60a34432889a8473058411c423b8c86190204ec16d180a2c9404e833c847313bc18b42238ea62c820f4c2ab0cc107965698ad9166907562898a70806b00d459440f794c62c82073cb2706a22d441a940a1965e1e7201ac56f03fe00d2013c027164100d65948097073a0e8405080c700cd009e01a8b1f126a009c4348088818b1ccc39487c6811320b424888dc806b24bc0138b25123a2ca449b8bf5127224d406289f50d2a00d47bb8b2701be29f45498a75112a2a8c7bb8307112a2834248856f0b6e07fc22a85e713821d0429187c705aa0e4c587403581b2035c34a8b2708363ddc183865d0ef60a941398a0d18a60b2c02d8a93178a29d4540844302ae122c2ee874b0af61a9c55089e102ee059c161849f04860a34154827d011200d206fc57b057a307a062cf77164e106c18385b709d503063a08c23141e28da032c41b00c9009e4fa8f7716462c840cd8b270a060c1c592891d17ea24e40138b1f052e015c5f2841b185a257c0bb849f08d6075462c80a70cba045c05b80b900de01e41d183c90f3502be220879a804f009c3cb88171781009e7bb8b27164a2c845638b23033624dc49a8503060e02bc48e8b2912721a1c01382990d0a1d6414482010f5212442ea8a0d054217dc629805b03b603dc5408a7d02c215ec0de88790496088c22180c5042d009e3438b21164a24d4593891d165224e40138201092217dc629857b00b63ddc5638b230a060c1c0608289050a210c22286df0136262c58980c50b5503065918f770336140c0ed81e9185a2b1c1838b2900ee008406f81d508060fec20c89af02c2088a013cb21164a2c8c7bb8b270a06066c6168687060e247459484c30ade175c1aa891d015e2c8c5908b251eee2ca42eb83fb137a100c3438937126a130c5938503033630b456389390182247459485d707f6100c2b78b210d0e130c5928b231eee2c9c281819b185a0c1c0b1821b004e21e43fa81db12be07a45ee800903ca26bc1d782f901ce26ca060c7710182016c629848f054a317413e8095037903067bb877114fa2ca42b78b230a06066c6168ac7060e076c4af865902ee0a9c11c8a0d0bee233446582c704760d9416682df04a6030462d423b965209f403b809504760e7c00483b286ab058427181bd0436009c43c81bb0726307c23a865b0972039c06180550ed210641aa40f78a060c1c59480f7165217542b982630ba601dc111808f018a0ebc0aa8253125a0b344de88cc81ef1da407b85af1229))) (q (ReplayFast.packedGroup 6 0x291a166cf77166e1d5c7668ee3120e0f5439c86e7068e1cd42e78f6f1eb622fc42f8f3b11e2278c76f86451d922cc475b8b03155d08166e88204855b138c53a4217964e2c940ff8217164a07fc31682050b0e2c3a10bcb290f3a1124223862e840b0ddc1de81f91cde39644008e7b15ce2104264871f1cc239dc59381ff0ad6291c0b0815f04c21fcc59b8757174e3ad47558a0906f621e422484470fa22a1a0fcce6f164e1c2438d8ab7100107ce7bb8ae7104a069c4dd8ae083b30c2c42941cf83fe1b0c1568a4704ba12f20d3caf50c8a25d20d2c4e302c2087404d82cc80ff3bac03f8b29179a1902087cb27021e029c3b3407f964a069440b8eeb0b6e0f641f381ff051215bc2ea8077034e16dc77589c906f60fac0d0856f03fe073c4fd807f088e094c0cc86451645073e2aa81d9039e2fec5238161045e22444ef8b0d11aa0af415088690ef22c8a0ecc1ff1122191424189b916462a04149873703321f2a0d3c0bf1122069a0d2cb25102e07fc144856f0f3a12c40d28b2503fe13f20d2cb27034a07642898a9306362c8c14b8b7903ae05845ee41d993f618fa0d2c1ff096216042c2837b0f3a3bac0d283e9061206845cf41a593f60dec22384491dd6272432e8b390342094c1508051112219144ef8b2311aa0a5c3b481a511c102fe2898a930636076c1a48b23069a02fc3a841a7939207fc47089df126206f45238161028e168c10b41a58a26076207dcb250b0e1742079c0fb1651038659280cf102e0a2407986b10c82038207dcb510bc503e62db81ff0aa615644a48a63085d0386593841b164a033c40b828901e614f46d38d910df21bf40078d4510e603446cf88671ba22d0c1de8a4b15ce20943848e6f1cf6210426481ff1dd6297c72c8e611cee03e41c3837b17423b04755856b0c5a1a6c38f80e103fe03d443e40e187e20c1c3e88f77112e221c51f888b0fe6038207ccb251cde37446d3800f102e292c5738b2714be39647308e770a7a364437c86fd1a8a21cc0688d9f10ce2d0c1de88250e1239ec42084c9164a033c40b828901e630047bb8eeb03fe3e8c07c8897147e15ac4a6888711163aac3f98f4f166e233a07ccb2503fa07fc3e88a2d01ea1bda079cb29080a0dec222400f9a8a003a066c36306c1003e40b8b2717020e3c65f82dd19a6003c5d0837b165203345b3861e819b003c1bd8b29070e2e845c082dd19a6106c1448873071e32fc36386c516420bac06786c116ce15ac06680f501e602441f8830b060e0c24491867914d903361c2838f197e03e41c4837b0bea2ca41c78cbf06d20c240668d551abe15ac59f8d690e4e06940d38515043a15243dd40f9966a10ba007cb8105ba334c20d828910e60e3c65f8b21019e003c2d985ad15da03e4045856b10f903e607c803306d20c240668d551abe2cfc6b48d6b03e606940fc80fb071e32fc07a809707ea2d9c59440fb843a03ec2b0896481f30a244398b81071e32fc36386b10d8a2c84175800f0b6e0dcc57683cb112e03e418582f50ad608144a6807101e62ca4491867914d903e65c0838f197e2c8414486b1001e2bb41e5889705ba334c067841b0a4a03e207dc21d0ace03ea33cc8fd16422a043198c1b171203746aa86788a4b15ac4a68b67165103e61fa856b01f10f2e17585b715da2e0416e8cd308362c841c78cbf019e1f442928b2117020b74669838f197e033c1e58b250c821112292c3f501ea191457c852510f92be65768500888b2ca401a8125812e049401c80fa801f11145c082dd19a6106c1c78cbf0d620034007830915f214143208b28888b2bb45c0838f197e11145908289171e2e7a222cb81088a0baa5a8c2c70b7511161c78cbf1642205c41688dd0f521eac10089f510d228340448315088a2ca259ec95b017e0d3233ccd5f03de2cfa30fc40905ea28d22f7cb290bde19e4163861e948b2c9c20d8a4488d72c9c23583070836015c05f84f4966b2cbc43f4b2d90ce2d0a174c88f05d10fce4de83f28aaf155c5d5855494eb11043dd40778032008403b40f781ee1ae226aca9314e9134626a84d083d307a4171493992723b520b8c45302e12c3e2b5843b0ab11c263848e6f1cf52be63e887b895d31a5c2a1430f88360c3c1c28af68d5b0e3c3564ad986f62a3a569c5ad0b662cca563c0570836227a4fec69313f921de591817510ed1cbe400871b1cf61424397430f861e141255ccd5f167d2ac620483ee953b27ec5498a7488b7116c7b140c582ca05ec0bf87a901892a3e3e88c48951b0084011801d0ad21fd22e0c09b0b8128ce1838a3193ea191226fcaf3123a2afa0a4c149135e137a0fcc1f916410eae5198bfb146104be6d98dc8819304bc1d580c89517278c5498a3693cf0c1c4f34a83941a2992312cd910a7a18922efc6550da90cb62ef864e847f1fbc5c9423d90ca08fc11e832c94cf22542fe464f902e193a531c6a702aa2f72522cb2705a6261a473c81b11cd1dde52189e314651cde0b78776856b0ad454643c78e6e0f1a2d2c5a516450b6627f82d894273b541d68ed68c77194431d4a0f941a29aa16cc58505b1279e18586f493a7144416c49cf964e39bc3f9871a93772c9c73787f3177126e64488a7d14d926de41687fc8c33186429e8a668ca7194c58f495195f220cc54789d2929f144c4a7447184be11c249cc3951dad) (q (ReplayFast.packedGroup 6 0x22cc492888282932c7c0758441164e16dc1598695058e1a4c3648c01165214bc4d6885d05de2c8209acb270b6e2c7c1838a35081a27fc600853b0882002409a81490c96136c4d74149963e2c9c600852f026a05644af40098536002209acb1f164e30042a7852f178e16dc1838a35081a27fc4d6853b08362fcc14e805109fe13cc08c8b97026a20dc03c8148862307fc5e3429d964e0d24028829c85df30a457b429d84a626b448741d18f362c820e0c0970ade0702075c0eb164d073614e842313a50706101887e81d70eb43438b1f13ea1a5407581c114fa03aa0e0ca6b061607445b9841b06e228344de8405039a1c52075c9f50d0e0eb41c882b3038227d43438b1f075a18fc289839100ae1a541858aed16e6106c59e8371141a10143d58b2907661064075811916490706535856b038222cc000886b05de2c7c02b8b21150215ac163836916be0c420e0c68707220acc3468a81075a27d434a81c116521a3c32141c1963e015c5908b5f15b21b240cb8157055e151c54a866b038231621d9c57d0ad2137c59443ad8d0e2c7c1c8805713ea0acc15287a9075a144c54983b314d62a041dd89f5076629ac54083ad0a260a940bf81650d0e2c7c1c882b3174a1f4459083b912b50eee5948ad90ad20f2c56783bb054a1f421ddcb21054a23e41dd43cb854a1f444fa8a6b15020a945328b2916420c5447c83b90a9a153c3ad43bb84a623f461a8163054e2c940bb829713290ee647c8253016e2e221d9c3ad0a261ea41528687163e0e4402b89f505661a541858aed11222b6420d8b29167a0dc420c84df0afa03ac08c8b2481d710a407180ea875b05ec0b28b5a872327d43228b2286e30fd42a283f0859b0dc459142b3859a2ca400a800d164215ac59782b286e32a4c2374363963e015c5aa42cd859a1a541b18b1f0d3a1b24593436387062c9218fc015001a2cbc60742cd8a8e14b43438b1f16420acc594838316490ace20c8c0e855f2c840ab819713c230343354255964215a43b8819911fa30da128c3090fa223f44f040b38166167a08ec8e50bd6047210cc771085107d60fa802c842f1dec221420582fe1ea40608abe83eb037423b41f383fe1f620b6cb230a1605d40b6829700ae312a0e7c41d0a7105f60bf848f02f9069e75686f310b500ae0158043023106965be8e6f0dad05b659180570a1621da0a6c27b102e201a090cb1f04621e341464111858e0b52087c01505762b72084ca3d0d0503fe594808f0ae903ee2bc8287080616fa07cc4570d4d038640f86d0813b1ea41b94087860e2c9a03fc265164901de625831e809701dc00780e1197e0e3c37780d11b3e219c6d38b25102e292c1bb800b0df60ef40fc807f179a0a2407c8b2706be39bc2db85b30b5a2e846e88ae7104a39ec74884c900962c9c17a8ba10b5a16cc20d8b2503fe161c0b6810f010e2c9459382f50836161c0ff816d021e2e842948121090a04240288111013a03ec20882b3029a094a043c6a901fe114c5928b2705ea106c2c381ff02da043c6028051022211441288087092a211a07fc48506b60d5c5f48255092e12541a4404b8ad62c940ff8a4704c609740b08f4f1eee3b047d1804b164e2c940ff835b06ae2fa4523404b843a012c00e82c115b6069c0d28b2705ea106c7558ead08020e44320864507ea2c8c07f8109167a13dc43141a582be0b8c570404b84c609842778161164e0bd420d85ab009600ec1a68755036607c40fa83fd06e20ecc1998519058a0eec1dc414d8432167207cc0f9164a07fc2c38b0e82432c942c38b2703fe0d6c1ac83570bb60a6c04e40f9964a205c0ff828901f2097c52340f9801e038465f838f0dde03446cf88671b4e2c9440b8a4b06ee002c37d83bd03f20a2403f8ec100ee04847558509165218b4593835f1cde069473d8e910d363b3477181f301f2073c017814c83e73ddc7608b290c5a1c7c7558f4f164a07fc7d1890707aa291c13082650c76272c3db88bf1e76278c6e881f2839f07fc2698340829b2c945938077024203e459482f5029a07fc0098b9e829b053422a8b6717e505360ff834081f3139c59482f5102e07fc1448389133625241c3802f04a6172444b8b41183a053407c84d911be05dc4168a930afa07244a086a3058e1e0c216867a834b20946e88ae682432c9c17a841b164a07fc1bd840107f2036406b8b4c80ef003c0708cbf071e1bbc0688d9f10ce369c592881714960ddc00586fb077a07e4760807f03fe206c40a82891cb2200403b8e6f001e038465f838f0dde03446cf88671b4e2c9440b8a4b06ee39644008e7b00161bec1de81f91d8201fc40d8815051218b409085b70b6616b46e88ae71082132438f888b039d04864da8b27179a106c0708b25102e07fc14482051eee11042b58a470a620d0407c82330456252406c805102421c340d24205979a19043168ec100fe2c9440b81ff1b4e003c52580e1197e0e3c37780d11b3e219c00586fb051208142c38b0e80ef2ca4756856f0baa01dc28482171d5a2c940ff8b290baa15bc03b89bb0d363b343928e590b6e16cc2d6888b1ba22b9c4a881cf12723b5476b82af075a1ba210bc79d140a27ec7a78951155a0ddc1de81f90a123e8c7bb8dd1042e07cc44883171271073e7378e611cee39ec4208b2503fe3e8c7a78951039e0b344748855135e) (ReplayFast.packedGroup 6 0x18660f3804d00e5177e40b85de8c030fb43ae8b2b068117d61448a468bdf15a426741bf833606fa2f3c4ff166514962928b288bc31fb43f045d19cc618722e5c4e3052509b642f8f5b04d91716557898d12a916fe1c8891111d615b22d1c9b50e29158658f8cd30b8a15822cfc7f3164d10861a584208b3b1a1c40a8b6287cb034c1f2452d8a5a14bc28245799a8a0dc22bac2611885110e6aa84428ae710d41a5ce6f1ced0b7e16f8b950695047e58f841b1075032e58f80a900ae10a4065811e8acf12d433745619a8a0e3a00bcb27002e00543e88a448ab70a7c404455984020a7c402437186e22cfc33889810d5901de03b8b228a9b24445d7454985ea2c9a29dcb29058a15a462b45398b021614424452b9dd6136a294c53f13da0eec232c53d08c9136e766872507ae30fc7648c41120e3d8c7b284db14a623c449d8ede8a4b10143a74519963e334c42586ae89d72cfc3e682dc89b7217c3e144c992221f341c844978a26140c53844958af6259a1b0c36106d616aa1b0c36117d1123e1d68866860b2c9c18285e104a50afe15f8989130a0a32238c6ad122111966d2891088a72ccc4d7852a80df01bc13e445194aa22d440e4445964a369c29e8daf17690b7616e8b3f0ce226044ec4443840a357c3388d4513b110f6594885d15be28542ad42518df2094213cc3a3075a1bec43382788243048459140c182fe03021bac20506e910d6749869a88473a4c3ab44219d261322208ce910ead0fe641287088797209473e43c790021c221bbcdc706ed0eee6e38ae687731bb46ce43b38dda367a005c6ed001503460688d9c875b03446cf43a381a2002a1cfc4210d6d0e4621086b8871f10846cd4371871e1aca1a7c38f0ddd0b7616e86b286472c8c0b2817f02f62a4c30041c5880a0712158c2b10c310c764ae8728861f05fc3324191952606420ecc30703b103e60ce80f885f32b1c58f42ef88e22c9215bca93129d05ce0fd8172832710ec2f3417d81ae064a087c17902f90046008810e818b27cc06242b393d20f1a14ec1fb0e6d00c606c803083bf223c0ef428b939223544d142818f2a1e4c506424785d61bb412341cb8dda0bac0e58dd106462d0c12342518df6094213ccb43064509465968322848f367c433420d964a369c29e86fc840b0b74377412f964a369c29e812e8397002c6cf86fa837313dc1a641af86f21e120d0c289044500ae015827c83270df40d040eb963e106c1b14009964e2c8400485b70d0e2c7c20d868d0d1e10d45e6869501d609cc248880d053e191431f8b230a260c6c6048c590322064c21a8b1f0836191459182a50fa20d8c5924193967a0d34021827d02d22c920c8c31b0a262c8c0eb8b79129d03ae00485b70d2a1a1c346868f086a150429680eb0c8a2c8a075cb1f08363024075893505d103ae58f80570836260c034811501d624d40bf82c7141a220a075c58b0c7e2a0428988b501d62cf4326834c826b17c43e840c785ea2dba004c687163e00243498135099a26b40288bf3054a09ec594868d0d1e042a004c0090d2604d4266854f0a5e152c34a8687163e106c1b8827b165213ac063868d0d1e10d45e68af3164a2c840d78b2908322c7c20d811902c226f4566819102920a7c0c98b29085a250c2fc8612832711944b6839f10de10f41a8831d0bde06e40c941af957e1ea4085419381362eb20c8cb1f074605220c7cb2308de1d0435181af1201052655988dc826b1a1c58f841b0d1a1a3c21a869506160c1c519830906062c8c2b58057130629945358115150203ac13982a504a602a459240eb86162c8458f893511060b1c12880a91649031e3438b1f08361a3434784350d2a031c2b58135061628cc2b98309060629a45358b2306362a044c18b21022a03ac49a8883058e09440548b24826b031c343868d0d1e10d434a827b099a2ca409a8b1f0836015c4c180690fee09cc152842f1642066459280bf16b504d63228b2281d709cc152825301522c92063c68d0d1e10d45798307088213340e8852f135a0e1c59180c70e76290c1a780811641031e0638a531642138c0b0847c818f110418381d116461cec21a834f01022c82004cb2701d616dc159869500121a6434e830713fe031c3cb8491164a00041458b210ad611040b08081050a13fc2798c50818f00245e788dc8103138c3bd84d8801303ac2db8b27060e110400481d11645002657980eb0b6e2c9c58f814905660c1c0408695164a0024497899d132e1ee4594897d13a219f2004c2a90302061c58f8b270b6e1b246008027146a27fc20d8b290a7614bc2a789bd081a20ec4be80090d2209e433e8bc70136083413e896d10de04d45e480c709e60be414040818d1a27d434a8af3056603ac5928205048e2c9c2db86c9165205243fb85b708821a543648b2903a22c7c20d883b146a26f452f8c010a9e26b4297853b004e09cc1508193031e064412988cb11a22a0453e8a5d03960a7c5e18889053a02020e5c59b039605dc00285ab11010a760ac864b01ba11f2123cb27163e16dc152830f1641081659086a10d3e10d44978b2502922c7c0758b2705662bcc54982ef040a2bdc152829c840b138c21a8441000209cc24886650e82081412383b302c628dc48a85cb08fa2ca415b888515a200642d5895e85df138c22085b710561dec4d685e6853b))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca41008b250f2e28242238449164e0dec3a780a90c3e32fc42584fd1dd63b047a78183030e0aac3e4851d00be351472c8da710e60e8c37e8371091e1c047bb87971f463ab46698205071e07e46d785090ce637444f641a3865e3964380832d0b861c6c6a28509040a28744e18ecd0e4a0f5c32d87b10345038646380e0865b0624196432f96520dec23684010a361294212879f0136068c172858f051a1b6438a40a98cba02a44a3405f96520dec16284ef08020bd438784a5065e0f6c02f8667066519ce7378b271d5a39843598e771d9a1a6c3928b1681530dec32e83f3015106b60d6892c8ce302bc46e465b9e9e198428e8b148c272ca42958b210be20dec05788170c260c0c3a786871015184e59480af102e09ec405452b815e1a4c62640a981520e0c3708a1f0ce513ae6d38671164911a61b48a9a840b334c16e8b1f1096288c091c205091e048c0f58d43071e111215ac48f04f22d0c397424f8be22d54129423f8f2620320c6cc2f04f9048e5888444815f01845938b2100eb0c1c2db80ae80c301843cb8b25111601d2070cb29118a10041628c390d9501de58f80cf024501d603088030f2a1e4c14f805b164e01d408581df0d7606342ef86df163e106c067812a80eb01846e886f1040a1dac6ab8d5f09d6123c5a18e6f0f261e545068a6d1a8a27645928da7164207ac5888daf0da62d1c3cb8a7d1e7629fc540827903f22c9c7bb8fa31006080414f881700b62ca4756837b0ad2142421a82b500c2374437882050ed6355c6af84eb091e2d0c73787930f2a28345368d4513b22c946d38b2103d62c446d786d3168e2c9c756843504f207e4284879716520dec53e85f11e7629fc7a78f771f46200c14f805b0a26093c03b816908d2208c36f80e11cb2398473b87670daa281c11f807500021e14760861280eb08146af84eb091e2d0c7378b47164e3ab421a827903f214243cb8b2906f62c942f881eb1e9e3ddc7d18da70f26281c145823f000210141f7878500e911a62f88b27163e11a43e880d7026911a65938b1f0836144c1bd81eb1e9e3ddc7d18b3d0056234c06780d901ae32fc246814b07d63b0457a8eeb0dad0ad631f89fb0a8624143ab82a1031a39647608e611cee0ad441988230dbe1d9c36a42b593f62ca42b4837b1d5a17c479d81eb164e3d3c58f875d0836005418182bd056a11fc4ed88b511a611a465f898b0296196c57a83271d6a0fac295412b82560c9a234cb1f16521014067811f08d11b560c686d48ecf3d3c4d489b111723bac3618e8511991b5640b87b10da90386594837b118a231c3ab80e108262d7a3aecb1f0cba03ac1294757965215a427782c50802146c38782f5116a0f6c228803b066503a60748b648eab231c446474f963e197409a8a868e4f2c7c20d87d101ae1c9a39dcead13851cde16382c50efd1ca659b842289b731043c384da8e4f018c08a464f860e0742313c3b712aa2aba30fc7850d91184e7378b2705ea39647308e7706120c0c3af828b1dd608146af84eb076607ac4ec8b110bca2d0c5a387091d5a10d479d823f0be2136c3e88eb5014a167c59b4075851608146af84eb076607ac4ec8b110bca2d0c7378b47164e1c2475684351652212c5d086130be22ca42b48f3b040a357c27583b303d6276458885e5168639bc5a38b271d5a10d45d08ec107b20efc77584db1d6a2bd40a58075197d184e313823e851726a4309423f9e761c24756884b102e32fc30f864f0296283411f8af51d6a0a2c620407586d21c9c03a8093057a12843af825300da0c4a393ce6f164e167c59b8e771cc2396416284ef0f3104d6075813485173bac4d4828a8c272244145448d8ad22e2a030cb27102e016c37f806116fe2c8424687271649123614f881716fe1bfc5938b1f0836201c2db868d0d1e150c31f802b1649018640b8bc116422c9c58f841b053e205c02d87290d2a24ac19380610e4e2c92030c68d0d1e1a4c34a8b2708361234266827b07e228ac030838501de2ef43094729902e201a37fc695100d184e5948655102e042c15286ff085e184c2fd804e8e4f03ac2f887d08e2b21944b5402b963e144c0c88bfd069a05a401540c78836031a05ac0b515a5160e1508275163d107e2c1841f17d91c3e162856900e9104e5948413011a1292386cb4708691ace730857284d73d3c7558f3b1d8228744e18ecd1dc61acc4838b37117e39dc3db8e611ec63d944f684bf14a209aa218c549086119c65888670834706b40d146f199aa1bc4669470986ca042a37cc88f14d91bde155859e8ddf05d428580768ddb23ac2cf46e9982e201a2b9c3cb0ae5177e4da85de847f3d8c7b28a490a3a293c11f46d39ba219aa33cc739138619e20d1c1a30da5146e59482c50ad20e92252cb29058a15a41ce449d893a129403b4123963e029c091851a88ff23f423f46d79d6a136a269c9fb09a629a2363cb2104a61dec41446c59502138c53545618886158235cc91d157d158665f85608d6f32fc42583748d672ca4755862d1d6a2c2a015c06900551ac65928da70a7a2cea353c5b715591a8e2b583a88d373b8c61f83b712e11a46387851d0e2e1b0a21ac9c3107e10d2341c53d11b519e676688c3106919c66d7866b8a7a27b2332c2c5066519365a5890c8c971a745624647812e203a321cb2109c61dc230fc8170c8d) (q (ReplayFast.packedGroup 6 0x287403d88e910aa0fcc2cf815d15da15ac14285ab0aaa099c2c088f705220394003407b8cbe0aa45908ec11eee10647d189510c5a16bc79d89c31d9a3b8c48388bf1eb61d0c41a8f6f1ec63d945248a97149e00e4576856b18361554540846715fe0a0416a807b102620643ee426b96420da412988fd007a13bc15d82fb06b20d6c1ed815d116a18c4111423f964217c412982bd047e2254627423f8b6e2c845368a811711083e07781af03be1274185868708ba258207ac5af164a2c84593823f1cb201d47bb846906d235144398dd10be23b0424e8f4f035e10647d1862d1dd63cec10780f50a0a0cdc20d8eab19a60b7413580d3041602944e58955056a39ba135c36909ad03d610785af164a2c84593823f1cb201d47bb846906d237446a288730be23b0424e8f4f035e10647d1862d1dd63cec1818b950fa2187c3c2875f1062029475589cb12aa39bc15a82dd19a603d42ec420f8b5e2c945908b27047e396403a8f7708d20da46a28873074637442f881eb093a06bc20c8fa301de18b47758187030206243fc820f01de06bc5928b21164e08fc72c80751eee11a46e885f103d6351424e84191f4618b4775830b06061f4430f8e6f04d61e4c15887a705d50ac643983a3031206043fc8da70dfa126475585af056109ae22e8708841f141420d8cd3041e0b741d686fb0bca12645a183c71b4e36bc4f68e610796108419b826b1cdd0cde1f2848c8563123c5a183c70a120ac40c4818703fa083a158cdaf13da09aa11fc46906d217c42048431047e20c406984470c0e0cdc2f8854905f60aec558420f99a60b7458889d91aae1a1c158820e84d73cec760871f07ae3d3c755826b0e1a0fcc766860d163112760d7841911162c9219fcb7505d50a6640c8a7f11fd03be58f80cf164a0a5c593841b00ae0c9c0778b21026a11a4516426783fe15ac57241b3961206ca0d7c2990f261e5450687971f462f641008b250cb225445938b2100ea35141408a7f14f206bc6ab84a50f2106be75685af06d214ec72c8b291ba221cc1d1837b0be2048c66982dd075a1bec24c886716860f1c28481af1e9e3b0403a8f7703d63bac4ec84eb0d6639841338eb50d0e11746278c4d0002208c73782530f0a39dc052808d06262cdc42680ab0b6a25541ca87fb0e0a19fa14cc659102e2f02133cf3b09b508a61618298835f16bc2f8807506d2158c2b4837b080a10ec28583790a5606bc3af861f04a61e5c00485b3014a0c4c25985ef0eca12b448f819504d2099c49f84e904522ccc24e8415067e0fd229dcb2906f61d5c29d88fc8cb32c9c594837b163e033c6248b25026a2c82074c0e9114516be32c8b2113c616bc3338b27164a12ac2c78b1f019e106c02b8297113e02ac1948925015229a2107c82d041d199e32c8b21164a205c53e843d164e199c1408b1e8b5f16bc33888a5114e281c5df4671964e1964594837b0b5e0c2c6248b1f102e29f414045af8cb2278c53e8a6a86eb0dd459f4517952629c2015cb1f052e106c02b802a867705a41b4875f06b60d6417a8513189a0a7c2d781d704b2065c19d826915a6145a333c29706f6048c624819702de0adc4f34665977628b232dc4ef0cc919665908075164d189e36e8eb68c3b0004503461386060c243ae45ef809a1bbc14f8c4c80ab0154377458f86ca12ac32c45518b6607362c281cc8a570de43af857088c31f4c3888690841b0dec2f740618d26205c62980611011002e005820c88bb017c4b944238f120f6a140cbc1050229b214cc46108ba0a621a5c34b084512ce3228ac509662ba228dcceb0e3233a2255c793177d12964fb8aca88c71f443a9407f9b7a01fc6dd4023804600842cf445f8302060c2e1418b8312062c2e143f38032006c2cf43339cb2243430e8422865f241c7d18ad6847f1024217823e82132a1453b8108865b1dbc53842b1964a07fc02f8b250b0e2c3c3cb80af102e2032035c06b160d08fe2a483ee840b10bc0c9405f840a017c34780af03be281c46e4205815e31320d6c353152d069e29f866a834b26a41f940a9964e2c7c20d82970349017e40b80af00be16dc11f805b164e02a43ca8b25141a069c34a86870d1e2c7c2a18a6908360a5c0d28b20834f02bc62641a5826a00aa0d1c1a51d69048e1c18a8e815302bc46e405f80be1a343ca80af102e202a02fc1a3040a117c2318e6f164e14ac7758ec11d5a2ca4057881706f6110422384491eee187c5908cbf03d60d3c1d1833304021e5c3c98551164a28343a786f510961a1c0548a9319a6355c35b86af167e048c1d988670df60ef40fc85091ba206b42208dd11d5a1bd45498d571652111c59384490c3e1adc59f83b310ce32fc1a783a30df60ef40fc850910961e5c7d18da7164a2c847bb8e6f1dd6061c155805f1cb235141588e610d6639dc766869b0e4a241c1ea84ab11e2052c0d28eb5174e189c0d341ad89d60cb41978b47086a170c72c8ecd1cc21c9473b8b371d6a2e9c0d6866086672c9c3098b24840b2ca41028b270c262c92102c2010f2e28220d1c52b165219c41008797164a28241bd84470892068c3438b210e9e2c9a0d1c6711e7614ac59081eb04022ca43cb837b0aa22824224844709fa3ddc7d18b251dd63b0475680af102e2c9c737874f0c3e32fc054834f19a60e8c35b8b3f075a123c37d81a3102e) (ReplayFast.packedGroup 6 0xb56488872d14ad0abe3588aae84372da428d81e8802b086c6a280148177138c0b0857b051202ea053c4f9014d0a3e37283d711e61d1439f8f4305171efc2f0421b8cd62c9207fc37b03250326594837d01fd029e07a84e308e6113c06f81610af605f43bd8253006228a42d580a7012a086c13f80c909510a0e39f850684d32da419d42558766219a123c5c3166d072e52b81ca84532c9c58f80170eb9086655783588397170c557413d94b63dbc2e7872111e60f5c7a1830f1eae224a093c41f06e1047e7bb85ce812709a4211408d8ad22e72042c61704d60f3203dc33d0b3d01de72c890d1d6a3b2415d890707aa1ce413c838d047e173c7b78b4f11e630f476b83b70b8a1b92030cf3b06b5012679d82d4800f001c22085b70c9e2c9a003c049000e163c592800700922c845938b1f00ae0a5c06782f9015202ac44881df06522384030827280db2c7c067811e809301242208b2916422c9c1bd80770126012422484470f0a0da442688fd00da02142264077965201245908b2706f601dc093800716421a746268823009227ec59485af164e224418b895114da29fc49c8ead0c8a072c4e4837b088e2ef42098e59048e37445a183c70a120bac0f58d571a8a2c941c18cd313b213ac35987211cde398473b808d03321d7c21d8f4f089215a47bb8f3b0f0a315c42683131d82116c1ca80ab0f8a143c1cd892f0e7209e41a3823f0b9e3dbc52d83d11d923ad459b807b12a901de03b8b290ad20da462b88fc824f012458f8b2116522c941c188fd06d22c9a074ceb501970e9c7b18f650982086203bc229164101265908b2700ea001c024869d00c212ac1454049964a2c842d78b27163e03a4271830d00ee09545938b2101d2066c2d78643164a032c58f830d0a06138c14b805716522f9c336827d02de0a0c147804915ee0b9c1b3836b057a15a41c085b108fe04f444e40e9964a2c9c5908b290b5e15a403b812706f603a2093cb251652001c2d78b271122049a03bcb1f052e015c03b4219856a0f5c76482bb120e296c39f83a704f23d941a38a53047e24ec1a14127963e0a5c02b8b210836033c08f811904fa05a40c882191642065c5368a69150227d409342198656086212acb290ad22c8401080e9055e0e02094cf3b0036007c2578a97071d049e1bd8b1f019e106c2b4805716420be41938127025210a40ae82550916018c25d84b515a6154a074cb29058603a2218c75111ae09f21acc7211d6a0f5c49486f30e72241c44c42d585aa1fb42e7823f06b20d1a20fc7cd157110264c683e5847e272c46c43cf847e0d1a1e6c23f07190e9e15a8ec907ae0aec1d343ad9d92117c57d437585ba1f341ba43a78e72241c571435b9e860d6a197c71f0f8a0f5c19743a3816209ca1cfc8d9047d0e3e7a782fb15c50d6e79d82d50fda173c11f838d06b3147c1abc73f05f6126c7a7434391e6173c7a187ec867f3d0c16a433b879a3b841e743379dbe188218ec7471ed90c3e42f873c85f722fc39e42d5917e3d7215dcecf1dc90ad6766872285633b34772429187461bf2140c3a30df509e67d186e684d73e8c375423f9f461cd2113c61b164d03060bd80c084471a24145420f83f6298a105c70f165106be2d9841e82e7191c59441238dde2c8a07dc5a316510336066836081f305ec1874015802a0e7a07ac4e501f503be10180f8814b10fc0b9403d8e1a2c9a00ac371071d001e76080f51ba206bc0778b250b6e2c9c7bb8ba1093a3d3c20c8fa306ca18b477585af1e76077c5908d45067e07ac439848f168609e473781f9002a03bc07a85b71a8a21cc19f8dd1035e09e42478b43164a2c840fc8e6f1d823ddc5d0849d1e9e10643168eeb0b5e3cec154800701a6213c72c8a1d007a001c06980ef01ea2c945938b2106d2083c2f88ba1093a048c314842500f500f675585090e3e0f5c01e802307e6167c0ae82850116099a01ec20b16423e8c4e18ecd1dc6241c45f8f5b0e8620d47b78f63152e00e42b5828502c2022c0418c1b044e11645fc4015802a3aac284871f07ae088c069820b014a00f450e8b471cb213ac52f8cd313b2355c5498acb17522382111c5af1e763bac0d7862d01de03d42db8d4510e60cfc6e88279091e2d0c5928b2716420da40fc80151d56142438f83d71cde083c2f88f77174212747a784191f4623f41298921109e396450e803d00320a140b0809104cd00f679d89cb12aa19e200ac0ef01ea16dc6a28873067e37440d7836503be09e42478b43164a2c9c59081f91cde083c2d785f103d63ddc5d0849d1e9e10647d1862d1dd63cec202812319a608fc00a80d304160294189803d16ee25540558e59084a28745c1871f07ae088c73b8e6109d627646ab8a93036a2d6a11fc5af164a03bc07a8b21035e2c9c0ef8369047d088e79d89cb12aa1ce459b88350822254a03dc1890302061c343805f068500f62d785b7164213bc01e8409002a2e842b4808d058a196c40b83a706ae0d741ed8b7f050211443a8815d0ee21e4c45788c70a66134c111895d063a0a0c19d4007855203bc07a85b71a8a21cc19f8dd1035e09e42478b43164a2c9c590836903f239bc760820f0b5e17c42d98ba10b5a12747a784190c5a3bac79d88fd04a624843a88007035e03bc59280f5164e2c841b485af03be08fa003ceab0a121c7c1eb826b1cb2))) (q (ReplayFast.packedGroup 6 0x107c72c8239164106ee02d8bfc833b272c28e807105122e4a0a9c289037504c61ae8422821f2c8c00685b71461043601e83771385029e48b8b37014e113c42c40a39e7600f473087c51cee241c0248a5b1e861cfc47982791d920d1c75a823f166e173c1f980a281bf150c32240bb94a6215a053ce591cc239dc228406f90ae2abc52b857705a90186098859704f9004e32f84c6801b2c8c5938061002601bc5908379060e10e427d8c070af6138c2cc808108e6003459285dd014e02ec2c48b1e802701840378013155a2c92009c061088201bc5938c07002609145904013963e2c84593841b00de0dec03083071646301c5138013164a11042e582c3058e2a4c06f824d09c615ec0ff855d02fa2bfc3bd89f502a62a8444882890986043c2488a1105962c72009c0f501be11042e584e302c2106c1bd8307063a0bc40de801304061d340ce827f0102043443a85e6837b0fdc1c981bd16490c7620d865d0a19091606f84e302c22c8c416857b08ee2024161837304830a2427181610402277449e8b25186216aa037c24500c22c8412684410b9603742718b2300de20b4343856b164a07fc267894902a60a244044153964205842ca406f80c209145938b2100de138c220830710562bb44a48c1080df3aac65f834f1b2203442bc88671ba22d0c1288b231b3235546a286ad164200541fc8509165218b40378e590d661c84730824500c211042e582c7064a269c48c85151e9e093458f84e319aa15ac79d8b27164a369c17c853d0a62133c4868ec10b0a3ad43e28ec907360f4452d873f060e25241e1887513ae04dc737835b0dca0cdc7a18f570fda02147b5831d0a3a117c3ef83c480df2c84122801100c22c9c22085cb064a093406e856b164a14c426781ff163e11042b5841b12920e1c1f1802f085e085c0a9822f0492090458988f5005201ba192ceab197e0d3c6c880d10af2219c6e88b4304a22c8c6cc8d551a8a1ab4590801507f2142466a8b291e763bac19a8b21048a00442788b2706be2c8c0308441060e2a4c58f841b1dd63aac65f834f1b2203442bc8867168609446cc8d551a8a1ab400a83f90a123d3c2e582c7049a03740b08cd50ad62ca479d8b251b4e0be429e81ff0a62133c2af8e631d822bfc2c28389070e25242b9862d0e3e21d43e283d7026e0cec483817717ba08bc52d8aa7051209fc589873f15de1df404d832507e22cdc34a8eb51d9223cc7a18f570fda02147b58f6514a626d428a81b10f410cd672c8e610d6618b439083d7165218b44da8e591e9e091403084411642172c1638d55197e35143568eab1e7636445918b251b4e0be429e81ff121a3b043da8eb50f8a1454764890711e6296c7a1873f1eae1fb40428f6b063a14743a2851b0fbe0cd2228c90d166e1bb43114131963e04c4493441f9cc239bc73b841e889f0aac0c58614886b3d3c79d8f6b063a18343a283f306ba2934372424580c209145938b21164a10e422784fb09c60c1c26c819f04090f966c8890d07ca2cda20ec77b005d0f96011818b07c909165918b2100c227d4549824d154211042e582c701ba2c945768009165224744da81df0a2a1074594891d0f561ea45598491141a0b2c122441d89861f6c523809b0b56000c3d0441384ca17d21c6c231031e107455240619646104c5928061041a27ec32240619aaa32fc6a286ad16422ca44da862d1d562c8c2098b2509462a4c7a7834f1b2203442bc88670502366422283bd1b4e36bc29e8f771e762c9c760845116ce2464448869316d633544d18e6f03f229fc17389c7137e14245d7871f168e10d46e887c505f20e6c57a8eb51d920f440308a5b066e1cfc372827906b60e3472c823f118e173c7b7846108b61b0a228ceeb1ba2114222dc8150d5511462098b251d82355465f8d450d5a2c84594862d1d562c8c2518f4f069e3644068857910ce0a046cc8445077a369c6d7853d1eee3cec4f683f90a121c7c226832f174e3d8c7b28eb514a212fc57786b115e911366c88cbf0af236646d38daf164a14f44f68eab069e03444338445007a39ba1adcd5506b62c8a13bc9c3086a008c1f9827713d90cf665f833c85cf35545918cbf1642351435682e688533cec15a86e507ae30f439f8f4305061fb47ab87450fc23b5476b83b71ed626344e5430f997e0c3a211c03b0cb50c3e58f8cd3061d107e6c88cbf166e03f40c580f70c2a23ac37b44178bd223944314335866a1b92209ca6f16450f9657786b0879b32fc28c43b399d633a4475871312a909b61e2826c874f29e45448b6a86a72abc16acd910c1a0d4c16a43959e762ca4755803d1d6a0ad476483d70576241c0308a5b11e61cfc76a8ed7076e09e44c983e507190e3e5c1842106be20f21bec50917063aac01183f314b10dde6c8802307e6062c13b8aef0a990d6e557802307e6062c57782770db633ac67488eb0e26255219cc869067209ca1acc5bd05190b9e6a282e686873ad43908ba6867b2c7c669884b01ed0cee278816105fa16dc0ff856b01de085c32e8031082e16ac6128b3286572ed42328376802b3354294801519d633a447587130ad90ca64a4802c851f3d3c79d8ec10c5a0ad41474245885a091218bc2610e650c4e395813c85cf32fc1738910861f212c19a42f9964a14f46d38d91197e1ac452b82e78f9e0e442df81890c29) (q (ReplayFast.packedGroup 6 0x2c9c58f841b0ad6003402b80471642058459281ff0be2184c02783f5023203c40308eab1d5a0e5c10f80cd037226ba030ce6f1cb22c9429e80b7014237446c88cd51a8a0b746cc800d164e2c7c02b841b1642369c6d789ed1cc239dc760856b02c207fc14b81bd197e0d3c06888671686287409b849903f2011c77585b71eee3d3c79d850904ee091415a80fd07ae086c1c8404f801a2c9c58f8057016e15ac590816108362c940ff8297037a17c429e8e6f1cb202846e88cbf069e36440688cd51a8a0b744338b43143a04dc24c81f91b3207ac0238eeb0b6e3ddc2d985ad1e9e3cec06b80d90cba23f43548ec10b02013c3168da71b5e27b41c78e610e3e39dc1eb80a31d560af423b84e902760ed41c886b101fa0ccc0658eb7155e30ac61288f6809f02dc592856b03fe2c7c06c80d711fa1aa42c080a117423b040068b210be219745938161197e0d3c6c881371ba2396424c80d119aa351416e8867168607e46cc81eb008e3bac2db8f770b6616b47a78b291d5a0af4284847709d204ec1da81a701d21ac2023c0a10b6e2e842d985ad164e2c7c20d856b001a1a4c4d483e707d62244590816100c2066402780470bf62c940ff802b0cae25e411985ab019a14040738a73018602f4540847a80c302dc0508b2102c20fac1f389a90d262e842d985ad164e2c7c20d856b001a015c592829703fe093c08c8c59022a111c35489210b0209241198751148e2c4c144809b0d9e01842b3813881773d3c79d82b50dca0e6c5a28a5b00921cfc7a18279066e0d1c76a84091dad02865938b1f016e028412d800d16420bfc0d28b248143096c0068b21164e028409a8b2481432c9c0068b2100ea02843168e5904b62c7c6e88f771a8a106c05d800d163e0a045908199009e17ec59380b700ea02844da825b02c2106c2b5869311222c940ff802b0cae25e41198bb3090d02ee775850d1d8202ec6d3428184b602dc0068b21164e2c940d2cb1f08360d8c26b40a185022c9c0068b2104b6028409a8b2481431a4c12d8b27016e2ca41bd81a51642058458f841b0ad600340508199009e17ec59281ff098a0b0c32b40a1963e2ca4050817d1649028605b8b1f001a2c84593807504b6106c5948c1911fa028415e8b89150229b2161c23312f1096e05b8b1f001a2c8406b80d909ae2c9205dccbf069e364409b849901a2335416e8867168607e475585091cde28746cc80b7164e36bc13b825b1cc239dc7a78e6f164e3cec19783951ec63d9459b84c101750a06593800d016e2ca4140830306120284224861316490a0605b8b2906f62c9c58f841b0a1a035c06c848d164909fe6c8853f0655096e16e8d991b5e27b403f411389de0584593841b05ea2c9414b805704b6078c12f81690b72057c3378113184a0644143887b147221bc5ef83510a22212212dc27d04b61fc2134cf3b152e0b8c09e425b964e0f6c13e80c301cd08e611c8b28816f003458f8b25052e2c9c02b856b03fe2c840b085f1083606f44fa807504b6066431f8513032205a42a886130eba256c1a68bfd088e02dc13e829316920d9c1b581ab18a1096e0068b2716422c942b581ff00ea27d458f805702c20a5c20d81bd0be2184c05f863e847311d416183a4837b17ac4728116826f0344140410f87fa1df44d78c24802b3d3c79d803d0f8a241c52d873f0ad6028c13c82a9068e06741cf400d964600340878029197e0d3c6c880d10af2219c6e88b4304a236646aa80150d0e20b42db880916423514356812911162c9200ac10f002a222c59241298ad60584576828900e221a47bb8dd11e9e19144fc8223164a369c0258eeb0a7a36bc0af8cd31d8227b42cf82f907f2398c1e5842104b63aac7378af5048900a64fd8bab0c89005666a8b1f021e15ac65f834f1b2203442bc88671ba22d0c128800d1e762c9c6cc8b231e9e2c9429e81ff04fe3ddc3228a9313f227dc20d86a90b1a3b045908da71b5e27b400a83f9136a00a477581291e762c8c006810f164a09fc5498b27163e106c2b581ff0d5219144fb89f90b1a3b045908015136a00a4775862d197e0d3c6c880d10af2219c6e88b4304a214f46cc8da71b5e27b41fc82391cb239841e584210e3e0f5c0b083170b5a16cc7bb8f4f19aa355473781bd06961f1406589071d6e296c39f8279068e08fc2e78f6f1ec612dc54b813700060fcc357835282533aac28482e7089a295c0658eb515e900a60b081ff0ad60e9c4488b6b12322c3453f82c7025208cc115822f005104a6523821f0512026c1cc8809184e19f200acdd1164a14f46c88cbf0af23664006810f04fe2e847608b211b4e36bc4f68f771e9e33541a780d110ce2d0c1288b271d5a1d5c72c83c70a120b2c592810f03fe09fc0068ba11d822c840b08b29062e2c9c3ab8ead164615ac5498f770a7a33546e88d55197e22445b58d45161a2a0431986ad01ba0be47378da7069e3644068857904a2219c5a18e59078e14245918d991aaa1ab400a86b3056a39840f78cd5163e3cec73b83e506b63ad437286f305760e6c5a2804902523d0c2cf826904f90b2e77580e905ce295a10dc21b0145096e79d82391cb2243419980cb0c4d03a67318f3b1d5a1d5c2b9890d01d100a61f5889116d600a4586863301ba096a13fc5b7001909167a78f3b007a03a20decd91197e15e46cc8daf13da) (ReplayFast.packedGroup 6 0x28e0518e6f197e0d3c6c880d106e2219c5a18b250a7a36646d38daf13da2d1c59382f506be270c2088eab15ea0dec20086b117ae288a051c7c5120e296c39f8279068e08fc2e78f6f0192067440d877480df2c9c1af8e6f069e3644068837110ce2d0c592853d1b32369c6d789ed168e07ac35686b115ea10443e2890704a21c6c5c181611e9e3cec306813d1d923ad475b8eab139a0c5c0898cd2809f2e4c3d18289016d00de593800d002a2c8459484ef02c215ac1bd8401009e082c11c8199006e06da024c9b511d221544aa845305121dd200ac0e7164a07fc29e806f002a39640238e6f164e003465f834f1b2204dc068862d0b6e37447bb8b6709323bac590816103d6369c09780a31686355c0fc8a1d024e36646d789ed071e02ec18b8eab04ee35143568048817739bc72c8b250a7a039c00a806f008e374400685b70d0e2c846d38d91197e0d3c59381370932028c6ab81271b3236bc4f68e611cee03440978b4303f228741c781eb16ce3bac7bb89b51e9e3cec7608d450d5a1ac409a833301963adc1878aaf00961dd44aa406f997e0d3c6c881371cb2039c00a8dd10932011c34385b71eee2ca459281ff0a7a3ab47378b27001a03447608b2102c207ac18b8da7025e2d0c0fc8a1d0a12028c6ab81271b3236bc4f682771cc20ad473b806f1dd626a44488d450d5a1ac409a84831d6a3b2415d80bb061e2abc0258e8512aa22f4108406f9cc239dc7a78f3b00de0912051cdd1197e0d3c6c880d1025e2d0c34385b7005220b44048d45001e012c6cc8a23025101be59b83d707e6117c0f480a28093364448880a11d6a3d3c7378b271e761c841eb8929120e296c024873f1e8609e447983470de608fc2e7806f1edd039e5938e59197e0d3c6c8813701a2005402380e71a8a0dc443387011ba22d0c0fc8e6f143a003459081eb1b322c942db8a311aae1ab4294838f1cc23ddc2d985ad0be215042a3856b0d0e05844fa89b510963d3c79d862d03be041c7758da70d6218fc57a83330a2603c4523826304ca18ec0ce813b164e291c06682630ad6057c3ed8d9106e23664356852915ea0584074834f026e03444338701168607e47378a1d071e14f479d831710f230ac1cc87d1155e0a4c75b84e91252114c4838415027a1a1409c413b80e230ac75582188273334c39540f18d0e0a242618809092217dc62986df0d55039e592801516420584594857b0a8e03a47568e5901ce28c40068b2103d6364465f80151a8a0dc46cc8d570d5a14fc59286d31cc239bc73b8dd1165205842a38317164e011c2d685b3026a3ad4358834f01a2219c13f8a1d04ee04dc38081f90a123ddc7a78f3b0b263bac76082b51d920f5c15d890714b61cfc07883f3155e1b9461e8f4305063d5c3f687450b9e284c28f84bd0c7903c60b08f3b152e09a409e81e304be05a433784bb096a284c56940e984ba3092073c5b7002901be7b18f65097e1304529806e802b00540ff8b24816f026c3ed40159cb2011c7a78e6f164e003479d8cbf069e364409b80d1016e15ac3438b2102c207ac03a8f77027226d431681071dd6374424c8d4506e236644338b4303f22874592853d0be2039c760871f07ae369c6d789ed002a3aac50480e901e20cba09cce6f1cb2003459081eb1b2232fc1a78b27016e01d45948a0913f619146ab81271b3235143568dd10a52398473b80d110ce09fc50e853f1d5a09dc09b870103f2142405e84b11eee05842b58b25062e16042c28ec100c22cdc75a8ec9057602ec15741078d12190205bc047020e003459381df16ce3bac4fa856b12a21a1c31689b51cb2212c7a78e6f1e7632fc1a78d91026e0344590816103d601d47bb86451aae351417586ad1b32219c29f827f0e0207e450e8b251b4e14f44888baf1ba20284730838f069604ec72c800d164a17c429e8b2700ea3ddc775855102723aac05b413b99a60c3c75b8929120e04ec3d487ab092228342fb85fd128a25e428e825f027a1cac130859e827718b449489071ba214f4593800d008e01d47bb81eb13ea2bcc72c884b1e9e39bc79d8d91197e1ae42ce8ac9158616d40648312827305841bd860f017a05f431780d911fa1f4415e847713820bc427483971761041e7568b29008e39647a78e6f164e003479d8cbf069e364409b80d11d822c9429e89f50b263bac590816103d601d42f883171eee19146ab81271b32219c3808d450d5a14fc13f81f9143a14246e886d304ee398473b8da70d6204d475a8ec90576241c52d8429061e2abc14b860f020e0bbc2cf41359b222cdc326802303de1ac207ece591cde2c9c6c887451daa3b5c1db83b1131a07bc4aa807f059d03c64da800d1ec6067422c89450eea17ec0d040e99cde32fc1a78d9101a20dc44338b43143a36640b0856b164e02f450484b1062e111c2c085850c5e018451184110a522dc2073c1610ad614245c1837d1d560a1c25883170b02161403040c9936a05842b58461033a197c38e84130ee902f614384ed0806159205bcf3b1d821c7c1eb8f4f0f8a241c52d873f1cde2c9c0508a571d6a3b24479828f1e862abc7ab87ed1d06117c21a87e0814339bc1dd87eb01f901ee557807b061d01862cf88f704de3092023cb1f164e00340238b2516420bfc00885f10eb9013e5948757058a100406488fc808f02845d085b30b5a)))) (q (q (ReplayFast.packedGroup 6 0x2d3c7b78085009e3d143a2856b0f8e005437281850712185428a80f7039500960138e59197e0d3c6c8813701a204bc3808b250a7a369c00685a91e9e2c842b784b10b0a1604760804703d637445a183c7004a2c7c031884b1b5e27b473083cb084201145908075008d01167bb8e6f008a355c1e680370d62028419982b513723bac0b080bd062e01845578eb7174e3b543168ead00ed01164f18a7d0a2d00965908b25008e009c3ce800d052e05f401284b10b0a10cc2b78094804b00944dc8044804b279c3e8802500fa0ada023cb25004e0dec76084331cb232fc1a78d91026e034409787010a7a369c00689e3164635542bc8963152624dc0c28d991dd6279c30a84451b5e09ec1e38045163e334c19e882d175e39bc3fe8e61143a198414684211cee1c7c1548dd11a8a089c52b834b00f63adc5d384b91eed01161bd841b02fa143406c808c804f003404e8b21004e011c5908027164a07342b78af3001a02545188af30ade073404a89b300ae07340be829708360dec2b78161017a17c407483170c5e1f44223892105e2011459984f703da2f6c1a64047964a374429e8da71b22018c6d789ed163e164c775884b19a607ac7608af3001a396403a8f771462355c6a2830f008e028c756409d965226d40ef86111749011e00685a91e9e39647308cbf069e3644068812f16860f2c737809d06963adc76482bb026e1c041e38421056a241c1ea87391b4e1b9402340a390861ea43d58a82812b015c14b841b060e066c28180f509ea11ac5ef80cd1626025405f8be117cd009e004800d13c629f459184d5111e225424880a3001a278c53e8b2309aa223c44a8491126e2bcc0c28963152628cc518837b00120b2420d8a270112201c46e8027102a20bc1ef8ac1018209cc11d828d0bf20c8450b88c881470dcc58f409d9cb2398473b8d91197e029a047cb29123a03ea03fceb51d920aec1e883d50dca0cdc136406f80fe27b2031cb1f1096334c65f8d9906ea158202cc5130a06169202ac22f0ced013e7a785a905c1011e7a780fd187a3d145a7828a806f32fc66983cd0991005e3d48806802b16dc22084ce802313a423b847d01ba12d413e400d802200344458b24801b003400880151642005c3438b2702c2142c01b801d009a079c0238b2502ea013c02a81990876081403182a3001a004400a8b21164e142c0b08017006e01340f38b2500aa066c343804f123a26d42b5843b00b205e4434889501e2048c3ed8879053e1d6404d8149157616ec5358a810f750166008800d164e00545908017006e0134592868700b2048c3ac87a90215018e2d685b30ef2000416980f105be0d8452340598d0e0274044886b06710156343806f03b60a7c3ac8869013a022440487ab141a28043628152806f00340088b21164e0584592860b006d013e100855906e6048a01bcb2502ea142c2b5843b03fe161c01d82610bd623b200bc00d00222c8401b8047002e06641148b24802f2c9c58f8017009d00de0068011006e2c82023c197008d00de5938b1f0836005c02b8161006e01545de898318b2045421d84ad00b2018c2b5847d0356087202acb1f002e00dc4c18b27163e106c02b81610a1631642568431179610ec2b58478806f197406b843f006d005600a801111162c9200ac00d164e00540268b290af600441bc8b2102c201545de808f0d0e2c9443c828910120a7c4168122811f065c0cc8229164901565938b291642006400e875102c20de4026850b008e0154343806f053e023c54081531011023e593850b009a006400e8b210ea22ca4037829f06f2011c02a8687164a076c434837310120224120858a80df07845f84055964e013e58f865d08c603ac5924047814a2c9200ac011002a222c5924015802a1a1c594857b00222c9c0068379008e02545908161164a098418b890b18161774408876d00a9011e0068b290af600445908b250c161fd201bcbbd0e962c9200ac0371652004421d800d164e2c7c5908171002e106c1bd865d009e1804023829f002a080446e4015801a2c7c0088b2916422c9c00a80370876106c1bd804f02e2005c32e8601008e0a540b0857b0afe047448f8a8109d22b4c1fd83f5061629b2023c171163e005c32e8b2708362a3421d80570af6142c62c8047123e10c41a681ab177a1c9c04789dc809f05c458f8b27002e197420d850b035e015c21d8693112201bc2d683e7090a261c023829f052a013c100880480df2814576404f8af615fc354836d09122d943198736808f2c7c20d8a8d0876015c2bd8c59064e1d9448f8101032a13a409980b4807712b4253827c806f00340088b29002a10ec58f857b164e2c840b08a8d0076151c2a28037012a17a41d083bf0792047201bc0570a1628c401b403b81fe2c9201bc7650ea205ac4c181d6802b0034593807516410046593800d002a2c840238951006e18b41af8e6f197e0d3c6c880d11a8a0dc46e882510e36219c5a18b250a7a36646d38daf13da2d1c5c185f103fe01d47bb8687002207ac0b0856b1e9e3cec4da86411dd63b0438f83d701463b0401b8b27001a005459080470d0e19047758b2503fe26d4027862d02c215ac07480751eee0bd46e88d450022212c65f89f514622bcc6ab863f0a2601bc00c801d03ce01341ae803b00e60b7c1a6810301da050416b82db0285) (q (ReplayFast.packedGroup 6 0xf3411184eb1dd639bc7308d451cee00ec7608244806f2c8c3228a9313f627e44fb85010b1a2d74404896115fe1ebc3d887b30f5a1e54410882f0bee314c2ff81470d961d8c3b08a790c661fbc5278675057d00ae00b8b25165205f401b888b0be2017c3098c53008a1a54346802b16b5011614b80570836205c40387b10f2a281c1728543000223bc031863e807732fc59b864d0766052a01bc8170d0e2f0440487b10dc60b9200bc017164d00964f18516802f3b040128045002e2c7c02b8cd5164200ec594862d001a3aac53e8025197e0d3c6c8813701a239644f185b30b5a16dc20d80431ba23ddc7378499006e3d3c2d4851703be2e946ab81271b32219c5a183c7143a142438f804711223bac59282971b4e36bc03782771cc21f1473b890707aa1ce413c8347047e173c7b78b4f11e615ac0b08ec9037a3ad459b813507661aba023c025001a278c53e85b714d50116591800d14fa278c2db8516806f2c7c20d805703b2121459280cd052e21b200bc03b165218b40068eab14fa009465f834f1b2204dc0688b211cb2212c08385b30b5a16dc6e88eeb1eee1a1c24c89e3008639bc0238d57006e00ec590800d008a2c9400b888a806f049c7a78d9910ce16a459281df168614f45d283c7143a369c2848daf0e3e09dc4f687c51cc2241c73b83d50e7209e41a3823f0b9e3dbc5a788f30ad6058476480e91d6a028459b8037009223dc2c08256808f29f40218687165219a44da885d10a60cb4416888f14e220240448a891532205402583010ca61c2c35a81e50bd901160b68b2480872254535403b964e00344f18cbf069e364409b8e59004a374424c85b71eee2e842b7800d14fa0344590803b1e9e145c7378b231aae07ac0938d9910ce2d0c1e38a1d164a14f42ba8047163e335420d829700ae29ac185888f112a29c424b819100560ebc5fe895b069a05dc0b4816f0cba09f4469859f0172010c3578b831d82045c29482491cc2369c3588555121a0ccc5578ba515e601146a28ead0eee24ec03f404796422c9429e8e59001a00942db803b1cde374465f834f1b22034453e85171646355c09388671686287409b8499078e36640f58f4f1eee16b42d98687137225447758da71b5e27b4730838f1cee29ac2d08639112a011c59b834b008a01ac1648ba509223514756859d0d5a3ad449c86b1009e2abc483806107aa2d3c14187451d821b92035ccbf069e364409b8e59004a374424c80d1001a29f42db803b0a2e2c8c6ab812710ce2d0c1e38e6f143a2c9429e8d991b4e36bc4f6838f1cc239dc59085b30b5a1a1c5358047166e0d2c02289b91dd607ac2d48f4f1eee01ac3168d450d5a1ac45578eb7009e241c1ea873904f20d1c11f85cf1ede2d3c4798ec11d9101ae65f834f1b2204dc6e8849901a22c8c6ab812710ce2d0c1e38e6f143a14f46cc8da71b5e27b41c78e611cee2cdc1a5804503d600342d485b71eee3ab475a804f120e0f5439c8279068e08fc2e78f6f169e018455786b11a8a1ab2031cbbd083602fa030c6f3113500ee01d8b24809f2db415d403b8076222a023c56f1d063a1401183f31156033445488b6808b3b0415a403b808a00942db800d1642011c2db868b112a223c185858702e2013c0448687092215042c387590246013401d404f82ea2c7c114841b052e015c0cc8bfd00d5011e5188b22808b003453e80250b6e29aa01dc17502c2182c18b803a804b2c9c0128b250b0e00345908045161e2ca44da885d13d60b240478acd123a192429b897b002e05b4023888f112a28342488959018a2374578894b104217e41908ba2808f076453e8853153a064c36289491055005e047809b163e1a1c00b888f112a124426187da802f2c7c3438b29011e192453e8a910bee1afc00b810a808b009407f8b24804f2c4c1d08bd5073900965938e59197e0d3c6c8813701a204bc3808b250a7a369c5908027004a2ca4755862d008e2c7c0318b67088a36bc77583c70a12013c00689e314fa145c59080750089013e5918d5703d637441e689ed0d623984359890d0e423ad45d380751eed01160238b1f001a00947558e59197e0d3c6c8813701a204bc3808b2100c611141e3850916522d9c7758da71b5e334c31689b510ba009c592853d067a2ebc7378e610d6639dc390804f1d6a2e9c7bb8ec11ba20112027cd551096369c5928cbf15ea2cdc011818b15de35143124047804a2ca43168eab004e396465f834f1b2204dc068812f0e02369c0068b21008e3ddc737804f03d637445a183c7143a1424030800d13c629f428b40619aae049c6cc8daf04ee1c840308a7d112229b2030ceeb174e3ad405089111a8a1ab2027c00d008e39bc7bb8025165218b44da8eab004e396465f834f1b2204dc068812f0e022c9429e8da713c62c84591857912c624dc6cc8eeb088a36bc1e38a1d0a1237444f68277009e39843908cd51cee2e9c343804b1d6a1dd4123404f9b2232fc2bc8d991b5e39bc29e89ed04ee107c1a14047964201d45908dd1004a2ca44da800d10ba009c4f18e591646258c5498eeb1d82011466a8687009621a4416877517261f1c1c64045801a16a47a78b290c5a3aac65f834f1b2203440978b43164a14f46d385791b3236bc4f686b30f8a04dc38083c70a121c7c48383d50e72278c59189371cde107c75a8ec911e6) (ReplayFast.packedGroup 6 0x1942a184e1005e0a9459282c70ebe085c2c68b61110605dc0ee823480ef010c5948817100e077c35d4075804e16dc22a8457009d010e035802700c2005c1bd804280d7009c2db80171646110429140618d26018459481df0d7627f2030c0270d26205c4f88aed09f9004e0138017180e0d5423684250025013e00b802705ee2a1c5f98949005d00fe58f8687136d00465928007164600fc008864b163e2c9c32281df11c6313420d80cf053e0182008c06b009e2ca40038b23007e192c58f889107c20f641f584050b6616b41f3856900962c9c0368077189a0a7c4d08b210c8a258c53689f71502084c03a8aed15461aa46298aff0b02016c3b18119075620dc072886f002212841a8815d00f101de0038b23007e1a7c35080de80eb15c440b8a9e80d7001c591803f1461013e5948007164600fc025820d000e2c8c01f8a30809727ec322403f800e2c8c01f864b163d00fe0278b291232269401f80071646012c448829903be313445988e30f26263c07c880d13220c043e0406385360b62027c03f189a0024353403f964e2c842db8307009e2ca420c8441111600fc4a4856b099d00fe0038b231652269414c889109c6246426c8b7b058e092c6138a79007e209a030c693154617342fb805b0256177a027c851164d01262d884ff17c5011e58f8b230c0628843294043846e0d543ea403d960a02a455b8afa80773aac359803b011a028201dceab0d661fac7558b290f8a0ac41d685a6806f138c0b081f503a500c60088836805707540eb40278062009c00689e3014d009e00b806300622c94590800d164e0bd401e840113c607fc2b784f10aea009c14b817d05fe015c20d806b018e1914015806300622c9400689e3007a005c59382f5083615440be829703fe15bc2ba84f10a8214d414e85b901261a14289804680570b1427781610be204c447e80af099603a432e86a9018614e45cc82b9173606a401b402796422c9c00b82f5007a10040988031001a2c9401e8cbf069e3644068812f026e14f46d38d4506e21e945da83bd00c62c840fc8017164e0d7c7378dd113da2d1c0248a57160a1ca40138cd3163e212c0f589e30c8a355c03b807f1dd6013c483868703fe15bc01582ab0baa097c0ad8289043e026c01d82e50e0e1c140f48681010a3ab41ea806100e900ae7758907164e0d7c17180851d8202da013c031164a2c840068017163e1a1c01e837b0ade07fc53e840113c6010c0228ba50922009c5908017164e0bd401e84010261009e013809b01622a0c01582b3098622c44568b9b15561b42023ca7d14e100f6018800d13722c847558b29002e00c4006862d197e0d3c6c880d1025e04dc6d38b250a7a02e41de81f91d822fbc5938dd11dd60d7c73789e30c8a02ec3d289ed007a1f1448383d501463b2457d8b0514ae351402340a394fa278c02181df0c5a2e9405140b5920e02d205dccbf0af102e66e88b42816f3b241ea80a391e601d204fceeb143a270c3e2890707aa2c0403ac0a311163d3a031c031001a278c3228b228097271c249403180621a4c03187930f2a2494536804b0ad20dec03a404b80c600c43c98795124a29b4349804b1651018e5df80308077018c00b403782ba027c24040318076005c01886870d2a2c7c0638b26806300ec2b4803706f600c403a86f912c101d640b804b00e900de590803b06f6005c40b8b27016e031c06b80d9006e2c8c00b803b164e02dc06388170e621e543c98a9313c6181201bc2c50ad213bc47e89e10eae286c01b40b796462c7c3438ac480772ca450d8b25016e02e43438695164205ec01d40b9816e05fc4b040b79652077c2c68aa2816b0f5405140af91fa0bcc1c0875a81272c941ed816901260962052c5911645028e05280a280272c7c3828012815317440d140a39e760cfc1ab8095068e08fc04e80a309363d3c3f140a794fa029a050c3d7120e0282053c89114d502965a7873f012a0d1c11f85a90139028652d82fb014202741e740a39ee2047a050cf6f04d502767b7811e812b3ddc13c408f97060ad2046c509056902265c1871e810b2e0c390407f966e3ada03ec289100d01ee203810e80ef1b6c593407581c2005a02cc4fb00b101be57987c680d7106c23640658ef60dfa031c8c111761b2a02fc3591651012e00b89b50ea9005e00b81ff1649011e5918d57008d012665f8b1f19a6212c1c8404783d611c2022c93505d1005e00b8b268063205c3478c53015e2022015c9ef14d5005e00b8031083200aa018cb21002e2c940158a1b102e077c5038bc1006216dc022817b16b900c640b8a1b03be281c5e08b1f083626d432a888b008e138c2208075060e13f45918a93087a2ad43a086ff101a2efc37482a513f20a9c515829f070e0e1421789491406058c0328081006221ec079857d08f9011e40b81df1436281c5e080450d1a201a022c6ff00772c7c06f8b5b16460c6c054402b80560c1c59485b7002e00ec3cb814c807700ac27e8b288057005c0158797102e002440340378dfe187432e402b96520dec00b88170ade2c8401b8b250a7a005c40b8f771d5a2ca472c8cbf069e07ac6d3829100562c7c669884b0d0e0dd424787011ba22d0c1e3850900761a1c40b8a7d008a20e440389fb0f261e54507404580be278c62985a1189d00ee445805f158a2f046298d570f26))) (q (ReplayFast.packedGroup 6 0x2ca41bd81c1002e0af430f4033963e20b4579865f0a4201740da83a2804300b4590400d80662c7c02b8b23105a00dc0108019001a0024048880905122424133405780ae2c8201bc0371642015e003856b03fe1104006828509c6004c0b081bf184100de0198b1f00c62bcc220800d001216dc591882d010e015c0328a3b1526011c118828d0cbe15ac0338b21006e25245544067842a25ba032cabd06e500de0068b21050a00da019c033005a2c82019c06500662c9a032c00d019e16dc0338065164d019e59486c9164d01960328b230ad6003418881ff088200246008079156601f41b9806d00ce004c5904079964601942b581ff0882003403c8abb0f561ea450684d516422a04142801302c22904194407993ea137a032c00d0b6e2c9c18387b908322ca2008c011005d018e2db8b27060e112c59084e3105625240c9405795760dca027cb1f14321f5a01ac1fb17fd00ce2db806a805b000c008802d163e1a740198201062a1904594403380ae2c8c016836f163d00b60018011006a00b4019857d009e018c0018011050a2c940ff806500060c345934065885e246c10786a8806b2ca41bd80351649018e220802d006615f42db84cf1649013e01980030afa00b42db80cf009e02ac0cf8949010617242678b248067000c0168011050a16dc01980630882172c1638065070a01e445087da80f3004402182030d8d01962b584cf1649018e001885d00660194593885100c61d22032c0330006004442e88a1050a08043ed40638d261b04403402d964a018c2a5852f0a9e25240018011050a00b4297854f0006004414285c102c20872016c01309c60584520802c80c7000c2db8063019e01fc592808b11f62c9a031c003165200441bd8035164900ce0018033002224cc48c8035164900ce019805716462c7c4cf83728067015c5918b1f105a267c4cc893300fe000c100892f0022018c1528b2500662464594406391aa000c02b8b23163e20b44cf89990c12202435e82ec80670a142db8b1f0ade1e74019807908aa0bb4489877b0f0a29ea027c04f0b6e01ba027cb27010a015c0018011164a013c58f8387070a25240ff8285164601b457b815508ae053c422827d12c6004a027c08506f62ca400180110b6e0f0c03d8387070a0f4c4998b2503fe0a1403f805716461a7441689c912d221bc027808512660dec02b8387070a0f4c1e180030b6e01fc59389c9164620b434e80630716180c0e38af701de05dc549863480c72ca44e4896f12d221bc591882d002201ec142842d00ca2c940ff805b172e0d2427f80cd148d013e2638703164e2bdc031805b02aa2e5c1a480cd12be08942f1857d009d021602b8b25164602340018011164a16dc03f80cf006a021404588fb164d023658f89c9036a00544e48057164624bc4b4836f10d61242019c1ff050a16dc202879d0ade00cc03c85c881172464001801103fe0a142db8057164626ac1e0844103e615ac523887d055a08ac11980e3013230cc08d4085800607f40ff85b7164e0c345cf4035819e0a145948035080a049203fc307164d01ee27289d6806b2ca42028034806703540198285012e2e1202bcb25000601ec5938503163e01b4067846b00ae0a5c2e9818c80f7000c003869d02c212543208b28803f006400f802100cd01e6045838701a6020c11082330aad000e2db800280ef094c3e8892080eb29b45d9863280d7110418381d080cb2a4c1164007800e00ba030cb29057a1492027c2c71141010e2b5831e807f02b40594017965210140b9400d805e0032009c24d01ba172a001c027002e000c0098385070e2c9c0328b208027000c0c98b248007009c00b82fd005e00340308b23164e000c57980091526004c01f8b2100860d5403a8b29123a2b340278385070e01ac60180ef039205dc1638a8b13aa19ec435895712ee2e942498b1b0be617fc35286aa809f005c01380611646004c01f804306aa00bc006800315262c9459489c5164e2c84278841b00122bb417e89c107da26f41fe80d7009e0a243ff81c301361f6a027c3ed007e2704017800d002e009c1aa8b29138a1eac3d48acd123a2c8403a800915da2bcc4f28185126e2a4c404878b03622084417809b009e00045d285f30bfe1ef4366878102121c5c53088e7184e1344088867a809f005c0138355165201d4031802f001a2794579804f180603bc27981c902ee26bc18c849f1626041429385da80870184591802f12c60032009c02f001a000c4f2806116462bcc49b8b270486010c0098b29123a2b34216865110c1010e01789630019000e021837b00fe2c9c03b8b2100d6009c0778b29070a005c17e838708ae300c0e484ff09ce25243c7815500f2000c20d8b2502ce286400b802f09e215ac16080e900f6105c13e407f80c2010c591837b071200bc00689e3126e2ca4013806f030a017e4da805e8087010c5924079804e005c103841d165d01de0308b23007e01fc03c807680ff00bc0068b2306f62ca44f18937071201fc0c489b500bd01fe0178b23001a278c49b802700de090a03cc1ff164901de0138441068101ae013801712920cc2030c027002e2c9c22085228087009c00ac56b002900be5938017004e0bdc03085b700d6010c594865508822dd458f841b00ee1a54266868d0d1e102c5158385070e2c845498949009e) (q (ReplayFast.packedGroup 6 0xdec00840178032002c006837b002e2ca200cc28d13c6240c02c81ba802f2c7c5918603105a2a4c0ef832312ba011a008c181030e017c594400f801a0dec0058b23163e20b45948389000a003c00880170b6e01ba00bc7e513c6077c090818f12b900465498b22801f015c592400d802a2c92005c06b164d00260168b20800f00245918027001616b42d98b27164a001c0ff8b21050a0032005cb2500122c8c00380271642010c02e8369164d00260048011001e2c7c1b28a931752002400881df001e2c7c54988e11595002600e800f19a6110c6d38d910f4a35546a289d916422c9429e8255176a00646e880290ad607fc0138e6f168e0c54755810d164e008c520800b077a0fe402b8f4f1dd60044760862d00621f1400f8beb00ee009400b8f3b007a006c004401f801e2c7c00e803f164d006e0d686b08033003c0348b1e801f003c5498b56801f2c9c013803314be19144fb89f91ba2002c72c84991cde2c940088ec10c5a007c00c801b07e601b44e7882d159625744048d9107720184097800f17de2d0c01c401f964a00cc2b58b27004e297c0258ec100ae3d3c6e8801d1aaa002c72c84991dd63cec7378a9300762c940198b27004e297c76080571e9e19144fb89f91ba2007472c8eeb15260c2c5d48665080a3aac0108033004e1014755840d00222c942b58b2714be012c0ff802b0c5a3b042c085850c8a27dc4fc8dd10016396424c8e6f105a2b2c4ae88091b220c4414483b9003e09c409789cf16862fbc032800f0051008666a844300421e5455a40219e760044316800b093209545a181f917de0f5c7378a1d0ad62c9c6d38b25004e364418887a5005209dc3f587c5120e01dc52d802100ce060c306403b94da01d45408b211a8a00fc149828502c2335406e82670886276404b809104aa09f40f78a9716860aac27581f9007500e6014806480672c9c01380cf08362c9c59280270c8a01a441d8040803b2c9c0228645105a001c59281ff004e27ec4fc89f712ba15ac01588090b0a0a245908079001b291c01980cd16420074026800d03ce00e4274813f00e50116592802700da2c940198b208083009c47180448047008c1f98c20807f01545908079009615ac0b0882d004e0a140088a930f2227dc03a8b0d11c203744388201148e01c4015803f028a09f457f8039164a06cc2c281f103ee010402983ff082a10ac05284370c1228944bf81ce80d32d9c008406196423aac0138161092a2c9202acac50d2e1a6406f4009804e0a14008862d1d8215ac6c883151d562fbc1eb806714b6241c3e2827713861e9401183f30011011602a807a80630224047862d0e7500a65928da70d0500460088b208043215c49d8afc80230044594837b004e2c9c0148b2300c20082014c9e314fa145a010c00706d22cbc18a4011964a01f40038b23004200a4594807d000e2c8c59380210022009c1c18ad9054a191406f89f70f2a2ad2014cb1f158a1a5c06f4021964e01f400380451646059459481791596009c58f8383019e225401480110b6615a403c837b15b201b420d820902ae00842c08007164605940bc8acb163e205c4b9868f00b6156c08c8069006101f65948569004e282c5924045965215a41bd8b25008a009c5058449088e004430f8b2680ab224403e802d164100d60ac8055006901f603e8b29123201fc289805701b615ac06e807480ff01f4594807f1232020c48c840f0b8e2b54590408381061094207408397fa103c4e4831b163d01fe03e8b2912322c9c03e8b2900fe103c1ee83e90fa218ac041407f860e0c2c0ff8b210ad617c4591879107ba0f9c482407d802207fc18a8b2080f72c9c0088b1f03fe15ac03d8bc7051209f4404829f019e268203dc1ff0d4500ce0018007006501ae2db806a805f0714017404b8882012a024c29b009100060ff8001143100f601e8b2680f3158c001c003004d019e39c8067013a0d1c000823e809f000402740158002005201dc001007501de00080b480cf000404a40658002027a031c0010d4d017600084d680af000444540458002133a01bc0010a6100ae00086a880431554000cb2500422c9c000802714622c8c590802b00670da414281ff0ad60ea402185f1153623f403b402b8002009c5908039003a00841428a31164607fc593802b0b5a16cc0068a4709d2033409f86188057000451889f500422c9c5908b2303ce01340138369050a07fc0068043148e2a6c5af81f3150208ac117802a804300040038a311645005e760862d15d500365908039183500261d48da480032c945908b27001a005c0018033159a247401085b7060e000420d8a3518020c3429686370a9e10bc04d841910fd000658f806315e6005c00689e50002115c077829d02ee2c8c5498b59145e21ac5d24001800600044d683870d8d000658f85b700060c1c006801710ba2b3448e8009155200044de809900ae011401b4057802e000c48e8af30fca0a140ff800d13ca1fa43b985d70fb500062db800300422c7c1838aa907de000400b85b7123a018c58f800d13ca002401b87e9126e01ac5914037963e299c5d24033800600cc59081610fcd00ce00b800d0f2e271200bc0210006018c00689e5001216dc594840506f62c84593830710a20fdc58f842515e6005c0038797164620b411e8a93084e00cc09040178006) (ReplayFast.packedGroup 4 0xe00040018949164100062208001164d000e00a8b2480030004183800d16522c942db81d10006001400a40038b6e2c9400181ff0ad600dc00a8387070a00d43634005800a0a940058b20800b077c591882d164a09d43048b21164611045498063165225241c2838700060b342cd817700122bdc2c1842e80030c1c59280050b6e000c58f806d019e003c03d89ff1802199420688750001003e58f841b0006033c18385b70d26305c4ff8665081a21d4000c5b7164a000458f80490836000c067801100da0014007401183fe2c92007cb33009e04b4028827d02a210ba006c06316490016002844100262c82005cb23105a11042db830700060dec1c38385129210bc59480810f0a0a8433183650a26016c237810a8013082454a4005800616dc5938307001a0e1c1c28005019e00244ff86650712002c00884f309fe000c2068b21164a2bdc152802f001d004600680050b6e2c9c20d83070006033c00580090cca10344ff838917fa0144217891b054a2c844a484d9005e13745928049001f0a140aa856b18a1002e0058b27000a106c0068385070e2c9c59189e3126e01641688305068a03bc5904005964e0c1c0058b23000a2c7c416800f084a005c00680050712))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000806000084014002000000000080020084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000806000084014002000000000080020084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000806000084014002000000000080020084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 115, 157, 170, 172, 182, 187, 205, 206, 215, 231, 235, 250] 0x400088000806000084014002000000000080020084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
