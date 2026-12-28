import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1822f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0x14624c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x5702e)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ca1a432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b45282d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b897)) (.fork (leaf 0x10f18d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2d459893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x63e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x114195) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3346288d)) (.fork (leaf 0xf21d439835) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19626c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc5589b)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394718a5)) (.fork (leaf 0x1762744d88b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e434859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11718f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2e45a895) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(finish h)⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xce19431823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21e434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239454869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee19c2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x122894))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15e27c4788b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca19431825) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023c470881)) (.fork (leaf 0x1de2fc588af) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x16228448889) (leaf 0x133836))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe21a433829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422744681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b635469853)) (.fork (leaf 0x15224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1101df)) (.fork (leaf 0x1722644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844f821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ea1d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f478881)) (.fork (leaf 0x1622bc558a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646a899)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xda19426845)) (.fork (leaf 0x17a2d44a835) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b9)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1161bd)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4e89b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de344678c7)) (.fork (leaf 0xf21dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1181ef)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x20220438841) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1101d9)) (.fork (leaf 0x13625449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1021842e859) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c631461883)) (.fork (leaf 0xfa1b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x11318d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xda19416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822fc5789f)) (.fork (leaf 0xde1b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15222414809)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc70881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722d44a835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1101e9)) (.fork (leaf 0x17a2744681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635c69893)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63897)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x112a23)) (.fork (leaf 0x1622b45588d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea39452865)) (.fork (leaf 0x10d19b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0x2022043e841) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238460881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x105145) (leaf 0x1e634c59873)) (.fork (leaf 0x1111a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23a472869)) (.fork (leaf 0x17a2744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635469893)) (.fork (leaf 0x15226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1722844c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x19e27c4888f) (leaf 0x131832))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xde19c17827)) (.fork (leaf 0x1e62d459893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1131ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1021fc3783f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc5382f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1181c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bd)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10e195) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da374688cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e636c698c3)) (.fork (leaf 0x19623c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43a859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1171b9)) (.fork (leaf 0x1ca1d434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x117197) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4681d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x14622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d236464889)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1181d9)) (.fork (leaf 0x1a625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f85d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744a88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x18624c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x5b036)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be33c6584f)) (.fork (leaf 0xee1cc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2c45688d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be3646b857)) (.fork (leaf 0x11218d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b899)) (.fork (leaf 0xd619c31823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x115195) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1d439865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b2354698c5)) (.fork (leaf 0x1962ac45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457891) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xde1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da39471865)) (.fork (leaf 0x1b62744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234467891)) (.fork (leaf 0x1021e42c839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc78881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2e45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac32863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da374668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10ea1b)) (.fork (leaf 0x15a2944682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c629451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a899)) (.fork (leaf 0xea1b434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f1ab) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea39462865)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0x2022043f841) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c460881)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x103145) (leaf 0x1e638c59873)) (.fork (leaf 0x10f1a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c32863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a453889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19224444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x116a2b)) (.fork (leaf 0x1b22644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1da1b435865) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3646b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xe61ac31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ea1d439835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac2582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c457831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a859)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xde19c27847)) (.fork (leaf 0x16a2944a835) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bb)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431843) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1171bd)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4d81f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e635c69853)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354648c5)) (.fork (leaf 0x10616d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xea1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x111197) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023045e8b1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c456831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0x12622c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d234464889)) (.fork (leaf 0x1021c436869) (leaf 0x12581a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1141d9)) (.fork (leaf 0x16625c49883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2dc59837) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842c821) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61dc39863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1101a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe21a433849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744a81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0x13224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xda19422825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1422644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844f821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0x11518d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x15a29416825)) (.fork (leaf 0x1762d459893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe619c31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0xea1cc32835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1b43582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457891) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62ec5589b)) (.fork (leaf 0xee1a433827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467851)) (.fork (leaf 0x104a07) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452895) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3346588d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1131e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2b44682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1181f7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x118a2f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x114a27)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2444680d) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c456891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11219b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0x2022043c841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1131a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc53837) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2ec5683d)) (.fork (leaf 0xf21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239464869)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e635469853)) (.fork (leaf 0x19226444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca19431845) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d432835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1ac2582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x19a2344580d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023e460881)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235464859)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bf)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10f195) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c69893)) (.fork (leaf 0x15626c45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c31847) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43a839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x123896))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11018f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2cc4a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d89b)) (.fork (leaf 0xd219422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2744d81d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x18622c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x5602c)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3746d85b)) (.fork (leaf 0x16626c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9e5148b86864b23745878a7885d70bac5c3432388ea2fb423b4321933a070218fcb85063e2fac1a7431f86a62e1218ec7d317150c6e3778b8886332404468892c862f2e140e482f511ca254218acb8102a2139c0e7431389ce13a43c2431196fe16d43cb8764861f2e0c5978808861b2c5457c430b8f5a1ecc17441d383a62e0217ac95b12aa0722179c5b512b624c2178c41f0a8a1442174c9df05d10bbe50d8a15172d0bb61bb8379037d0bae16889b705d3278c0e442e797021e2420f84e909750b9607e80ff038d0b7e5f087ec85bb152428842db92f625fc0e042d98a220b5e1ba8373037d0b565c1825f179e096a169c94f17090b465c389b302c626da167c35906b6071a166d011204108ae1158e68859708ac73342c984563992163c22b1cc50b0e1158e6083ef07dc6bf42bf83ee35f2157c1f71af50a960fb8d78854707dc6bb415582aa35c214fc1551add0a6e0aa8d6c852f05546b5429582aa35a2112c2251aa50a4e1128d50852308946a7427f844a353213ec2251a9509de0058d42846708cc67b4273846633d2137c23319e5094e1198cf081c7038c66b422d845a331a128c22d198908be1178cb8844708bc65b41fb995207ec1118c9a849f07ec64b424d96f21bc2125cb790c3509265bc85be848f025c1fd80ee848726144c783f3079d09065c0878f18361e3211fc36f037d08ee5c284e5060e0d2a11cc7930dce1d8a11ac6c30d8a2e5a118c1cd0c1a261c301422b9cba000472f41cf839e2e02114c0ef005203d2112cd4703a235220aacd651ace054e0a9870302aa2e0a0a9c153170107fe6aa8bc71aad07de6b981db1ae907ce69a8d33177e3432005ccfb0016089c1198d2f03e6339c67b8d07001608cc0718d2f03e634c468c8d1b1a1a340c67a823519c907ce6908cdd1776337a005c239047608cc67c822719d608c466d822d199a08ac0fb81ff044a08a40f9800b203e407462e400b801631aa0f9c1f318f108a61148c82844b089464841ff83fe32820fbc1f7196108ae1158cbe847733ec68542398466089c0718d1d1a3e343467d8d0719ee33a411accd7199e2ed466841fb83f632140e58c8683f707ec644423399da0764677422781c608c466c40e3846608d4113822303f632ac6568ca51932326c64a8c8901c6321a11ac22f197508ce1168cc8846308c4117822b197908c61168cca845f32cc0018cb4845b33040e68cc2845707dc1138cae83ef07fc0fb8c9e83ff08940ff8c8e844b08a41128c80845308a4115901d2036316a115c00b18d108a60f98c76844f07dc1118c9c83ef07fc0fb8c8c83ff08940ff8c7e844b0894113901b20323162113c00b18cd08960f98c74844707dc0fd8c8a83ef07fc0fb8c7c83ff07fc1119019202e315a111c00b18c907fe0f98c7283f707dc63d81fb03fe40548098c5283ff002c63041fb83e631ba0fbc1f703f6405c80a8c5483f7002c63141f798e207ce5bd8c6c80172ddc62f40098012304400541f18012303c00541e78012303400541e38012302c00541df80122ffc005400780122f9c0054005800a2e9c00341db800a2e9400341d9800a2e8c0034003800a2e84003400180022e7c00141d180022e7400141cd80022e6c00141cb80022e6400141c996fa2de45c941c796f62ddc5c841c196f22df45c741bf96ee2dec5c641bd80162dd400441b580162dcc00441b380162dc400441a180162dbc004419f80162db4004419d80162dac004419b80162da4004419980162d9c004419780162d94004419380162d8c004419196ae002a0c7cb410015060659c800a82eb2b040054173949a002a0b5c8fd000d05a647d800682cf23e4003416591ee001a0b1c8f5000d0586479800682bf2324001415d917e002a0adc8b90015056638d800682af1c64003414b8e2e001a0a0c715000d04fe3888006827b1c3c00341398e1a001a09bc70b000d04d6384800682631944003412f8c9a001a095c64b000d049e32480068247191400341218c86001a08fc63f000d04763008002823717fc00141198bf2000a08bc5f7000504562f98006822717bc00341118bda001a087c5eb000d04362f480068213179c00341078bc6001a07dc5a1000503c62cc800281cf165400140e38b26000a06dc0070b22001206cc0070b1e0012065c0070b1a0012064c0070b160012063c0070b120012062c0070b0e0012061c0030b0a0002060c0030b06000205fc0030b02000205dc0030afe000205cc0030afa000205bc0030af60002059c0090aee002a058c55f001102b6203800881570c6c00240a986320012053c3170009029618a800481470c4400240a1861e001204fc30d00090276185800481370b7c000408985a20022043c167000902160b180048103057c002407b82ba001203cc15b000901d60ac800480e30474000406f815a0012036c0ab000901ae053800480d302840024067813e0012032c09d0009018e04d800480c301d4000405f80de0012024c06d000901160358004805f01a4002402d80ca0012015c063000900a60308004804f017c002402580560002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2e12057c1d9015d15f63c48b808af71e3c5c045798a322e2a288c5111715146e28d8b8a8aef20445c14575901a2e0a2b9c80f170515c600388c28adf1e2c5c0456d8f1a2e022b5c76516fd15a600088ca8acf078c561456594f62e222b1c00511fd15864dc8b868abf26d45c342e180020b822aec9b7170d156e00185f48ab3077c529455592a62e122a3c94d170904960e881248a83076c38e453f839a01da018c1cb006107560ea8b80835f06bc5bf453d83522dfa039c00300e506960d28b7e835b06b45bf453b83a21b6a12cc2591705096e12d8b8284af095c5c1425d84ba2e0a29bca7f171114c63b08b7e8a5f1d6c5bf452d8ec62dfa295c75d16fd14a65408b8883e307c45ac435586aa2e121a5c34b1709149e57d8b8a8a472bfc5c5451f80122d8228bcaf71715145653b8b888a272c045c5450f95fa2e2a286caf9171512362898b8a890f07343014291801215c2137c487091a2e52021c0430b7a2dfa117c291045e34f469a81051a6508be286826f19f608bc6898cfd04a611ac23e8251044612641278c93175a3252286c26f1a1a344467d822e8a170804284c2b30505141e4388c3510e9069e0d38b7e83ff15440a881fe8a0b0f8c50c83d28a072d441e74501857a014c07744ff9b6e1e6c6dc4325864a2e2227ec0090ae113ee0e589050baa169227cc9e913e22e5a24cc499194d11fe23f8fe489e311fc7f1426f84de34aa23ec47d19a511ae2358ce089c305dc0be823e89b72e0c04b82bd04a913665c388dd145626ca26bc787170113565c383e309a723744dd435d9d9e0d7476844cb9c0e207c70444c99e3e279479044c79c0e209470444c5926a24cc550804316fd130611481c6897f1ea40fe81c9095f00140e344ad9c86088472044ab9c2a385c7038e091bf62f8c6f944a99d9e257476844a793d62e5a252c8091705128e456886e894319b4437449f910621c224ec30708f1126e0a8847688cb108c225c4e709610e0617a84650391075e0eb8b8086a327844ee8b96863703545d580d0858b2e0c31a830e84ef16b44964221858a22c45c0421f8442087c0df422787022e2a112c351170907fe279844a83ef072c2d2413b82760c6c5bf4155930e260c0e040f381e62ee407c40e39d9e0da4768400b83fe126c0fb8155045a358c112800b19f6038c681827703e63452005c27703e6089c68c8d2d0016351224dc17f1b1907fe6d08d9f0936363c0ff8d90893708b46af829f057e0a4e0bf8d8a845b0a4c24d826f1a5a08b41138d1a893735041378d291a4234fc69a8bc11a6509be1168d1719f608be0fd8cfe845b07ec0718d0483f709bc24d849d045a08bc24c81fa893b11f466a449b88d6338a24ccca300b6329224bce4f000e3942242ce89000a3a2a241cf5508023d4a240cb891f6e2a8c7da447f9fc2110c7ef4273a00207c48014233a0120024805422781c63424119846b044e339a071c27308fe11f4071447f88d6339223ecccf010633420bfcd8102fe36043948d8282ff2dfc0bf8d8288f739f41848e7a84ab09545c1446d9c0e09ec704446b99ba026466f44699d923b7476f8ecf1da23b0c5fb8eb888cf236c4dd446591ae24d222fca27144a2e5a22ec81b10320bd222dc98d0c16180a22ccf9909163e6a08ac1150391115e4d88b86826f2e0420881370f1111565c088b30e021042229cf1f1e4227cc5c3445197162bdc6268afe847f0dac11f425f84be2e0a221c4431711113e28b8b8a863f2e1416781c7009e0c7a226c39f01420e92225c30708dd11263af8b7e888f2e141fd844580aa0d2a09acb81026a04fc3c34443962614ac5c54441840608140df443f85ca00f4067429d911e0a745bf443d898213345ca4263972a0ab4131825a8877099409982448873053c12a405d840a01da02dc05d00b62e0221bc42d085606fa21ac4c3099e2e52219c96d12ee0722218cb8711ba28644c28b0f083910be5c389b7188626e220ec9b3170d106e53c8b888833095412d8079082f099c0e3441593de27d40e444138f462e5a208c7851701103e23c8bcd08e510365178a3b172d017602e85d91709102e17f83b507410d7e2a4835e88131edc3d98b968643267c1904407921207021fec88b07f90f2e27283ca880b22a43e988748807222c43843fd8e421964456834687db20ac5cb434f869e2e121f3cdbd1ba50f96703826b1c110f3651e8a1287970c1c1ab43c98e4221e21e3c41f09ca12c21e2c9bb170d0f0620f83bf89ce12c21a2cb2706890ef67e481e31f950ece5a68b60875f07241d6c8d713750e765938b2d06690e6e5db80f287332bec61e8b00872f3bcc78343939ebe077c7b043859fd60e121c7c8dd17110e2e1b683ce8713107c288438790262e0a1a9c3531fe90e161a98ff28703146c5ee851082cb05940b4892a86ff23745c3432f82560cbc0e443798caa180a1bbc2070a2d0cbe197816712550cbe095832e86cf1e543cc8b9686cb2acc258436392a6306c4a8435f840e14721adc92d188e24aa1a9cfef03ce3fc21a6c7dd0fb607021a3c873187a21e21a2cb2d172d0d0e4158334867b1f643eb81c086772fe41e8411d823a070219ccb83102630ec40543378f0a30c43c3433592ae25645cb433396fe1d74618875a8663239c4a4432f82c60722196c16b03910cae5c2894b188e2522194caa11711) (ReplayFast.packedGroup 6 0x1bd644586d089b72e0c2a8815109b51bc65c386150d311bbe04b839e8dbb2e1c59184d88db7220c1e446d983821b140fb46d78dd62a4428a46d588de0e7c0a9809906711b4e44186d18e4221ea367c171077d1b360c5818d047d1b2e5c58549044d193617a88270c991b1e397817b10dd113e5878b8b0886081c22745ab90de30cc43a429d8b5607da12fc29d051621d20a2cb8304ca051412f46c58e5a1cac0e046c38cfe2e04358c72f09651abe0bb81be8d5b233c47085688d570fcc1ec46a997022abc3cc857c8d4f0ac414146a587822e02351c7270e4a070234fc5ad03ed0ece1b783b28d3b2e0c133808f04b11a6e5c3860d16461a665c388dd0c891a2e46985688d1306140b88b7f11061ca443c46878c4a162a342c425083e2e24588850c807f2dfc0f0803f0351097e5c1825d177a097a33fc4b317aa12ea33cc8a110fe0d1a33bc03502de00c233ac30505c119ce4548b828853087410d81be884f10a421381be8cd306945e881a683bb07740f081c68cb70fcc1ec43b3812a01f41d94657806e061c01846558cce121a329ca2b170d194650c8b868c9f295452b81c08c9b0cd441082f48c972954324c8e70ad1191e7978f131dea3bfa322cb8714321072321c721110621da320c72d0ce221ba31fc551029e11ba31ecf7b1f150b267b78f4b059118ee7928f368c733bec78a46379df63c3a311ced51dd518761298ebe8c373aa475f44979d523b12242c497090918667068e208b5f383471345a58b2637da2d1cde11bed16866f08dfc85470a8c6e9417f82fe36ba2cfcd951b5d16760bf8da88b3736546d444ad88f616bc793447b88f61694788447b88f6168c77e447b8586168477642c38536167c76b429b84a612b4760425388f6094c14d82c31ce511ee23d8eaa84a71664129859d1c7116662cb859b1c45165e2ca85991c1d16562c985971bf1164e2c985951bc5164e15185931ba9098e5ee85251706148413142a3852a0a8c6df429582fe0a546d5417f84fa05fc6cb449f830a05c40c4849f16fd10fe00d8019087d12fe3d081f5097d182639688ad0cd621ba1bcc9990c1207343e6863106f1184e45b889a8c2322dc41e45c79496171a307cab7152d171655b86f68b7f2adc2e24481966a1bd223fcb5515290b365aa89f883f707ec2df424f83f6349412784811a7509f60fd827d059a349a1dec3bd08fd16de1de85b6893312642db46079f2e3e9a301cf951f4d18067cb8fa48bff3e547d245fd9eea3e1a2fdcf751f0917e67a1846a8bef3c7479945f59e363cca2f9cf1d1e6117c678d8f308bdf3bcc78445ed9d963b822f5cecd1dc117a67658ee28bcf3b3477145e5858e3ad2115ce2d0455178e717822a8bc3381470c45df9c0638622eece051c35176e6ed8dec8017002c6e545d9801637222dfcd2504f907ee2df81fb1a0116fe67e8d1284673fe411942bf9fee08ca14fcff91ff90a4e7fb8ffc845b08b46d94251845a36c2005c22d001636d2117c2511b3108b62df8293057e0a7c117822d1ac116fe1288d9c8b7b09446cd42339ff608ca1a9cfed06a511fe7ee847e8b6f3f6c23f44f19fb213c22d8cfd709e10ef67d983bc89333ec41de44839f5a126223ecfab08f911ae7a8846a85973d3c16543939e9a0e4c2418f5887270e4c7b245af9e1a169677c85a39dd21686769859f9d7a12b623d8ea6858f39e416342af9cee0aba152ce7505491216738829a88f70b0c25684851cde11ec73f4485890a3a32256ce971d3508ae71f822a852f38f414b427f9c7609fa24bce3704a50b0e2ce82c3092e38d42568e44892f125c729459d9c3e166e70585999bea165e6ef85959ba2164e6dd82a39b4e0a560bf8d9284fb34e4127417f890205fc15182951ab234dc13e417f82fe3612240cd23059b33f46874223992a088a139cc93044508ce166823304e6401a119c233201d0b36166848104e64012240c23320190ef61de8fc709023ef21dec3bd1fa1126624c8fc509023eea24cc3bd1f9d11f623e8fc309023ee223ec3bd1f9911ae23584831eb911ae1c98f6885970b2c2418f5a85970e4c7b342c98592120c7ab42c987263d8a163c2c7059211ec74342c9890a3a52163ce971d450abe15782c708f63a12163c4851d250abe74b8ea0854b0a94157847b1d050abe2428e90854b3a5c74f429b85360a9423d8e80854b1214747429b9d2e3a72115c22b053612b4726429b892e396a14bc2cb052e12b47254297892e396213fc2c904fe12b4724427f892e395a129c2c704a612b47234253892e3952128c251055e08bc6ae829a84a305fc6c4424f849e0a9414b827f1ab5093e0bf8d868447094c235847d04a2088c12784988b233efc2748fc08b1f295c37287cb0a75104e4f089dd08260ba220cc41917050b665c5854305b102465c5854905b101760e6809100b9129e78f8f2108a6129a2c6cb87161e13522c5c1cd0c0e180a2c4c1cd0c1e180a233cb8713ce119a03bc1cd00fa01da250c8ad0941161e2a1849c87f30fe44ff83d48b0b0734048807688b7073422d4583842a0acc0c582828767073402e41df83be27a4529400980120eca2c0c1cd06f108e611c8b7e8aff2e2c5888a5515f10bc61788b8a87470e945f683a6846319bc3e3823083570ea45dc83a283532dfc0d48bc30355146628c8b8a87370e6c07b436386c6))) (q (ReplayFast.packedGroup 6 0x134447e4911901a000c0e3490991061a8c43849078aca30ac29448ff80060ed40e348fd8082069a345c14d08dd00f601e883c84bb2e1c46a8b0f0789096652a868a83af2e0c12e8bb704b107565c081d5175e075a345c9090d1523ee39484b691f3088445388f91705217611082bd10ba16aa400cb890382193c40048f9812e095247bc6410c9d073e15e81ce91eb229c32048f3914e190a0afc8ed045211340e3411d81f6057c08e48f1970a12a476c4167926a044c0b381c891df194c41e8a29170d23b607e808d01e907d66db8db903ea07f40e348eb87f614f604b839e8103069c040853c91d3054c23948e38202040c5ca41298252050c09240ab8156071a46fc8ad0da52366401827c919f19ac39385d30d3d233611088a704b920b60ed81c88feb193c3454761970e1fd42af47338cca2d4428345918b223e4c30388530e65167632c8878854720ac6d182231a1a16745c083e7103a0a8a39bc5910ec220b476f8ef11db21cda117c82b1b4a2e045bf8d9103ca08bc6d68dc09197164439945f98ec217e2164c82d0ec20b2223ec59108f90e4e3b083928b7b20ac2de44858ebe1212129c82b0ebe088c1298ec4854b1d7c15245979056088c2cb8e26855f1d7c15745e58ebe1792128c82b04a12326415822e82ff088c415817e845b20ac116429b90561d7c111829a8c3b088c415875f0c39169641582230b49165641582230b2911ee111875f105611ea161c22310561d7c1618eea918f088c415859c8b3320ac1118598918b088c41585971c41230e415822305450a564158223052909f6415822304f907ce415822303e5164e41582230b2637f22edc00b0bb512662c88498877b16441de45b78b2216da241c591090517f641685fc8bf720b42fd42cb8ec20b2a235c7611e8a11aa460c82d1ee122fe4168f72917b197433081c0917728b40f848b991be2e1a2a6c54d09c60fdc1608290916f03fc01d80d49163053c09248a5837e08fc0d6c305073d00be0d3802f0359228e0c5818d037d22861f28e1491370fbc1e740d381a62ea4068455d8abe30fc2ae4895931626340e0488f96fe15ac6158448911313bc0c384b091030f7c01b80cc90c7381c13c8e0890c32e2c3e98b2f0a2d21763e98b8286ef2e2c2a483768d7b34d435e8d3290af2e0c2a8815104ad21563e98405115230cc437457b970222b42bd48539f463e247c6484f912614aa425cf99101a3e6a424c22310560a541f382a309fe3692423c4d102f621162598c070969210651a8a12907f020c20e483d819e2ecc069483789a205c425b426780fe099c122483586ba20ce7618ea51d591ed66db81e50f6a2dfa418c901120a0702412cbf90a0917661ef833b86760f4a005c82b0bb220c46d1882f104a002a418c251001520be0f28d8e905b3dac2128f6c9057355409d8d568ebf1d7c5c348279ffe08ca412c22f04591c1e3838b869043019403180d082f305e43fc481d89fe3642409c30710231394237480f970e18544fa84568097012c0198030901b2a4454781c890170fa41ec4809970a0b4c09b82f48daf1b5c5c448039a6a041469941699712236449a81690a292006469841a8ff7046407381c08ff3015435dc03500611ae635c86bb172d1fd660e83c48b0318bc2c046c195462e22199cb7f15421bb41994039807200c219bc337170104e609c84d68d7f1b0435f8b968fe70fbc1e747ef97021e4c37f857a8e7b0bd439e81c88fcf11bc23b82ff010e071a3f2cb810f261bfc120475b85ea1d6a39bceef1e0a3c5c39b476585ea072446c89348eb31d6449a46e792b61d921b0c361038d08e65bf87930dce08e460b856a8fc71e4c0e441ed9b6e07b46dc47e19c0e20a4704424f89fe36942cd41fb8c5e12920f9c1fb03e6093a139c0430b720332111c2730086088a3efcead1d851ec66db87b11b711f367cc8a911f3507966db81e51b711f2e78f83bb1e411efe2a88307073e2ff41d547b788e62fac23b47b39efa3e323d7cdb70f5236e23d6cddd1bc915b65c08b830dfe15b40a583868f372e045c186ff0aee052c2b6478f81ee1134172478d8c1a193a3c5ce07105a382220acf1f082a3c823c4c123023e15723c3c131024e15723c2c573027212923c1cb8117061bfc1c3814b09ad1dfe1e2812b08391df6182846e89ef13dc5c0477b842a085c0df4773841608340df40af811602ba3b5cb850a8e311416947698b9a151a3b2c5b515521c5a3b1cdb70f4236e23b0cf470ca63d223afce6b11be39b23aec1310ae51cde2fb86470bf23cfc2fd82cb0e6d1d2640b87488eb707241c088d70eb3305c49943ad93de0eb23aac60d038114ee29d81c08ea3072417488e513b51d363948b7e8e9320745cb47479e2e3cb23a2cf2d1e7d1d0627284ba8e7f015c33b4555970a0bd40e488e50aa91cf646c89308e7714ac088852c8e6f17fc7b987331f023e447d0473587ea0f3a399c49909060d4c2d88293070a0afa398c04306b51c7640d81c88e371c7c39181c08e3337946fd4717925e30fc49847158c1a121a389c4e70df91c4630a89bc8e1f106c0a085288e1b169c0fb470b97061bfc40c85768e13056409e8576875f2374089c92d022624d2175cb8705d60ba430a83ae8e0f0ba40e488d70ac11c165c388dd16461072381c5b9154224b237ec18509611bde0c284ef0961) (q (ReplayFast.packedGroup 6 0x34844018294962f1b0425a427d99f609f423b4abb9bce37ec55d4b1391823b1a586cb871452185c22b47c7837e02541cf46bd8f8a1f1c0e0427d84fa07cc35e8d20960f2e1c1e983cf14560dc41e24b05970e28641e24b0189a212d2345c0830abd109e21383070d152bfe09d841a95fb060c0c382ec95f70f741e94af982fa05dc176482d876a27bc4164af780860104499429d8baa0a7229ec5510a790a76331829c91d70c1c2a888ea95eb09fc7088e2495e3055c26b4aed907a0354511883e929b2e1c30b894c872722fc1c9882b0ebe088c2568f3c84ff22fc13f4485917e121214bc8bf052d178e45f85e2845722fc115429b917e0a6a30ec8bf0c390b0e45f82c2929b2e1c58a841c842b253410a8b82905b20b40e34ae785f20b82570c05300612b5e27284b08b1f1c042c7492193262482034c3a900d20e7a56acb8b162a25f4293430d971626141864ad384260dd40498076904f3bfc78c85f7134617fc24c8353104e0e142d884831f423e444a589b51e5a191c568c4c91e151eb670a84ab09961eb2567c05901e52b365c587d3169a2cb4287438185ea0e042da8716959304ac4d589a702cd2b0e2498495038d2b062e88a76935f2e042e789ae8f3713440bd84b28adb2e0c2b68c210f352afe5c188a70f9e070438083868f7336dc3dc8db8957b2e042eb88ad026d25a676789691da12aee1f28e1095733ddc7be49418e4225043614911892a24424d6c9ad1356145236dc7bd114e23cc61386da81c73b3c76880e306c11d063a08bd3078d2ade2b58ab5982e14b2383c0c901b21c1a559c87f111a2e5a556c5cf0f2e15f2555c0050391237e5a887c911bd24462498910955301fc06b407997060acc12d807904a92a8e40884e500f701ec23c4a978fa629ba057c07f015d29265c389df14912a560a988108e3f02e405f871f0dc61c0453a494189a22dfa07cc1511281022e04580f884cb2e0c132814903ad08965c2835517620892540cecf08663b4253fcb8509e601641a5499b81fa266a53ec09707e60e7a45fce33054238c2116c8bf045a29ec6d6422d845a371253dcdb71b7236945ec8da294f33b9c1b88ee494ef198414e4a758c9e14ea458c28b02f6142a101c203084622c2539cb7f00860a640d746518ca224d2339c221050608043394a7187b20f841ee8b9494df229c397886e94db242c3864741883e1d02535c17d0ff114de5c48565188214da534c6670cd60702533c60b090d298e0c2828294bb0fcc1144a599e2e3e4479689b51295294e6c8859f16fe37046e181e51b46166a353c2010d4d294632c887a949f2654526cf291e561324785863694972dfc3c986e90a59292646d8760948726145214a479c0e09d47044a459712290e58786ee8bc322a443745dd8bc217747038e091bfe37cc5f18df0947f2e24588841a947728644c28a1294630a3410782828a33110c58785188ddf2e2c2868c3b0a2517f61b5889a898308fc1f9844d098117ee2a486ee8bf317e42fe446b88d617f2152c46b0bf509fe13f82a484a309446e248bf845a371a2fec8bf0bf928b645f8f82858f0e4c7928f3c855f0abc3af82c71d6d28861578eb291830abc758439387262302165cf41059513de5c384150f4e1e8c25344f589ea2e1455984f68feb03043fa4a1b851a0614353485d856e217250bcb8b0f9215fa2cec8ad0b3928561f783d68d4b1c8439486a48c97265c325499d8f8e183432a449b8a8a126a0b7c05302dd09664ce825889f716b427d494f9f323e6c22c894e8abb15745c34a058f82181431384868497020c12547b58f6a36e22cfc5bd0b3d258e3e0896293ff2c5428749f9965e143a4f9c421084606fa4eac7c90a19273621184250842107c0df8b891716072c587833d0a4d26ee2d9893293732c3c5c549b78c9e149a4dacf3f059526ce2eb8410936325f45c549af8f2e15ba4b1c60d12c526a61fa83d88e07237438149a581ea2ebc07b49a38bf217ea4d0c04301a905be0b786ba933f0a5446183e703ca368a07cc0f5176203e24cdc07f06352666794899591823cec1c9499195123e6a0f7cdb703de36e23f1c7970fc5263e454887a8f9f1f443e781c0815f007c00e8017082e02ba085cd35021634ca429cf771efa3e4c303849906a6209c1c285b110a6120a4c4c873187221c23a2c7450595260e2548b8493033b3c5fb8ed08c7718ec164438d871a3c2a4bbc3fb00b203da4bac721114e21da4b9c989170d101e48584068af32e2c2468bfb0af125c64378c2310ed25be2b98c2f0ae925b65c18df1099623666fd8e10909f2dfc2dc884e88ef343446c40af85ca02ba20bc265082d028e23780a308ed25ae5c486e9083514665c58545040e14624b3cb830c661f641874965932226540e04963932a18cc243495f831a003401b872292a72d440e0834d0cde21ba137c101020609bc17244ab9c2e12ac6f88dfa92a3108433a4723806206fa2d4c5d50e4616a40fb47e18fc21e2c0e4494f89222e5227dc72309f525365c18551087106c609681b08a7f024c29f494b917e3e024a4c887153e07c24a0c4e708dd24a62738476924f19c433781c0924b020c32249098ce22422491c13b0a2924865978b0288071a8c2014909817602dc484491f91521292483c9071711246604b83a49227013c1cd4789970e1e242c548fd96fe) (ReplayFast.packedGroup 6 0xe3e26886c1071e0d6a46fc66d11bd290e5218b8a8feb02ec3fa4a1b8402286a44bc2a1112d16ee2dd8b86919f2414467424d827609322cbc59716a92aee5d18b868ba32aec5aa4073807603fc0f0804d00e512162e8848498b32864420491381fe244a2e4c5c90e19315e03e858498ab110c26c8b88923f2e0c31a891e85c30bdc17047158c661c52462c8c5090930561b68c1498a70884159886e97ff38442d747459e321d122cbcbff157509fe2cb827e971f086415982828e0f2e3c3834c0f87ce168230cc607181d17462d283e50c3110462e88410800f20ac00384a6845f08bc5b14c4f87de1efa529ca5316c52d9e76d8b6697ef19644548bf6989b3ab46064bff983a3842056c0ad17fd311617f81aa98870bfc0e34bb1860e2ec261cc3fb17e130c646b89ef160930b630a89f50ab930ae15b82828bc329a42f04c298c5e2672612c8d712aa24ca2a3c3350a8d308e58a8b8a983b132c6f94c119822121260dc1af0276106a1ebc3f307ad30661f98918982f025c15e80ee982b0fcc1ea4c13945a3e42143c287050530465e88618981f3e8446548f196ce26044784c0d9d862faa605c2ab18131dcc1414c0596aa0f947084be387e62f8a601cf1f1e4230061d88bff87722e525aecb8b0a862d725fecf2d1dfe26d4789846b133212b25fdce29052d2fe67cc8ac31f352fde3de888510e920b61dd882c97eb19d40df41ad8a8606fc16b81ac97e737045b148538f5e1f823e3c23f0f8d17de290851c8b233ddc7858f170bee268c5c48eff0c8e3c4c4da8f770b22252c7cc8f9b0f9a214c24a88ff13312fc61ba8be297df02341dd83a097db12fc6dc4beb9db22d9a313c2bd048d162e313858a8f9f23241168b651bd61f5425587cf1bce11dc5f4c59b07cd08461088213037d11de0f984770b0234825f3c36d0fe52f96021804112592f8e049839e97c31f442c0425797b6095a5efc3f3079d2f661f38de697ab22b44d94bd187ce168a5e6cb551c220f9c43181f497973c7c79087cb105913c61f983ce870b13c41c24b35966a188a5e4ceaf1d8520b64fa882c978f168c3314bc59e262f0e76c8b671dfd2db65878b6c978309d400287e0977f36dc6dc81f503b21e825decf0b1bfe1eb47148297118237ec70885eb1d8e389476e827f16c23ab42f78ec30e6d2d566f38df112da37ec5aa4bbb961e2c0a5dcce2504fd2ed61f38de71bf502ae1d4806901552ece04b8078976301a416745998b3212125d7c09301dd2eb62d9892e97572e0445387e497532374587877e96b33e645ac8f9a91f3088445388f917062f6c04b82568f271e4c3748530974f0dcc4a84aad955a2e025d2c16b07892e8e7808f131dea29324d2c08d13492e86029865683ef29a40e085d303ed2e7e3338686973b025c077408181020b925cdc28d0a1529b62e48a6c973307045c9c6311339187630e829b0c462e461ae8ea4971f307c1754b8d87c22e5257dc61b0c4527564f1855c8c770fa457d447b97162c544ea426d9c0e09b47044223844611ec78584c90c752df61b683df0d550b761b682dc96f7237422b4b739b462dcc5c043db87d60f6c1e9441994ba113420c4b79883a235445e421f843e1442189c5d506252dce4638b7296bf17540fb42a7854e0a0a324c8d50c9116ee30b8b5e807300e401885bb145223744964b778f96071c5bacf1f076a3c825b9c3e7103a0e4a5b8c40d14252dbe3bf82f491ff3c7c79087cb11fe10522c0c60b0b012db646e841c8f431e843d481c8840704b41014b6b91aa192a13ace0704ea38225b4c12d02492d761b68226957307640e44139829604e253cc23f079d226e1b889851135267e5198b96917f0b443c381c8914300cc5ae482b9e3e0ec479045b18b620e12413c8e706c5207e1b687f28ebf0fcc1e9447799f611da2c8c81f104d12b640f8a2d0b222ae21c9c8a119f6267a164ca79114233ec1c9422394f233ec45088bf05921d7c111882b095a3cda429c81f10a51cde53c881f0e6d0a8e67d88a1054521264508cfb1091232e40f88ca8c4729e43114253914233ec45f82528b2f33ec45085968bdf29e42f7439794f20e5a0bfccfb02fd187667d88a10c39169667d88a10b49165667d88a10b2911ee53c88a119f622fc23d48c799f6231a2ccccfb11421662462ccfb11422312461ccfb1142230a14accfb052907ce67d81f287cf22841f34593914233ec2c945db9142176a005c8a10016376c6f74353903e0d4a1c2c81f07092d9e53c8eee96cb22846ec4b639142375a5b0ca791de12d7e514870496bb011c018448d9716146c5ef848c8e3b206438e42c387e60e2a14dc8a114f233ec14d862316760b0a5adc3e51be12d6656181d910192d5e5c5822704220b5a003c00717292d567098ddd0b450d160ad8344804f009c1ab4b538aa203e25a1c6e5147d2d061388b948b5f16bc13f4b3f97162c444ea4087810e02140d74b3d91ba2c1259dceb913023aea40fcfe70aa63fa2255ce01095509e617a8433170a139418383ef06a909b640f826d170509d613c8275038d22866e682091b9d1f565c18df31bfe2282104c7d504122e0a59cc94b1f212cde486890f03810bbe17783c48d5f05f43574b358c36198e30c84848b53198c48785a8874f0e9c5de83a896670acc0bd828f05052c861fa83d2963b0fd41eb4b1b99f6)))) (q (q (ReplayFast.packedGroup 6 0x175c7bb81fd0b3609f423b8d0d0c9e28a409a897b04f216145aa868f1265181e69081f30b363ddc0fe44638fc2000c13a44618546168a0fec3971f1237c45c18b631bca1eb46fd8bfb077a23045dc8ec703fa3ab478f8f210f963b0c4fa8b610e6d04e609c8b88853f28a44a6413980722e0c5c58b7f11ba37c46c888c9045a002c26585df162a13945c284a91702229c75c8c071fa613a46d18dad0b76343413e859b16c637ac7bb829f02722e2c58a886b0e5a1bbc327860d0d361b7419d41398f36118479a8b0516a2240c34d86f11486285c3278c650baa1c3409b8139101111867bb8b83099637c46c888c9045a368c6d685bb1a1a09f42cd8b631bd637fc70a8ef51f12002c2ef84e5170a12a47d48eb91e162dfc75285e50bda0e5c23088dd09ca2e145c08b83114e301c27485d718522af42c28c1d0d821c443418a2b06751186690880307e60a8c2e8829711823b1c23e8f1f1e421f2c5ba8ba303ea16942d78ead1d861cdc7cc846108c50a7e5c184cb1be237fc70a8b8b0fa62c547d48fd31c3a2fec15786191d4a0a7c79a8b510d362ef4521447d9b2223241168da31b5a09f42cd8b631bd637fc70a800b0bbe17942f68397052e23047638edd16ca3c5c2fa89a31f122e045bf847d1e5a3ab44da85af129616947c88db71b721ebc3034c1d96fe05ec2594bbd91ea193a30cc4d107be12cc270865a853f17b45c184cb1be237fc70a8bfb1dea3e2478588c103fa3c7c3e58b75174607d41f38de716c22ef20fecec71dba2d9478b83971f1217c44d1847d1d5a2ee42e88f2d07ce26d46db8db90f5e252c0fe8f9116b21862119c29f046503de04680f6807300e45c4480b87ba202a288c2090f9214425fec6af11410a7617a829c891b110c58a848c8e672e0c45387bd0e652fd6083893292330db448c4be197c21b125d3cb2312d92e3e2d78c1d04fd2be6347838e94ef175453b4af18d5e12ca404cb810fea1b14404491987e6246247bc08309b100e601c88f693ab1b7460a496d8c2a275247bc36d0f3b0fcc1e745859702175c48085848d071dfc0b383c48b0b20c436284548adb2e0c5c088a70fa6192c362856c879b19b41e645799e520b2a01cc4e7007110465c088ad082114665108ec6885b081c216843705da315a169c2d7035a087610e8584853b173c169403989ca2e1427184dd180e0a7450c88dd16fe0a6410382030af224941b683b300720d7c5d381bf02fa1a0c28c473397061bfc40c896c8e232e0450c88dd183e1c1456486eb0dfe2bc44d646c793c61c42346cb8505ea15542e7876a8a77052c0e444d78d8a14ea14ecb81180e13945c28b7f1432240c14e8b83114e138c26e829911ba1a345878b5116aa25ec3e98925167a0db42a186c706da2dfc60386710cde193c56984d702fa05dc5fa46c78d8e31ac26b8ae314aa1464341851d041e12cc43786c10d8a2b2408b87848d1b301c5ae46838a4a2ff228cc0d500860e3c25943b198420e1a14ec4e5053a2e1212fc6910e6505860bb8b68827305840e44039840e19945c08a1911ba13a45bf8c0709ca13742718545040614645c28b3d0d321dfc4818039180e146434c860b09ca2e144818a1911ba1dfc59e866516fe229c5ae8b510fa61b1c12f8b8f11ee135a01cc3b1120619945c08a1911ba31644f08b51169e2d2428882ed15f212cc36084d1071e24d401c81670d061a3419a805b0f3a227c09c857087630db45ae835f16a228ec200809712320ec413145378dfe15da14ecc0712062e045c188a70cca286446e8b7f16ba2c3c5a887d316aa25ec59e86c70c16135c52a864f0d8a0a7226bcc0716fe12cc0a0c6c109a214a420d814102cd080e0bb820288c73e647cd846317de244209acb810dfe04d426b81570a6d24662a489188af3110c5878578857f1ef438e87ec85270a4c15f4c71859a27da637c60b08392d5e52b895292432d44587892085b3150c5ab82d892db0e1c610870a919725b45dc46078c0e07f44658b591f411e7e3ce879f172d30b62d1866310c630b2615c8850b3905b6147816d185531b60f9859a980b3b1c5e6cedd16c918f61b6863c877b30145e68e1107ce001442943859efe3e347d18483077a0a4c1c282be989b313477f447d9d8e3b742f785f108f931ae02083df01992ff629088e28c7b150c288447d9d862d945f58f1717f90e161c2847d1f3e3ddc31e4c698c72293a633c0d5019e020c36e4c658cde249c362858e98c737746f285a11809266e5bf88031b2234341c98ddd0b4623246d6827d0b362d8c6f385a1180a2ee414c8ead1d5e3a944cd8c2c98c33c6479641f99b6e07e46dc4c5f892e2fac5b384a91d76186a62ec10501a1316e3378c58986337742ca866316b6231260fca19160a158660f85609683381c704846d168130b66c88b7f0cc623143c58bed97da36da5b0cf9912223e6a4afcdb70f4236e21c5c3ef0715172e2e5857c884f004c00784268e3f030c3eb871e8bc70044007895e855f178c157422b84560aba2f2c5e30bc90d4e11585e4853f0d4c14f429386a60a4a2f7cb610bdd2ea65b08f0496cb2d84781425184a22d92116c22d16c90a5e715829696c7370c5b142e78d820b9a5d1cc2d170d2db66188b8696ab2db45c347938f262dfa4bdcba9170d19264bd864896670864599429d92160a72560c72d1581) (q (ReplayFast.packedGroup 6 0x2c3c23081670b5a193c4b5456b956615aa3cdc38b16a21e6a204c9e108111c0e514870294a31b0425d4a3985fa071a51bc6591a1928c65c48a1795421bb41924a1380b2189c5c1430d97161f245a8830c941336941fe8d0c93ff0fbc3f985d906760dbc11f83e30c32015c01883290476010c1ad46078766181c0df49f9945216e41ad42c997162c3c164499b86de18624bbc14d047d23de02c84ef07f60c1c1ab8b8b0fa62c3c28786f70aa62a8c1728977159e023411081c712e221dc02282a1019e23dc06a4991911629424b4cb8915421b8c52b832492c70af45c1492997161f4c4fc449182a224a20f4c1e9038d0ac611082b111f907c651381f0891712442458b9492c319b451c89608813277417485b5081124864908b8892c3101c51d494d97161f244ff492d932a2f1479449218dd214540ab876683e32d1c58581f091fb222c32c83468d8f25e43634689838e0b3c028835683b306140ec868891b30f7c1ec4315857a0c5245ac66f12c5158617582e90ac10b6e16d8b9890131ef445488788c33061c30c47e1849e20bc5f9465780b20af432b4483913a21da224cfa90905102620484488f4f0d2c1ab890312ba24d2109c9911f3101de10980768f3b01fc06a479b883e2d7239bc543102509de625898702aa101c13b472982e22c0235ec8830d7a21c2388cde511b22ee2127c59f17e6093c5b144278a86109a045c0fd01151c3655284ba8d871f4c32789208caf0fec5ce46478e5212c231bc4ef11121864258462387ea0f3a30cc183037d181e02b86568bd30fbc1ec45d1830a0adc51845c3930a0dc43f9459d9d722e142f685e91d9e3b444b48ec712c223043f085899c220a5a2c2c1f304fa34845fb8d0c8adb2304602451f818e1bac15f41359e263abc09a44f58c6a15ca1f4c3dd07d20f52256c77314c500e627380388903343458d447d98922c3223bcedd0bdd11a633184cb1861118646e892c88ab237449b429d853a2e121f5cb7f053223f21bdca0b141221ba1aecb851d7212a457d42a38f16218c5f641d9984e21da01cc2a3007207641bd8543180e089a1a1c3dd07d60f52151c0390485001e79083b9000d076601c8b8b130a0dc45ef415d81c6076454040ad970a3aec1ae8c0c807302b45c18039054605745c442cb85d21e9c1a842a397162cbc3e982a30a1d05762728b85015a2e0c01c8b8b165e301c16584f517022dfc58788dd0686229c3e98acd168e149c0ae86330f0a0cec22a89c70b1a0cea22ac65309aa0e3c17489c3020e0caa0aeca57170a20c40ae434396fe12cc0be8177047e1e720aeca5517061f4c5c088a7165e2e1432786c50ada17543b5857d05ea18b42b9815d06850f3651b8b31116a147a165c0ad170600e41658b8a877b2e2c3e18ad485972d443e98b2f0a1e2c3c5c442a3961e2e220fec40b038d04e61f983d4826b3b0c5e140ad971200e45c18b8b161e2dfc46e813502722e0445384e5170a301c7e984e91e1607f40bd879b015a28645a889031486295c52a8927142612cc36086510d0624f409b40ad9eee2dfc603879b1d4a3bd458788dd053237742728b8509523ea45c08b831d72138c26e8d911192368c6d68df11e6a02b45bf8c070f362c3c46e8b81114e13945c284e90bae2af422a857d05461b0419d8a2b09aa13644bd868306b62414021868f02220724124816b058d0a8e5bf817b096502b6690880307e607cc2cd8b631bca37ec1de82a3099e0cec31d8505160e13645a0883f071e010c34780d51a1a04040568f1f08f90a8e5bf817b096507f677a803917062e2c3e981351b222324116800b027237746f485dd1be237fc2728b8516fe12a47d48b811d72301c7e98f0b1b4636b470e86191d4a0d4c2f682a31e6a3ddc0fe859b03e609f46908d0d145216743488b548593193c37742c78b861454240824c85472e2c3e988a716a2290c47a8a5714aa254a09acb8900722e0c5c587d31f122c3c46e8b81180e250439681391bba229c2728eb9170a3f4c2748f0b026a387443588690dde295432782a31432240c34c8a13022e1b0c36086510d0624f43c142a39dea13945c284a91d722e0460389411d4a3644464822d001637a42ee8df11bfe2e0c6d18dad0fa611dc2cd8b630f5a17942f6839716fe37946fd83bd052e23047638edd16ca21ac5878fa909c6137479a859117d63b0c75682a316fe2e0c6d18d910fa611dc2cd8b81119236b45b18df11bca37ec1de88690b16237460389410e5e0a6445384e5170a138c26e84e90bae2f8431785890f0609e4259863b06761b042678b41145624ac2d780430b4603541f380fd17d90a8e69088030546133c31d833b168213642d7860b08c10a8e60386c2826b3bd45c18b8b0fa62c3c5bf88dd17022504752872d1b222324116800b1bba37a42ee8df11bfe0a642548fa91fa6368c6d683530bda0e5c09a8f3514322d444818699148624941e6864f1a4211dc30588030b363434151899b116e2d8c61685d10f5a186c62f82970c46230455d863708d22d9478b85f50c8e0b2c23584ad058e3c7c5ba8b6d177e09d4164413596fe12a45c089411d4a3644464822d001637a42ee83530bda3bd46f88dff1f52368c6d6860716fe12a45c089411d4a3644464822d001637a42ee83530bda3bd458788dd0e5a37c46ff8fa917061f4c4538da31b5a) (ReplayFast.packedGroup 6 0x27a026c04d01e531265508b00986f0ffc27e4c2d988224ca604c28b181105b60b6816f0cae1dca610cb8b130a027a53fcb8507f60c1c53f4769970a256c3b44c1f9432118212bc55f0ec2020c066425584ae0952580cb0117113076393869e87570c1c1fd83aa9817054c0a884a48d472dfc351852a980f229c1e44c0589ce107c25c4bf7884612c257ecafd078128f651e8a1297d32e2c20f8b5c90930c845c5462587e20a42302c6050c4a121a31fc3070c7d11be13e846e84cf08041468266872721241c98b7e97af0f943c58b82954b20c420387f3170903be02d85d7056603ba128c2511b6e08b44648d911b1e2f5c6dc424980860922372c3df0dc90bbe1778b8684ef09dc5c3440988122dfa3e7caa51711013e0278b848c0f02dc3e7427f8c0e09fa2b0c561170d230e4bf8c5a850b0a1460545979186165a2abc6190aad2c2e4618b0a853b031c14e451f81b6147a16cc2d917152e9e48183ce89e306642784315862a2e021b4c37106d10ac61588b84828b25e40a24a778e5a29da38ac97f0e2925b64b68b868c7b18f45c5429f853e2e1a59ecba7170d2a9e59e8b8692df25bc5c1439987322e2a1d8cb83076215da0f8caa703e1188e3118b86840b081462b4b9392fe2e4a5f0c3e307f1006e00d801703d12f7e010801d03d12f4e2a883a08937107c24d4bcf808603325dfcc1f170d11ce17f8472869720b44fb402d86aa00b41a54bbd89622f4c25d46698cd22dfa1dfc50d084a0efa5b9c61907810f9e1f38b8a88df2dcc2374acf8fc6090237dcacf17151b7e45184b085c70b8c57344d78df61b7c26b447588f22f3c23a4bb192b6156a3bdc17116fd074e3bd850880a301440e944ad851a12b2439c873186e21ba5d1caa116fe1abc0504b9984121f4c3e4843b17052e3e08286b294a722040df47e18fc2294a5b6cb7f0e42292a35ecb510f92242435e486197162d444c9892918a221825adc64f17152d4e3e48b319622149a4b5cb0f0ffd08ee5c283ef04750cb64b5832d0a512c7600a801105ae15241cf40a18d8212ca03cc3f306da2e0c1598a7d1232025c11480a100f2071a237cda317022dfc6c784ff17d101ee03d846e9633137427188e2961b0c1c55146438f92190a585c59717710d3e5c38a1917122c3c5508b3d12f62a92198c86303d10bde51a8330809f08941a7804f00aa071c17b81be83bb06fc02980f283ab2e040ee81c7028e0752130c151057a0982580c6ed147d2b86588864f160503de07e80f6956b1b6c5c142ef86a20bba41bc4e7106d284e4818a3a9377240c1c047e18b7a2e046d28dad0fc126966f287d51c021eb24c8c551075525ce1f7830700d11f9e3f381d48b2f09f42de8dad17e6379c2c9859704fd23ee182842116a523de2a883b304062292462c6c1064914f6182853c90470dc41ef83688fff2e2c5a889850a1908e65bf872104711f1e39784b08eab2dfc0f0803b18351b9651586828d3b2dfc5c0869d0d9d001e0038f1e896b130c25a469d96a22dfc5c0842302de1a6e1f9823f079d1a2637287548c9320c4324465788421b3a31bc95b1375181e2ca8b8e8b5f03f44d2456b9be623122abc1bf15c1146e6908803118d144e33385aa89e3208c326435d9d4a0d72201cb7f06ce1c842018ab31569100e5bf872106ce15aa0fac973130a150c28d41ed970e261c34d41e99b6e36e40fa8b7f09fe2e040f681e887cf1f4c28b4369930a0fcc1ea43619a1a34844018c3084ff09f42de8dad17e6166c1f38c631bba165413f8b5b0b5d0d664518b9a868316d4447433f95421182158c3fb0475027e5c58b0f013d05164818c58813f193c286409b86d20d8204ac34f013e0d2a02bcb890c6e0cfc1a0805707ea01645c58b0f013613bc183835706b202541b8898509e1025604a84250dde284a04acb8b161e026c0ff8b830fa61bbc47b850f14aa295c37b86a3117a16ac3ff8a6680af0fbc19f8b8b17122c3c30384250136100c28986ef1706155c28687dd04120d0431b84ef060e108c210815108e21a7402b82b10d4623544838493092a1a2202bc69d1706051412a82cf012a0d5c02b81be8807181c1a08659067e2e2c31b809b06e225f44c6898b0d46195c5c18403056205141f784ef060e108c21085510f8e2ec402b83568caf22a43e989908c0f0d0432c888b067e2e2c04d81ff17061bdc202440384120804201434197120cfc5c58b0f0c6e026c303865717061f4c1a084250a1a0f7c580434187f613bc02c809b0cae2e0c183835706b22e2c3e98b0f07be2c0428788f70aa623ec551834105ca20f2580c371130a2c72049c09304a92b3e1a6850c8c0f2b3c2128b89067e18dc04d8b011706108c21086069603290c2ec4acf8c6e0cfc56781ff17052b3e5c5809b0bb219b437b885493ff0a6463545f1872e17c219fc41f0c6e0fec02c84ef060e0d5c1b684bb067e196a3d3ca6b037d18de1f78b89154218dc50c88dd09de0c1c02c87a68c6f2e2446e86370fe60dac21189fe8c6f1fcc1b5836f0c6d07c644681f0957b1ec43dc81c89413220c376852c9113185415f427784ee1a0a3cdc89d06a1188e4bc8b1913c22cf2127c8c9049e2fcc13e8a091b59026e311888901361e6c5c58b5108462e2446e89fe9113188c27788890962060c11f4abb8f2e14c2311c79b17162d443114aa591ba))) (q (q (ReplayFast.packedGroup 6 0x317a659c2c317150ffe2cd8bd085230ffc14847ad8b5a1eb2649c8dd143224d2533cb85146a324a32fc65f14cd32c66f88bd0994b2e0c45384a495e313445784c998fa621ba62ccdfb0b11192632481c083e707cc5f98b6314f631b2624ccad1b5a2d8c63e8c379b2231b223ec47d170d23c62cf8bd91b2213fc4788d8e88fb2374591847d0b752f562ed8bd482ff32b40bf4b659dbe2d925d4cedf175117be76f85ee94433b745d445e79442179a619ca211d91230646085e6983b230476442979c260a5a5dcce13177109461288de896f709446f5400b84a2002a116c22d1bd12d4e1168dea8b4308b40054393872616822d1c3930b45167e1c98de684fb09f42cf45bd84fa16f20f9c1f30b3d12ee36084e9097517a636685e892c32d444b041d983120762303c0c10c0d064e0cd8193036a0cd448187588f8b2d4464c42fd85fa2e1a2cbc7c518b109fe2cb827e9187240c461487b8e42227c43f887a963f2dec5c349af935e2e0216ec2dd1715238e27388e292d725ac5c54a77857630da4a4cb1f129128de6248b88931703044c540b9817230723e8cb5317150a76062829c869313a41a4453f86de14fa0d0c98d034107560ea8b8089af295c26b46558c5e1f4432a47c1920a29da38ac7c10e29164e69088030b251d9e39087e30ecd210648188408fc328dc69047ad96fe220c61945859c3a36941288b831be232942c2822b0fc21eb260bc3f3182d2f562ee8bd504551eb63d68bfa995f2e0c6f983e50bbd32b60f985bc99570dac3554ca9970637cc1f28c0c994f2e0c6f884cb18191eb66f58dff0f5932966f88b830016177c2ee84cb1bba37a2298c53116fd1dee02b877a994726141f98371079d17de0ad845e8b2b1cac25145358a6a17da2b5c5950ad52ade55b8b7e985b194c0684199913e0662497c3df07a515ae234856a824f0db43f9411f823e049c2b9409b85ea30b4497404f8136013a650ca2b14323052526c6391499189e5878b8880b30164313408b8566022a64fc6c518552dee5918b7a993b139c3944c9b971625f459783989933109420f8a42947b19b45a88a3c992f04f40ac8386992b21dc6138878843f087c5c54c93970a240c3464c91884a12c23d4cf991f362a3c2498db71b72006c45d8b5916fe1ea4478c1e5170102b605688f117d5323e387868298e723ec6394b67883e147230dcbeb16ce2cec30d4c8d87be26a2645c6631783006c3dc8bc0966f06341e341cf9702016427981ce8fb32e0c45987010589160603e89fe83431f642c04199837a06d40d081990f2a2acc2b84637945218da1fcc3e307f11cf6550873c8a632cdc2984c0582e230120eac1710042007400c84e703a930be0a98737883e1cda556c9f3102526be5568c2f135d1a8e5bf80bb016e2a842d686a281eb0fcc07a482987e616ba135c82904d62e0a644cf1f13d63c824a6cb8b12fa253226fcebb170a179c2f68b91118112d626f84b488732e0c2a2843885230b041484ac195822fa263fc5d711661932560cac106e231fc1f983ce8a3f175c28f44f5965e13d2643c4250d9d321615b84ac8127154c597809299070f7c5904c8187e60dac1e74ac18d2e1a445aa8b889217242c5604aa981fa2aa263fc69108622e2263ecb811b4613fc63d4bd5934a2fea5d6c7d50f5a37fc455cb9b1be11e6e5ea8b808693016c1a4832a85572e0c1d888ab0f350a1e155828688df13742718b9484b711bc2d140679706023c033825a968700b40e34b1d815611e22f5cb431711179e2f385eb16763b1a573c4ef09610c061fd809706022c72442c2f915ce02940d5459b84fa166a326c6350a3f290435944f1910a185c591851e87db25644ab84f107da193253ec36d14f912de26884b6925f0bd45d68764839f2e040a881ce898b24bc262409d813a02941d44c7b9b5a2fca5d9cbb31705135e05c80bf01861f6c26b4c7989d21d32368c8a70da1095e5c383c51456095a63bcb8f01a131d6041843086870f541a18b8c98d72e2c5c38b1518d61362639c203037d238e27484e511c62e12635c60d013d319645683c888532e2c21482dc8adf15f43fe856e884f13cc2134c0d9bfe38525e3c02d01552a2e5438a8b172d0e962378bc680df2e1475c84a91819019e033806f07491e966db8db90f4a1eac5cb4ab9884a12ca45dc7b9157116666ee83e50b3122464488b471175148e3e9852282af055c5c546f98df2171c12442e3847e0b8a631c2dd1715310627f8b7e93671394258452b827604b4295491f970622a431a87848ecf1bb43b348e393662e02427caa10dda213a028cb8103c20142247cb830fa6247a244caa10a290cce5bf8883066509be1378489091e238a09fc13f02961fb241cc1c1106229da136cdb91b6e381c704826d107212fa3a6cbbd0e9a12c2497cc41125d30ce37686a2966f30cc29745878aa22292029cb81030e014c18a4389966e0cea17ec77f078a27b40e442cf89ca107c2c34225915a088445382471705059600f8021170a0b3c17e84e50449055e2a18388824315dc09084a4822b055c495816502290cfe2d6833e98bf2dfc2dc8332983b02dc2038c1c98b725f45c349db8c5a278c4ed4ab98f622ae40f4498f8fa6263a17bc2f7170931665c18701114e1c741d84c578d8213a425c4b3f8c9e2cfa4c5cb8b1316027a625cb8b12fa) (ReplayFast.packedGroup 6 0x128e36084b8893f169c498447b8a9613f20b4cb8708f62f740b4842517121bb4248416997ba11ec5c486ed02d2127c44188fb09ce1a8c248864f039a1864258449f97ba11ec24f842517121bb4248449f89ce2ef223dcb7f02d2025c1f9816f11ed112e0058cae857f21f42b841df8d7e077a0ecc6c5094505a60b48b8683133a945c28eb9095215b20b4cbdd170605a44068c1700ae2e144678b890dda2a84327832482d3305c2738bdd02d22d441f98b890dda2a8419284250a0632044cd84b082d3139c5ee87c902d21764411868517120afc5ee8b83182e176441186ed0f922424441844b0312127c0ec866f15c21ff453a8ad30002186215fc315096105a660b80571d7238746908cad170623cc6d28dad197e2d4c6538bfb1d4a2c4c2c288c1170a12a423b880317ba2c543e48b8904862a8446e8f8913f23ea4686851b1996232c756806f144211ec60b8b8915421bb41f98057170a2f7458a888317060db46508ba7067e0ebc19281690c9e183415f447b9fa615fc23d8a570fe23cd477a85908fe31bb444189091842249c3f84c1797ba305c5a88cc908462dfc0b783f3047e0f3a664cb7f0d9d305e5c38c1698b71c2428a4c1797ba1f2460b86850485305e5bf86ce963b071c17f8b1c97eb229c34e4bdd97160db45c5841f0a86089a4ddca191375258e686851a8fe316ac30687f1046122ee45d866292933ab4037453d880214f2206c213130610323dccb491291136e4b184da84231ec43dc8210944328846648ba89557114c6448aaa9603084c4c18b968a03025c1f9850095cf0f7c1eb4aab8f3e13da50fcf1f1e4207d4302882c92ab3ae45c2851912a928161b683710ddd20364c68c28815b3abc76180ac890721f4241426b9c1209ac703401f8042007c0714605818a031c54045d381b2036c54041f5802e0064071410783ea2e2c0838243170d12465508324830f2e1c174897e820f07d408383150306061c11f83f3079d0c565c58b110f922d4424f850d0afe295c493430d839a27ca083c30d16fe041c02b8b86820f07d41868b7f00b6041c60b8b8b170a17342e9831504862e1a18acc17170e2e2c3768b110f92154455088dd160214544b4842514aa193c53484910c0a2032186c1f5062a1cfc2778a05190e0c345c34a058fe62fdc11f49d5876631ca18ac05b020e305c5c285d7062925562548bcc8fa32e2c5978c5b183a10943e84107970625540fa8b8b16fe1bb44418b11170e090c46e8aa10d46041c50289d515b228da4eac7d10c9e2752502cb8711ba2e2c12186ed11062c4459f89d58c1a32e415f816b091125564aa83f300b619dc1e784e7047e2fda4aac1f517162c443e48b8717162d444c283be8837159c5438cd084232aac0f441f58836081c0fa82c2821b04345fa41f583ea255420d81f502e229ac108495596fe015c5c3421195ce10ac10841f5970e28144ea86ed11062e145c1841b16462df4550890314322374083875912aa0afc5ee860d1206107c0fa8be9069d28160b883c093ab2dfc0b883c09293287c4a447f18fe21fb24b2cccb1bf518f64b28a04883733ac5bf86ed11061a8c5508b8711ba2c8c20f863d19462754327841a99d7139c20f8bbc99d318344bf89df057d25fe306897f0ab927565c3860d03da2752502ca050381303e6078b9c99cf186c77f4ce59b5a32fa66cc7c9171531666f98c591705332e2cf882f17b1331e5f58ba8906b146441a49bd9d5a26f262ccbd919b114be5ec8c0e8213379462c41078212041c29749bd9866332a41bcbd1198d1dee4f988368897107c225464b9202192a22dc45b0c1627244de41cf97021dec0e74ce399462c0a670cb831be60f946084cdf85fa0d9a66ecc6d16cb22b46904835979a20d45b24cdb87ca1c4266ccdfb173b0f9457a49959bba330a299c53313292ad64bc82ea890b2dfc27f8e1d1b1e121455a836094970fcc5ce434196fe2a8452587e3068207223cec0fd0f39335e2648f0b1e252cfe59f8b8a86370c6c06a8c2d00861182222cb8509ca111266acca71bba269260ec4ef17792eae7568c1c890b200c6868d211c3a2dfc27f8d8f06c2121436d8df28a632dfc3f181c90b6a14c2244c48917111a4e0418693185908e611c8b7e949b1c845d54239910608e203cc3e307a5019e5c1821900f20acc1f9806690032a8440044979d5e125a299ca4d170d1486299852116cd192e469864a99a706243978b8099a32a140e44a8d94522d5201fcb7f02e2134401f49839f322a347cd40e381c6260a667c27d18fa3642666c4ff18da2f421d5c097075531266d18c48917722ec5e84ccb979a2d94664cb3b1d85244e1fa89128453025c114424780aa091a663cbff0fbd31be0bd828b05052f6e5c3898d18dd01160c6804a804f0114013493f99460dc40ab458f8e56163a026c0ff0099215e4a2893f1269136e5c1809709b62f6c42b427d84fa2fcc5b18a7b0b3523ce3de88f2998b198c0f48bd09987303c57a8bb919830f946584cbf97e620bc0f94cbd97a220bc2d14cbb89ca11d2127c1f3049e348265ccb871646157a61cc88b079110e62a1830718710b2e4f0879f0595086e10d843888232e0439684108f5b2dfc55087ac996f0c142144445860e0fec2224a0994122dfa65acbfb09bd13e627c87e298bf2d4c3ea4445970a11140df48939126)) (q (ReplayFast.packedGroup 6 0x11de23b85f48bdf17bc2fa4397872e17d22f9c4770be512ae2f785f2885b10b42554a0197b212aa30dc61b175127665f58f0090e30a84146887091e32d441e7426d91e209b220cc8a708311eb647887ac931723c44c54593997a096a05dc5931a42200c21640b7817602da478c17f11e126fe157869e93372f5434f43a589b6368a085cddd0216218c1d245418f3e150221cca4912bd05b60b6899a863f2fbc18f4301883e2e1421c830109ca18fc2224997829223e2486c4d10f331abc42247959716265c52a839889f32e2c3e18b3088f724345b544418f2a1e6427c417f82fe1da2130c44104c10ae615c847a84c3105c1304995905a31c235cc6b9146615624c5c99503ca22d20ddc1bb1835116e5c58a2912fa2c3c46e8c4b0a2e197422d45179716262c28b499b96b22fe4302886316691fc60e088310fe122465848a9f112113ae275829084c3025c2a8826085bf2e2c5878c9a85ab026416f82d4870b3ea41c2498b98a2143a269cb87161e134a016c3070059261e1f78a7892ff28144b9494d885a37ea4a5cc590fbd25265c388950b7513ce18384f308e124c61e783710b75224e453870a8daf0c243fa426d981e13fc1368d910dad1ade5c1862d103625ba2e6c5b30b99185e5c386170d6d213e4498b7e8f63213c5bf41f99bba2e545a081f918211ade5c38ca3033d187602b8d9082bb363c5bf8ea50c3a2bec5ef87b102b9168e6ee8d8f1be2168c5c18b7f191630c2185c30b06a113d627a8b828b9b1adc2e68bb09213240c1e747d78fae2e0a45acddd1b1e09f46f28b7f07260a5445a48cb90b62bd245acaf510c637746618af517ae0842444cf1303ea2f0a367c6cf13691f661b8897d11d51f5e3eb87d887ff368c1ff8b8090b7216c5c348619bba1f2c5ba885b19890a8e6ee87691bca368c5c08b7f1b22166c151485b84d6291c47f478b9bba1ea45e88bff0f16218c5b044199706088445683f3012e106242cc58919820a5a29bc3ed0a6d20d6380824087ff2dfc6c784ff07fd20be4188936815b02b477f447b87e211ea406c64f19c51bd60c58bf68d6b3c7c79087cb13ea2d8232cc8dd154227e228fc659115a147a336cb510cca16a41a686f48c5716244318589052e1e2c5f68bd08a3f18ac35a851e870b3dfc33683848ffb052412a47f18c9e1ab23d6c2a30f5a303c40e83928fab3e2430147d193b20fb41b143859f120e123d6cb9d05451ac635889ae854737c46fd8b8315ea0a8c66147698b7a333a3a6cb8b165e1d323b3cb7b0fa91d364be850e8e773bd40c44169970a29040b446eb8b620a4a373c3f30b5d0aae6908803072502b605682aa828f051c24a8322870b180c1c246d787262bd211ac23503911b0e361827c8d9f2f2c3a3421f8396087a030c061171115b65c58b510ad91b0e4178c7a8d473c4c3028bc282ff07cc417817e8cbf3df432f469f9d722e1425485ec80df3a9403746859b5a2d8a336ca2d1f2518064a586008cbf252c7c946479e323cba2facf170be9177e78b8f2e8b4316842ef45db8bb6177a2eec5a10bb9002e00585dc89333f4c24c45b79fa616da2d8cfd30b61167e7ea84988b233f542d845858106121a2bfc3e314020f522b8cb511715155644187668a9703142a542cb93ba0b2a23dc4e308f5120e3de84828a9f25fc5c3419f951a2e1a05bc0b70f59064e0cf81928a7729345c04503930e197a12ac25517050a462a782908437086c5c14393885a0e4a24fccd31921126e05d898a817319c405c4491906a2552216c27d0b3d0fe66158d0c82ff05fc5f9433f872e17ca18ac3e307be0cfa155cea5129105a63b48554827f193c2f54107970a29041954093956e1cec29d4061855605a415e8b87164604fc0b8816f11ba10b45c587c912fa139c0a88c9d062a321c3678b1715aa27cc2f5870f0126073459e8061020e0fe439a849f0c922e121fcc3f9137e0f12216c13f02de0aac21686cf027f2e1c5bf849b171612442128b8709362e2c5bf86ed11061a8c0b487c90922193c30684e715422c8c3238ab70e7604fc0c344918dda124224dcb7f170e0aac3528afd16fe2a8444186ed0e761a8c0b482070dda2c8c273849b1542237417884910c9e1b5c0c3431582d22e2c4be87c916460c545a883be86f336440f9827d045e34846868379193d127e5c28905062e0bd424f42ab82d22e0c1558b870a0615b65c58b2f1299140e28181710781140e1618b83170e2dfc37688830d4605a445a86c30ad90bce48183d085572e0c1558169170e015c5bf87410fa10aae5c284e717061ef40b485030ae22e2c5978b11170e2b542128a57055605a44188bbd14a21d3438a8b7f109a1bb439d8ce88557041c52b8a55084a05a446e8b4716222e0c5978b8509ce1ef417981710972128c2bf86eb10321454543813d0e120aac42c8bf510b625fc34f8a748aff05a44be8b3d14ae295446e8b11170a0bd438b876b008615fc5c181690dce169c5fa81c112ce1e0434e457f85d20a6412b42f391ba2dfc44186ed15420bcc3518ce9038115c62b88171078115c65c38b7f0dda2a842b68aeb064915b620f8b5c8a97036444445038bb22e0c0b48861083e2d445ae406f9d5a01bc77f44fd85420c6a1bfc66d115216aa0b6c7a917a105a627e841f17162e24212816906fe28da0b4c16902da2dfa27ec1690e25) (ReplayFast.packedGroup 6 0x62405d88471d4a368c5c087630a7636444648c7b16f634342cd8a010996162458984a9161217942f68b87018e2e2c0bd8a3d1e6a142c3998f0b190211dc2db89b50e8e3c7c790882b17960ee445b88a1046e3024142802f057610d205dc0bb0fbe191c2558bc31e6a15b42188f0b01063c4c45b8bcb11751b4e5c583f30d9f2e24298854b07a516960218256846b08d4359421f970e2c8c5c289031926256c367821e8b0728943d2454b97122e1c10a884702f62e1442282430d8204fa298c215108e2e1c46e817b170a240c2188a19130a18545ee86c11089130631b8d0c8657240c19d42318fbe08665c284a90be206243a38948842f19646864215842a0b0c10b8b7d0429085e5f48b7f129908565bf806700c22e144418b810e42368c6c788c909fe31ec5848b7b1d72132c10a8f350432176475284a9170e3bd45d685e50bda085c69082310b1206241958b7f17162fd45c4432b9e160e5c1958f1f1e4227d44f7834117110cae7c4806117022dfc27f8d8f00ce132c6d18747136a11ac5c48b95109e26646868f130176313210bcb8500c22e045bf8b8b170e019c29d821717110b564558bb4846322ac5ec4219842a1b341f983ce842f2dfc4678b151106163c3768aa10486152c2988c290fe108565bf806700c22e044538b8b0f862d4436986710cde282c59f8b88817702ec5ff88ab0b49074e1ef82d481df2b84789406781de2e0c59980ef1706086420f8c63170603bc2a2836d18220cac03340ef81de2e0c2728215051e05ec5de842102f2074a10ac0ef07ea2dfc5c58b870b862e242828a17016e1e345aa40ef971208c45c388dd042a05ec14780ef17162c545c28b8307e6025c2c18509042e161c12188450a0a072c360838f083a1834527864f0e1e04fa140c7cd106e2ee209fc653170e237458a86dd0d06183409f4215970603bc2a88b8b05660fcc04b8215065623b45cd8b83012e0acc0c6828117661302195c06117022dfc5c183f311be0f3c3668b9a84632e1c5c58b8307be176404b884716fe0acc3558215047e2e240e5823081df2e245c58c1102f62e1c4be8b850f922e0c0308b8107e6025c28280ef09a6270c4e589c715aa303c1954c1196fe2fd45c44c0f884a0d925fac88300c22e043908b8711ba25f458a896d06660d04146804313be095a5e2c3490d7504fe482813f10611f3e3298b87162a2e244b48aa104861b7426a897b0c1a2a943e74a39991a2e7411f42d58d9a196a118cb83162a220c3e48b510dda3084118860d04020b5235fc7630e0d08d635f82348bdf2ad406387b2863f0c1c1fd831e8bbf3c2c3a385df0f962dd478981e90bdd1ede3db8cbb029228e2527c0830d1e2f3a0a1c143064520064e58f0a8e8b25a440046479dea2f343a28b868c733bd45c386390c8e26d42fc8a4f17291d162558bc3178a16dc264874497e72e043f181c9027a09023a8c635165e1d425e0c41510962f020faceb916263bd45c389550fbe07d2400c6ed170e2c540f6880097d726d45fc85b68ac31bb45c38aa1143223744078560973b01542f14b4396fe363c6664b1f9a1a09fa2e5cb810f2e172a444cdf317062f645ce46cf8d9e2e1a3d9cf0b1dea2e1c3a385df11122f2a2d2cd2110061692224c4491f121eca4e9c5b508a918164e9830e8227044c2b041f583ea18145e24ab59dea26f43ef86a39dea2e1c3a385df0d4610524a6cabb171120766368a8c901f2ad45bf471d8ed2368c5c088c70e3915562da85548ecb02a45a1471d929a20745da421f92062e1c46e8a1916462e0c341811319260dc43b2845d101e185458f81230a8606ac1b88b83070e1c040aa841f060a087a065c0db0196031c459871c893b139424e4abb83da29e255ac5b515751b3e50c8ab483f72e0c45981fa8d8f2c8c50c88dd0d8d07d62558f0b178a16dc0fa86ce8e0f1ebc383895e97bb059c5df4bc59e16331c23b85b7136a177c77a8bc497b331246d18b8116fe363c27f8c6d17692f063a38bb9936a16de4d185b69177177c45d4a79970e26144b48407069d24b66308cd70c8d156e3f185b50ab50a2e145817b050522ee2bc88ba826b3bd409a8b8691770a942dbcb390c0216da2e9c861003e24b2119c9bd072e268c2ff8499046616c45108a791671007e00f85d304ea22ea5d8cbc304ea198a4a4c9b517862ec2375c7c1129116de51085b70dd52dae609860309322dac1194bb19e2626642358b94975328842d84b959826180c24c829316d716c45b1c4491eee1eca570cae117852d7657a8bc1151929664de8a5914412cd64da8b319672288209ac7470bbe218409a400b95fa002a588c25100152c265bd800a95fb1b0c5bd4ae18fbe2a362978a87973a32c45dc4275803e07d413a48378e8e177c78f8f210f963c4c4fa8bed106e2f0a53cc9b50e8e177c4308a4c949337cc5c183e50b41252e75c8b851792292224bc49719cd17be4a58bc2895712ac56885ee93e31e944f8895e815b3ae405647a385d21e8c1654a758c7e0b5a526c49719ce3c4a524c4a9198d25962548bc2902b05fc4b2471d8e3a072437f8814946f14bc42c47ad865a0f1235ccddd0f5a22d2129c27f0ad63abc1294197833a065c35c46c38b7a1b0c3b44a2d989232b467244499f4611222dbcfa10b6d28867d084488beb3abc619459f9f52167a24ccfa90931))))) (q (q (q (ReplayFast.packedGroup 6 0x49c02b8b86824f2b7409382cb18762e0445385ab0cde2df453c42cb85960dd41b988a3078d0b2e09382cb15962b8c57283ef17122a841ec8a2309b216345c3897b13560b3c488852885a7046426c42cb95ba2b2c5718b2f0aa625fa130c55101461df413042a58a3e343214ec0c91542155210ac299042907b63e48b810ed231246868d2107fa0de20aacb7f1b1e232463e8b810e4213fc6d18e1d1112316469083f90b3501b65c48155001201845c0806d17061b6c5bf874082ab2fa40aa800900c22e1c0f6806d17062e142a1841f12062e043de8b510b1e328c47a83f30382193c000825906122fc4165415582aa01b4004806117022e0c36d874116fd055620f8b8500da00240308b8117061b6c5bf88a70f7a05545c38715028a0a745a48b4f192a21f415284e917790a965c28a3512061ccc5c187bd14ce031406c86b70b2e2ca419a876b06c61754473863c82ab107c036800900c22e045c186db16fe229c3de8c270cde0a742418c95110e05542748bbc853b2e1451a89031706229c3de86c511ce0d8c22e83b10eee1dd417b41558ce219bc6138b85146a240c3998b830f7a299c1e686b70c5a206c5948abf066a209a036c29d054a01845c0806d0e422dfc535872b0e5a2e245c38a1902aa1c1404183fb0e6e053c15f429d80c22e04036872b0e5a2e245c382d303da1b14000815511ba2efc20f82a50e5e2e14481854914fa246421488a1061231e414e882c85a701b40308b81171207b436282a50a9209641848a7c843b2dfc55b836713da1102036c06d06da2d4420f86ca80db002403682a506020b4c439821d083e152453e8a07061232dc5de817d17890876004806d10e619c433782a5170e0c0420f8ca3120628642a48b890e0a193c0418a7d06da0c1410e82ca813b0904557809c85a7107c5bf8883192a08243e482dc854b2e245c38979054a01845c081ed11ba2efc4e389c305a6107c39786c50002096421487410d761f1c1a48b8485a715245c3897911ba2efc4f282a5083e0b4c53583ab09ca29d2169c41f170e25e446e8bbf1386271c04b854913ca28643828083167a11f4036800900c22e045c2890307e60d8c1b6899104f20874288830505fe076c5d18c9505ca13f2153cb850c962e22152c06117022dfc11c8721170e25e42b08b88851f124459d8bcc8453331c5c8861a8437368c5a18b8080db01845c088a704420a3c04b821b045223ac03682d684532e247bb800900c23e241478f0b06020b4c1528b871646237450c8903012e107c2a28b81115a0884153800d00220b541b88aa70de20fcc205822911da071c5d1890d03b6059a16ac2d3083e151411342a780c208845c088a7012e086c16c42a58f723bd45c38da31702229c2258e1d115a3484624876717f626fc75c8903115e227c61a8b7f04720ccc3d88889090a2a842da8955179202b45048415072e1a8c78987710ede0a942bc82a685a72e1c0f6822100c22e04453828f012e086c1808903083e328c218808307e60afc00681cb0022193c165cba3170e2c8c46e8a1905962bc464742cb970e2dfc05b8744857f025c16942a79672180c2cf82930b2228844c1840d0a8d0a3e5c4828f09ca107c1fd809700da18fc16b87bf170e25e45918aa6851f107c0308b8106da2e1c2468b89170e25e44b688af113e1ee446e8979170a240c51a8623160a0cd417789dd05962abc54c856715161a32144cda317021da463d84391a1908de3a385ff136a126459c8ba9052508963ef8f0b0bdd01b60308b8100aa0892035c82107420eec035806d185a0f12014c02906ad01965e4849717222f0a031c3bb0742019403180d6843f0dc44c28a14842b2e1c17481c90aba0014089c2e50d25033e1d68b8681972e1c2c1870681770f7c32d409d95561bfc2be85cf0829020650c80679326249c420403985120a9a017cb2f0f8618d4065400997d200241f78b8709ca1bd451c8505162a170c5c48039005e23743828b17084a10842f58c8f0c1a2a94418836f088900be5c4800902f600ba01ccb890012139437a89b3177a00be0c685e916fe261c1ef8aba80132e1c01780670f7a08540308b81051e229c5c48009018e076c40c86ff09e22ccc399870b070e154c04c836d07e6328422683a305ca2fa45c38ca309a6319c01d882c80132e24017841f00ce1ef410a884702f601845c088a7166602ec5c28215108e00bc004836d07e62e9c5c38ca11666150c5c488dd1646107c0bd828f0a62328c30b8c1512f6136434187cf05ea020c36084a300722bdc06a809d010102ee65980a1043d00260048061170202ec10a802f083e05ec0308b81170a0d9205dc0bb170e2e243638cb28177299c6594009842a00bc5c38b8916462ccc46e841f00ce1ef40bd80611702229c5c28b2f1946163c35b82f50a96033c05d88310d9e0d94319854f0e2a183420080090ae621a420e88170afa289c16540bb81761daa067cb871646173c2ea81870c9e192205dcb8716460854423847d11ba00bc20f806702f601845c0828f114e2e145588aaf18ae1c5c0898043144e2894067825706a21d240828413057d00be77a8b8700c2368c5c086d30ec6019c5c2853b1b22232463d8b0916f6031c5c58215108e12a47528f8902f60a3c75c84cb17123ddc2c786eb0f9a34342cd8a010bca17b416a85891626) (q (ReplayFast.packedGroup 6 0x12e45ea89a509a22fec75288c10272182453485e1013e141c3bc86550c5e269c7908ef50be2268c0cd81890e8e26d459c860309320a4c2d88a2116022fe40ad808d07e605bc47b83388273343413e85bd16a601846ee8bd5134a2fec4608f351f12120415f813902de1b9c1b78c7317f23bd416c406b9b46166c5008bfb055e06d45148d0d0b7a364413e8b531402177470e8bfb055e126c61f86531e6a3c2c30485e1013e195461489a71bba3c8477a8a8d0bce17c44d183f30dde10945bf8299095201ac4a08ea480d73bd479a8f0b137a1d1c4da8b3916d6180c4cc84991e260a4c5e185b10fbe288475c8bf9060e01aa0dac2bf0272179c2708ef5033a2fe40d589bd12aa3a9427284b683572dfc7c48397134617fc24c82930b62288459c89b50e8e24b478f8b7717860df40998aa307d63ae4419419d80fe03f406841278b7a09f45a9859b140217745fd82af0bce17c44d1856b0bea2f343a38127136a13945b584b713323a94526419b860e0fbc24e88110e7e2a8c4bb80aa828f2cb40b98a25164e289c3d28a291a1a064479a88a71c3a017c5978f0b1f1230ec2a988f312ea1c8443f8ab306ce37741ce8aaf153a159c5c4871f161e126c5808a890dde1784212849d1eee3bd40cd84e7028e103c4148c42833716f411688031a4205fc4d28bfb1336368c04e851b0be22a344d18955046d05ce4538c3b02e625d42d5888d10fe0e7416b8b8882e7017c61d8b8911ba2c3c24d81ab0d8a05cc305841c82e7017c5c481ab0e5e2c3c377842516fe0b74597819117122c3c02f86ef03561cb461d849b0d8a2dfc52b82cb0b16141c6c888c91a1a09f45a985dd1c3a237441f89ff1d4a0d4c21282991e6a229c7858f8900862f3c06a825718d63bd45aa8ddd022e26945fd88c11eee066c0de819d08ce32240b9889712be17c444c89a301fa171c5fc82490bfe173c24c8b8f05260afc52c85b083371cbc58788dd01422cbc593872d01b6066c064816b058e09220cdc19107ba0f84080819b077211bc3e3419b82021b1408b8ddd07ba0f846c88d0d04fa229c70e805f165e2c9c61d855313ee27ec4fe85c50c1e1844309824d03363c7c5978d9111922d4c2ee8ea506a626945fd88c107c23cd402f8f0b1f122c9c2a981b5098e056c1678df106721c640a98af510260b520cdc89703360b3c13d8f1f1b22232413e8b530bba3a941a98ddd134a2fec4608f351e163e240a9877910260a8c16a427b870e20ec13d846f0f8d0b761c784b285b337c411942d780be30ec38f8aa111ba126c5aa81190ff620ba16aceb90fbe0862167c54d04de2a4c4d640db818e036c12489950b810b2e08c8b5483572e2402f8b0f0dde295c46e883f1876126c5bf88a7165e2c9c437887712e227fc2698b5512f61fa408c824b0ff620c430f8c2512660b344ab895b0695064602f8c3b16a223d45c381910cde30845c44191832206ac3908b7f05320b2c45b8c751711064661d8b5111ea06ac3978b870e560c84453805f165e154c0c88a2307be0f0c4818a13108a1b045c484d30862308458787c5075e324c08b8ac9077e31e4416893d18321e0a0c8c19118ea2e220c8cc3b16a2141c5c381ab0e422dfc14c88f50e560c8402f8b2d164e0b2c0668bcf13fe240c50c8a13145e2e244bd8a43183e1314530819114b60fb413c86ff0a810b2e5c381ab18762d4447a872b0642097c50e8b5517110afe4018b1b1a421ae458581ad80c2368a0d5c8a718762d44437866f11ea017c5c38c211711069e2cd8c6d034b343447e8d20825729ac4c3412792aa1d1c4da8b6b167226643018f13093202b4149856b0b621ea4510409d95560274253410d9dea26f42ec8ea481cf241448080e715b62b641f9833b11e22e1c32984e1108a23145c4868916a9039e482805f18760cec5c380e715be31ac5c440e7962a017c61d82430a19017e56e8acb15c62814073805f170a240c1f983ce81cf0b2c5bf8b89024e2b2c5728b8701ce2a9c63a8ad307e604343608a9f1532107c6028b81096630ec56e88f5114e2cbc2a98a6f19a605dc0be86af0cde325416b81ad057e000418281ab013227ac1a28abe821b049c572805f170a2e1c0738ad315962e2434c8aa70256286446e82cb16fe0a6456e8ae318762bfc5f281410cd2069c0d28b8114de334c35788a70cca00043ce8927097e20d2073cacb17122b8c1658b7f01ce043456e8a050bb204e45c388dd15962b8c57283e3191d043602f8b8512ae2b945968b270d822a7c48e839d12f6227413c8c0517021bfc3cf82410e5e0b52073cadd15962b8c50280e70ca60fcc1ea40e7824e2e245728acb15ba0b2c16785d9170e237461d897b16aa24cc3478b7f0d8230145c088a705aa29bc66980e7023221dc3f4824b0c4216fc124810d02220b9a16ac41f0d8212ca167cb8711ba2dfc167865306750b3e5aa883f126a115434789fe85972e245508b8711ba0b2c5c48b8711ba2b8c5508acb15ca28645be8c8e859717645c38acb15c62b946508c8e824f2e245c388dd051a2b2c5718ae505961a645538a190256049c38786e504f2293c49b42cb8aa6083c56e8acb15c628145b38525083e14d41f482cb15422dfc0bd84a3050e11ba165c5d915962b8c5c388dd15ca32846474127883e2a845bf817b0141017e093874116fd00a602f8028824f) (ReplayFast.packedGroup 6 0x3ee0ea8b7e80a331b42cd8d211a1a101434a869706b500fe06d8b7f00920504254807301b62dfc0248b8117122e1c46e8b0f02e23cd470e80611bba3694128822f134a2fec5ea829900be2cbc7c48b2d164e30ec2a9803f03c200ec75281af0352230409d812d0d820c9428a842515be03ec5c388dd161e2e040b884e7060e0fbc39f81ff093a014411f8a891522088436a86830bee21d207dc0fb00c2377438c8df1076623ec2ab414183aa12a403980db16fe01245c08b89170e237477a8f7702e2139c79a81e5045e36440308ddd1b4a387402f8b2f1e163e242a98b77028201cc06d8b7f00922e045c48b8711ba2c3c77a8f771e6a38740308ddd1b4a094411789a517f62f540f28d911622017c5978f0b1f12109450285d90fe63ae44df818900d617c454689a30b36130408e4141897213440cd80ef84a22f544d28bfb1d4a23042f889a31d7206243a3811d136a18dc5b58d0d1332166c077407397122d4406d8b7f00922e0402f8b2f1876154c5c3898512d6126c0a68a57124e139c0b884b909a21b044818a3d1426324c200895d03aa05bc2d78073163a050411f417596a20dfa0a6c05f084a291206dcb8700922e041f984e701b614140a683cf11e224240b98cd3170e01245c084e7165a2c9c5c48a790f8a1c3446e8c930cde064c4ab8ab3131105ce25887c5171105361f980db0a0a139c1b7836b0c320ca45fb8b890aae237439840db87be2e8435580db047d05065c084e7084605340c187e6825709f438c8bb51bba06b42cd411d97962d6411b410d8b4217742658ddd045903ee7bb8b890032005c77a8b871d723c2c04687cd16c223fc5eb8af500d5036e0c18464809301245c440bf80ae368a024c19100921c845bf80db00921c845bf872b170e1cb444a88dd161e017c61d80bf00921c845bf82990e562e1c39688950e5e2374587811d03222cbc5938ad9067621141f184d90b1a1b04462813312f60d6c3f5870f0a52010c347824d02d61e743798ac3038e0b3423f83b5152606cc4fb40bf817e027c0738a2917b5039e07f803b053222dc41e83e3107d01ae75285ed0461012607d8b7f170e229c02f8c3b00d6012443786090cce090c164406b970e0fcc28280fb1b22232469081f316a617740c88b2f07e62dfc14c8b8711ba2c3c77a84a910063cd470e805f1e163e245968b270aa6050412185d919020f3c583806b12f62d54752836f09c22d1c56c8353108a05cc0de838f01ce3ddc021868f1bba1e746868481134a0e4c5468bf917f604342f3808d0356108c09540498322012419d414181f62dfc0c8813387e60a645c388dd161e090c1e78b55107e138445b8af9108903ee5c388dd161e06444538c3b0e3e2a8407d80ff02660fcc28241338486176441f865906b6010c06a82a1053225d45b68ad9028103ee550871f11ba2c3c0c888a7187603ec56d8ad902821c3a07dc71f114e30ec2d580bf00d603ec0db411d914e30ec00c813316fe05d42d58b890e3e2e1c03580bf023a06de18a836882eb2e2456c8ac515b604cc5bf81db0322229c61d871f02832a842ec833b170e0f8c26c858d11ba25ec341835b120216d43fd81c9079205ac3a78a828267291c00e801903b6200c0c88f351c3a017c5978f890aa604cc5c48bf902823a940ba8adb158a2b645c383f3067623c428284d900920dbc2708d21108a32b4360838f118a04fc7bb868f0ea629cc6ee8d0d1b2201d411682ab02fe10b42c48bd5118202343fc8aac82eb00640ba8243170d05d60358b868283064406dc4d1108a138457340bf912a01aa044cb47111a25d2024c191009213841f983ce80930a6456d858d07c625ec46e8b0f107e136456c85d707ba0f844538b270aa62114360838f118a2bfc387852900861a3c3f5875314e605ac06a80890f42012406d80bf15b22b14390872f0e5605041c78844817f05d405f8701049615ec471861f036e11fc312848b152505d656d858d15b20f8c5878141853225ec26c88dd0d1e050402188dd164e245c41883250e1e14a4614824d02d61bcc23f8a930f3a24420a0c1411089036e5c48191049225ec0358ac509b20f741f083df09a6237441f85d715b23cd44538e1d00be2cbc7c48b2703c606cc4ac8a99042624ac49a804301e21a3c4808d0d0b7a036c54c85b50659036e5bf8d9101b60a6413e80d516a605d4397872b10ce1b144228c1b0c5e30a44628f770a5202245c78ddd049a2a144a189a50de6266c5fd82cd011a27dc38c83b9180237c4237829082eb06441ef8ea51c3a16f46c8827d16a617741a98b7f04262abc79a88a700be2cbc7c4855301ce37744d28bfb11823ddc2948175151215bc3c88153100e13cc6f88719011909260c8833a837b05043cc41b586de13844f984b8834b27cc3578c5682e71e9451284d302b7279c4f4895e828f1da40d28c488273166c6368d0d0b9a3482046cea51d723c2c77a8189072e268c2ff8499052616c45108b39136a1d1c465822480d72e247bb805f161e1bbc52b8425187605cc5148d0d0b7a051c6c8827d16a617745bf8299165a28945938a270f4a194c25481911e6a38745978f0b1f12154c035805f161e1bbc52b84251876126c0b98a291a1a16f40a38d9104fa2d4c5bf8b2d144a2c9c51387a50ca6064479a88a71c3a2cbc7858f890aa6018427381711bba))) (q (q (ReplayFast.packedGroup 6 0x5c08889b3170a12a479a8ddd1a4231246f887190fa6082c1468283044232b411689a51b46177440181291f122c3c77a8acd0a2e2d1c43588510bb23a942f2859d022a3c2c09281530aee0484120814b09ee01ac07788dd15421e5c3a5873d06b628ac19540ef9b2231b40778f76824b3a945c587d3002e145c435886d170e2c3c2938a5517022e142548eb902223cd4105818b0026003c4f981291dea07440b081251eee2dfc024813b154213ec29d81891626203c0e088ff0be6162c5e0406b9bba32b41168c49134a177475285e5170a12a475c8da317022e1c46e8ef516fe363c0248aa109fe27e458f806a822b2e0c5c388dd161e062c10581d1051a04540a986ff02c204945bf8aa10a5610242d24115970a2e0c00b8967061e15dc30288310fa104465c587d3002e26145a885168213003c00a8c8480e307cc5c08da309fe207200bc1090aa62cbc00b8b85060e01c41f784e50476111c4f98aad08f22f1c01284b08213154c5978017170a0c1c03884e5161a111c4f9407186de2f8a012c071004a08fa07dcf991f361ea45478c7b08c61c4205dc22d134a30341988c7a816307cc084408787c602c45c3407597ae257a039c087035e01d4238405f9542256c4e94051955e2a6c20d4017970e005c5878b88802f017c00b811100a22dfc07d8b81170e2e2405d8aa110da13ec039405f8176017c61d850d170e090a088c0bb170e017c61d87ff161e2e22068cb6f0eb102ee5638adf084a01445bf8b87002e0a34597855317120fcc05d81d30d9a19644848505079e2a8446e8c750d0629e418d81db039a0b9444288a28177005c0048ddd00a22dfc6c788c901f631f45c084ff1b4604446908c6d0a5e08b44d285dd00920abc4018f771712109477a8b87051a017c5978f0b1f1226cc285869f1be2034400b828d0a1603ec5c088a700a22dfc5c4871f158e2e1c61d811501f62e044538111171229540288b7f0e3e2b642128b8700be30ec1ef84b1108a0d9427184cd0176308438d83890baa15f449386d10e861b6208aca791542237450c8431120609dc08b8c970dd21222068cf350bb23a9432c8189095234341cb827f01b61ad40fa40bb8cde005c05d836f170210941b283df19560a3445383f315be30ec2c580d1066e016c2e785e301ee08fc3b981290a7619b40e4843f095d03461ef828d0aa6054c40285030b0a220452980d10ee604a4172826f08e504465c480fb00a22dfc5c38b810bae22cc52a871f158e2b7c56c8b2d164e30ec29d872114d207c4467898f0d5221ec3278ab308be18bc5198467046903ee00b8713084232145c3801709ce06143898425162e01445bf81cb02e601ca058cb8911ba323a039cb89161e176419d83e312d223741ad88950b6a25ec3d64051970e005c028807302de2e2446e8009161e1b046438aff0e26195c15c84e702f60a3425689f30ee60aa403e823d048a05cc058863b086901ce0bd884480a3005c0bd8b871702229c028833b108a0f8c1c78b89161e237403989690e7216d43a985ad112a12244bd83c502d62fca039cd91170e005c0bd8b8900a200246ee8da304a2211c5968b2700e6269408880fb0fe626cc2fe836f08461e9a088c009051a377438c8df10402142207dc01702f62114261805106760f8431d855301f6381c704846d168209c42378a7681f7005c4238ea5001237746d18b110bca12a475c85ed170e05ec4228b2f1702014419d83e3071e010c7bb8f351dea0a3402f8f0b1f1216240c48397022a000c2d98111027222c43ce8df101f5045600b8f7700a23cd477a88471d4a00246ee8da3162217942548eb90bda2cbc785858903120e5c4d18b8906760f8c5c3805f1f1204cc08e40fb906e2faa077cea50b3a3ae46ee862b03120e5c06d885b050223fa06dc1891d7201ac3a3878b177101ce6d18b8118921da46908d0d145219644488d91119231ec6db8db90f4a1eac4ab815b032d014600b828d02f6211c5c38b2f0aa6240c4228a19130a1b041c78b8919260ebc021891b161e10c463a84d30d061a3c52781db01aa22dc1e182e5105a3112024cddd195a08b462489a51b462e045bf8d8f09fe31b451b403f9d7201aa00bc0491702036c5bf81910d3a01245c080db00e62dfc5c48b8700be30ec24d8017007e2dfc46e8b0f02e20a640f0803b035206bc3608aff15be295c45e80e6807f12a446e8b0f1dea3ddc0b884e71e6a38740308ddd1b4a094411789a517f62f540f28d91165e3c2c7c48ea5118203ec5bb85f1134600fc2128a57117a29a46868d21100609fc093403f940a1fcc75c818901de01ac08e832b151a031409c83e302222c5c08a401780e6036c5bf804917022e245c388dd161e3ddc0b88f351c3a01846ee8da504a208bc4d28bfb17aa079414c8d9100be2cbc7c48c3b0aa600fc482814103223a94028814d118214bc001801703c200ec3aa81af084a2b7c32789230b162444425849d011905360248b8100e6036c5bf8171170e05042548b8911ba3bd47bb8f351c3a01846ee8da504a208bc4d28bfb17aa07946c88b2f1e163a9407d805111822ddc54685f113462cbc5bb8ef5170e3ddc02f8f0b1f12154c4de8747136a2dac59c89990c063c4c24c8bc305261f7c2d88eb914420c1c1f78f9901560dc40a6819a822b0454294419189ce1ca20a0c4e7162d) (ReplayFast.packedGroup 6 0x2e145f4841f12062e245c38431025a0284564409186da0fcc5c386ab008e01b414c80ed02e62e045f487d30122019c4c2841f040e152404b8919089a0d7c3138b8918aa2a9c46e8c7504be0eec21d80e7038d02463e980171949011e0bb802b970600ac1b68207170e011c1b6880b1706025c2a48207076613ac53584370a3a12d41314047970a28f4178402b970e081c49f854900da081c5c4836d170e237422781290d56288c4058299078a20fc21d802b040e0db45c386ab012e0fcc00880150856024403388f6805700ac033841f044d00ae04b83f306da0ecc2a48299123211343c7815f0776071c023802b055a0b0401d81bf086a06c20bbcb8302fa05dc1f9809711ed05de5c1820702ee05f41d9843701222e1c1b680670d5506460be86ba80cf107c5118b5112f205cc5c08b8912f62ef42748741170a0a9c53384d700cd06162a1839f0dae2e220bfca55177505ce5f4816f02e62e0c1d98c7282e72e1c3e9801716a226140b98517171105ce0b883c082d72e2c3258903146a28ec04088c30ce21f6c625415b9bba174a0abcd21100605fa091c07d0a7d03c65c284a91d723a947858b130e7611da074c969119e225203fc0ed171601fc1218b8680ff01fc5c084ff16fe048c0ab8b8702f6257c0768b8b1b6e03a409d819517122c3c55c833b145605ca074cb8701da2e2c0748b0f171103a60ab80ed1716002403f8b8109fe2dfc0918bed04ce2e0c00b895f032e2e1c46b80e910ca05ec3b187af0a4e109419d80a1171228ac372858d09b2295c0b1832f049a1a3c07886f882472e245c388dd02b601fc5c084ff16fe03a443288b1170e055c0768b8b00fe2e045c18017114e047c19d8a2b08ae048c3ae415b81da2e2c5878b8682af03a45a880ed171503ce0ad816b13da1e9203fc19101da2e2c5c3807f084a0a343538b8302ae005c1cc8b0f171101fe03f80ed171501fe5c380e916a20a346db80f301d21bdc5c28b4d168e06140cb828d034601fc0f3819a80ff36dc6dc81e516fe1eec3da8b9708be0cd405081df04222af403f88d713ce27e41ad855900861b2406a40f3856e298c105820d0dfa06e407941a381d21bdc5c28b4d168e36dc6dc81e516fe1eec3da8a33172e079c0cdc0e916a236e46db81eb03de1bf42768160832f176407480ed16a22e2a0c8c17b030a31045c040e981da03a45c084ff16fe05ec5c5819117361f4c5c14191971206445c580e9170213fc5bf817b0a2e005c5cd8b8283232e1c1218b8a82e72e2446d8ba50ac905ae0ad89f082c705ac0b1851482c30cec31d8b8c81d32e1c0ab8a1b170603b407484250e25055e0768b8b048503ce079833b1902054e05a8556829b005c0a64095812a0b920a6c33d0a1d052e27f8b8082832a844dd401f9bba007a092cb7f024a182c38d413d827a1102068c8dd01a104f65c388db08ce337a09cc543163904ce282892a825b328c269401f9786007c0324129883e14d2092c68f0d22223a076c36d041e2e1c076815681df2e243748c5a81db2e240948aa106da083c14688dd083e2c3c65180ef024a03b402185b50b7216b448a82570efe2d5441f832d05d2072452780d50c9e27bc29083e1163207341f9854307520c1436f40ed824a2df41b680ef19462e2458788dd02522a840968b8507ea1cd42828a790efe24ac0e68433170a0f1c2728b37031603b40df412d85e6194c1ad412597122c3c46e8129154217445c087210e1e1ba45718af30a2a0494107836d17122c3c0948aa10a422374374851502b204f4548870f15e62b8c0ed80ef1946107c14680430b7216b448a864f16aa20fc0e68117149e03542ba83e105ca2c6409641258f26248445888430e1103be6518b89161e2df420f88dd02522a841b6820f051a1c0c092865307ba0f8418a86e5010e135426c8461107e1dfc0ed86e915c62bcc32789ad01de0c6c48881cd022e04f40ac810105ca14842ba846f0259049646e8aa1024a0f42096c35905f611d2094cb7f083e083c63782bb02f60a1c1b683f30a6a29c426e84c30979049e3ad80c917020e040e486c109761ac2092c92504e6307a08ac4e90961042634780d481df010c347879c81db0c0c1aa40e99716005c1f3406b80d62e2a058cb8307ca37cc6ee8cad045a32a405840e597362e0a035c0170a45004e009800f13e6062c0728013001e27cc0c589b300d503964d98b8481b72e2c5878895136d01ae0358b87171628f4004820b051a062c14180ed125e3a945cd8b830fa6005c6ee81091b462c441288b811be23ae43398f3509522374009800f13e604a47c48b0f1dea074406d8b8b03162e6c5c187d3002e04245c08a3d04160a3414180ed125e039407482bb001e00541428673002627cc0e8812d16d2054c0fd8121106203bc27481a50972130c08a81a30a7623bc1c0411597022e2c5cd8b83002e1f4c65286a103f620c4146867302420b1451e811506e222541d183430e5a2d7c1db8241097e29ca08ac83117022e2c587828d0a4e145c52a886b107207dc120831b14e601fc25f40ef971610443cd889510d60b2206dcb7f1b1e2a840f884ff0e4214ec4fc88cf119231ec47f8d0d112a269438c83ff0b362b3428b85e5052e21442f68189162604542f98f0b1eee036a035cb871716090c5c58b8702122e040c58013001e27cc0048b9b1706)) (q (ReplayFast.packedGroup 6 0x6860d08b8a83ff31d45c541fb89ae2e2a0fbc48f171507d61218b8a83e3011c5f441ef918a2e2a0f5c8231715079e1b48b8a83c707c45c541e192d22e2a0efc5c31715077647e8b8a83b72d545c541d791362e2a0eac97b1715074e38f8b8a83a328fc5c541bd84b22e2a0dcc7f5171506de44a8b8a836721545c541b18cf22e2a0d7c2c5171506b62c68b8a83570ff45c541a9880a2e2a0d3c347171506965928b8a834729545c5419b931a2e2a0cbc243171506565958b8a830b2ba45c5417f95de2e2a0bbc7dd171505d64c28b8a82e7295c5c5416b968e2e2a0afcb4d1715054e61e8b8a828b2d2c5c54139968a2e2a096c7db171503b62de8c5f19521da411680611bb9034666e81a6814f08fc1eb404d970e0fbc1e9889b0ca61dfa025cb83115218bc2b94047808e01340258057170d01360258b7f009a011c56984270f4d0136023804b08560134025804700ae2e1a026cc1d16fd011e1b6804b170a011c5c183f3009a0f3a051caa1065a01f6550807c80e31f5c534404b9712012c1b683f3079d012e025800116fd012e5c38b0f19462e040238b830fa6229c076804b00e216ac5a88b830a762374550836d182a0fcc5d386e480fb16d41ad4071808e2e0c5c0804b161e328c38f807106560b4c4184071808e2e0c5c088a70fa61c840768071192a2a8446e804b0a762c3c65186e5182901c60238b83009614ec5c087d3161e328c38f8017109a05fc4938c150bb20db41f983e3174e0342025c0ed17021c840238b830e3e2e140388aeb14aa012c493838a80e32e140238b830fa62c3c00b8ce316a2207a02ec24f1b462e0470e8071151a348445681a680971f4c453886e808f081c02e8be7171203b402e84e50a8a107c000803d16a22dfc3528b871946015c5c0836d008e01f41b6804a80fb23ac1fa89a9040a01f42c68149029e05144f28095015e01540e387b7037e029c170404b80ba00045bf80ed16a21a945c38057170212843ee804b1351011e0008b7f01da01745c3805717021a945a8803d1226128402387dd12c20c1c1f785fa80fb2d44272807d0146105a04ac0950735017602e82c282532e24550832480bb03b40948b81170a1514000803d16a22dfc3908b87194601740e8814f1206051450984fb0802025c1b688f9030a254a03ec8cd1932075a02ec12d05da2e1c5a8803d170a01740df81450a7a284a02ec07d00b904b6094820700022dfc01e80ed17022e142a281cb06da04b41f988d8825b2e1c3908b5114f205144b480c10832254a094c3b311f62dca08dc00116fd029626d804d97d200045bf804d014a03b43e98174814b2e240888b86809b2e245f4801716a21f4c026837106da145a026c00116fe00f45f48b5110ba013437383f3171202945be83d9170e288c4b48903028a2a8446e87c5161e09dc0ed84e7027102960888b86813f054c0ee403d807a2fa203bcacf170100f603b803d0fa62e0a025c3df14f100f60258b8900ee00f43388b8b069a282c5018b8b170e097458789cb0f2900f65c4809707e6199433880770236282c5078a0300962e2c1a6864f013e0f7c01e8b8704ba2c3c46a83990ad2154c1848bef022607f204fca0b00ee046c025800116fe2e2c507834e80970fcc03b811b1416283c0008b7f06da2df41ec8a79009502461a68b8a80ef19bc03b8a0b141e00045bf834f17d1020605783bb154d01de5c38b7d0ce219bc5058a11013e2e2201ec0ff0079007e3ef801e80cf2c3c406404b86da0ddc3658b89088610945508086808f1f6c2ca402b82fa012a000cbe900022e1c5c4811117062c3c052400186da01b414c80ed170e0244023809902e62e0403b800100ce2e22000c3f30d56107c0408b830056081c48c835f0a921abc5c4844318aa11342c68c750002097c1dd88b70876071a040c0ed16a2024402381731702229c3e9801711ea2e24587843102fe338c08b86c516ad019e5c38b510122011c09487db00ce26a45c2847b010104a65878aa7138227245a8817f19c6295c3a0892714262e12048cbe9130a2e1a016cb8509ca00b2023c04717162d44048812917061f4c00b850f130a2e1a094c091008e02945c340dd8aa2265a052c0a511ba2e22052cb8b16a226140968173053222c41d980a50d5e080c22281bf006a1aec4508551012e0fcc5c080dd02522e22096c299076602943578203088a06fc01a88a10aa22e2c4c2809707e62d44089812d02522e22096c1c7015e2aa41dd858d171104a6553816b081503762a88b8b130a025c287801702521e7457681c701ba1ff2094c98504be287420e411384121f4c13240a585322e2c5a88129170e26140528001010619141b588b912a102961b5801500220ecc04b83f31716143428784250aa6005c2c383050cea264413289cb117202942af811307890006000829916a205cc5c087db0fba2e641a689270d8a057c45b88390259057e4c283f302be26141b58b8905f228642038a6d09a628ec41689c3074d057e0e38b89015e0eec553412d9216244c5c24129812e0fcc5c3820906d6005400883b317162d444c287ff0a1e10942c38675139622e45824091808e2e2c5c48b0f170d011e5f48b890122334c0b98b81008e229c0768b510fa6005c54b837b0c8219bc3278b03161e2e1a048c1731702011c1b686ab16fa288c0488c2f0dfe) (ReplayFast.packedGroup 6 0x18540308b8111061c8405b86e1156e1f8c46b81f10126078c6118239019e1e8c1f98b06819f3cd40308b810012002c11c8b8716fe220c39080b70dc20c4420a81f11f1238746d18d8f119231f458484ff16f603445008bfb0456336477a8b8509523c2c5c485d9007e082c0aa40b78016033c05b8b88819f2e1c065860d170a20c40308b81001618545bf81f111061c840e080cf0fd6032a067cab70fc623840dc8b888197002c5bf81f119b22e1c61181e30126032c3768b88819715745bf888300c22e043908239170e0c443f6821d144a22fa049c0611702057c457825c805f2e1c6118cd916fe220c0308b810e422e2413380b711ba07d455086ed16b6183465c87ed02c604c4049400b801601b4161400b970e07d400580010bb1002e5c3802f07e60004640800b018e032c04b80cf17960ecc5fe88f6819f00bc5c284a91d72002470e8ea500c2368c5c0800b0ec60adc58483530bda2e1c1f980cb012e033c3b38bfb01e23bd40c48f0b055a1d1c4da85f90196025c063800119020fcc78582ad076623dc35788a11f122e247bb811c819f032c5c38c23002e0e640008b8711ee0cec0e58b8916b6183436e40cb99b201845c08b83002e224a005cb87005e0fcc6118cd901a6005c28780cb11ae002c2708b871846034c00b8399084a00045c2833b014204fa005c57f019e0e8c04b800a81972e1c06583f303922e240ea807880173bd40178f0b170e032c20a8b8509523ae40048e1d1d4a01846d1824f1a1a002c1a985ed0be22bf43b482ad1f12308c66a8bfb03121d1c4da85f91712039c08e8f7681a72e1c065800101a6072430a8b890dba0cea069cef5005e3c2c5c380cb082a2e142548eb90012387475280611b46112c1a985ed0be20ab47c480d911ae093c68685bd0ed2317c5fd81890e8e26d42fc8b89109617fc0238a2116723dda065c2ad1f1200bc0008b8507e6032c069414389c22112069c3f307a63bd40048e1d00c22e043d782b71b462dec5c485bb1a1a08d46c8859b14022fec0c48b8711ba2e147bb84a91d723a9458483530bda256c78583e10ca604fc36e893315322a7c30685a7167e2d6c0af825f170631642a6803f0526116400340cb8656242427088450d8204fa017cf89170e308c15688030992000401780cb005e2e1c611896d170a0bd466c80611702072c48287c10baa1dac27480d3170a13a448281cb00022e1c2d387170d820fcc0da83ce81a7072417482eb062e001446b88e50aba0f8c5f085630106034c172849513a22b5421281428197032c0608187172607b46908b890012387475280611b462c241a98b810f5e2e1c3068ef5170a12a42dd82350dba34346c883d307a2181c585838d17f600fa065cb87170a096441880cb04ee36440f040cb80c2368c5c28259120207b45bd802f170e0024611896d1c3a2e040658bfb14022f7c3d782150501032e12c802f170e000466c82ad01962b545ad8b888287050c11f40cb9dea2e1425480091c3a3a940308da3120207b45848353170e1324611896d1f12005c0ca81a50196316401f8801067606b45c440cb970e01845c080cb144e0a0212cc02f0572274412c42b999b22e1c56a8b5b171109665c28061170e308c4b682f51702275c1b1402f801238745c2802f17f6096213bccd9170e01846d18b8118da166c6908d0d1726093c4688276805f01846d18b810ec60adc5bd8a010ece00bc29d8d21186d096615c8b8500c22e045c382bb1be6229c12c86ff084a2ef4160806117021cb418942c196b62e2215dcef5170a12a475c80091c3a3a940308da317021d8c15b8b0906a617b45c384c903120cfc15c826b018e0004611896d1f120ab45c48f770b76212c0fd820d134634342ff81c11062011c5108b39136a31845e1833b0fbe0c5457a8d9102550ae65c380010c1a0cec36e8b88827f2e2409f8b8a856f01846d18b8100121b0c5168c7b1a1a348446481ab1b210ab60008f348507180414140d196fe363c39080d085572e0c6f98cda8553166c3f08c6c854f1c6414f42879b1e2dfc13e859b050d0a7e57a8bff1c3a01fc5e8429d9b22232214bc2a1051a3192149ceb91d4a03c411289a305090a462ff8290850b17fc14242919662011a143c71916b90a1659a8046850728840234137936204dc49442379362290411b42818d7e2e1a11ac0c505390556004806102a907b6004806103d9011e0238235093101e650c807882bb05741ae409d813a2e0213fc31f170909b6136827a810f0f7c0434039840200e213dc98b049109de0048c9e84970024125426794622e2a131c8150e39097e00b84f884bb00243218b8a84b3005c1de424f853e2e2a032c065015904360868a48849b26945ea8cb4826f2e0456688a702d615f409b87a2805f01840178b808497220c40442499b462e0446386b8808f0a4c2d880470b2103460688b8a84872e2c3ee8b9e827b2e2c3cb83e3161e04f426a404d809a2e2a038c0711715017602e8b8a8227044c5c5423d84862e2a074c0e9171504a60948b8a829b05345c5406780ce2e2a00bc017171502260448b8a828f051c5c541ed83da2e2a10fc21f171500be0178b8a846f1d445c54235808e167a118c4d3171508be27a8b8a844f1f5c5c5420f8fb22e2a0cfc19f171508363258b8a8417163c5c54207849e2e2a102cbdb1715)))) (q (q (ReplayFast.packedGroup 6 0x47c4b78131119e06dc2ae40dd97062e1c5c4807b00ae2e1406381d304ee005c02f81b302d6057c63280dd0c5e13ec06d40dd970622a413b8017094a25bc3c2876d04f22e1c0e98057170a00f4454807b0bae176446781b7154209dc14b80dd170e015c5c281d304ee01ec14b8017119e237406d81b70b0a033206ec6b307e628cc5c388dd04ce04cc02185b50e9e1d5c12b8051031e100a066c3f3020a268409940a5970600f413b801702aa247c63f85d9025e2a8446e82790149031e6d2803d0bb22e0c2738e1d00be34342de80611bba08b43618cd517f62e1c02b899b1be21c645ea8b8900f606cc0af816b170a09dc00b82671dea22a401e8f35119e2a8425488dd1f123ddc07481e104be036c212804b0b1618bc1f68c0b06460294785808d1f362d8424987cb01f600fa052c1630b6a0fcc099407b84ee005c335866701b6078202fcb83115209dc00b81dd0e4a1c9c5c381a101b62e2201ecb89007a2e0c0888b86807b2e2401e8111170d00f603d805f171202945c0825d007a19c4396890f16be21c4021814f07be031c0ff80cc818f01ec0528b810b52046a01ec03d029e00045c38a19170e031c02f803d04ba02945c08b7f0e4221c45c482b701ba05d41ef843f033a071c62982c702ca020c44080f882cb154c243842f013227241f9840a829f2e2402f8b8704ba05d4163826700f602945c0890314322374553800103022dfc43d81e303262dc2096c29b136a087207ccb8900be09745c38175058e154c15b81cd0576109404b8255029e0b8c0df40dd80be2e245c382bb04ce05d40528b81143a182c00082050f120b445bf8a6514be1f8c390888b0a59031e0638175170d031e5c4805f04ba0b1c00b8b83007a02945c080dd1712017c12e82c7002e2e0c2a98265041200045bf40819332085203dc25d170e05d45c28b8900be0aec27282c70aa610940888b8304ce0fec5c28307010201ea05cc7b3018e03e202fc0a500022dfc5c0805f0ce213ec05c805b0561017e0008b7f04ee2e0c096817717120a0414a8091037a017c5c382cd04ce15440b282a7154e044c4e2827e80bf2e2404888d302ee0a540968281080e00045bf86ad17122a845c3826714321c3c02f81d50391022e0458e1c85bb2dfc27f8ddd1c3a034467042298452252a104c209040216aa052c0a514fd0b664b285f5051e082a16bc88b0e42069a0daccc7046d06ae0f881b4828f07c40a340ed83e232a4076822d1a1a32b40d58d2082c707c40b1415583e20552121c1f1048501360f8804c827b07c409e41e783e2079a038c1f100e101760f8805c826f07c409b40d183e20342017c1f1005d044e0f88112847b07c411e40e983e203a2035c1f100d504460f88110825307c4094401383e2004a06dc1f101b505360f8814c80cf07c4033401783e2005a044c1f10111087e0f8821e823b07c408e403f83e200fa046c1f1011908660f8821885ab07c431c42d383e2191a119c1f104650b3e0f88b94859b07c453c8b8a859707c44788b8a859307c43ca42c783e2145a118c1f104610b160f8845a858707c416f422783e2089a107c1f1041d0b060f8874c833f07c40cf420d83e20832103c1f1040d08160f88204834307c40d041ff83e207fa0fdc1f103f50aee0f8896a83ef07c40fb42b983e2126a15bc1f118410ab60f886fa854f07c41cc41ef83e207ba0f5c1f103d5078e0f881e2854b07c416441e183e207820efc1f103bd07760f881dc83b707c40ed41d783e2075a0eac1f103a9074e0f881d2854307c456641bd83e206f20dbc1f1036d06ce0f881b2836307c40d8429583e22d6a0d7c1f1035d06b60f881ac851307c4228428783e206aa0d4c1f103510a060f88848812307c404841a783e2069a0d1c1f1034509ee0f88c22833707c40cd419783e2065a0c2c1f1030905fe0f8817e84ef07c418e417783e205da13ac1f1136105d60f8817482e707c40b9426783e226e212fc1f10a4d05ae0f8816a82bf07c40af415383e2054a0a2c1f1028904e60f8813884bb07c42b8425983e2143a127c1f10a1904b60f8812c84733e2400e8bf91eee0a4211bc4ab170d08d66ee8b831be60f94153410b86ba14ca05fc8031a420a5428d80bf1b210366609860316c6011a03ac10b01b201d2085cd0d1a42368c1b0810b17d908be7858b871dea2f2c2f8422b989218740f9421d8a66085632f87d50892011a105c92d170d05766f885a302b9007e6ee871916ba007a0aecea51bba2bec13a815c83db363c13e8b7f0b3607b40fac06109962e0457a84ff176907b66ee8286838337742c9827b0fbe2ec4032407b88f201ec3b28354837337c45c18da317023354606885318f506d62b885d8828f2e043908da3145a2d940a340d398f61b0c07980d2834b3ae479a894b179217cc4d185ff008e288459c89b5125a3bd45e1415b9e1606543ef8f1318d2056c4cc8a1f15f506566ee8a8d003d061e1508299180e2dfa0b1cb83002e0c7448f82368297010c2dc879c80bb052c02e4155970622a4117413f9e162ddc3a340f99e161a8a069c7611a19033e30686dc81970e5c568833e80eb368c5c0836100ea198a05bc27d15823432049cb81119209f4152828880db0c2407c400b970e07c40fa800b16fe01845c08721016e030c049803d001201b435e8b8a81272e1c0058b7f0196) (q (ReplayFast.packedGroup 6 0x5bc57a886317ae232413e8b5319aa2fec79a809d16c2266c0598f7700e22e0c00f80071b4637c46868d9114f604ac0288e1d1b4a0afc04e84e715ea2e145bf816f17ae09ac4538277035e089c3c0816910620c345de40719f120232028c01f000e368c0308ddd1b4a37c46c888c9021a3874686827d16a633545fd82af16fe00f479a85e7011202945c28eb90a322e247bb80c7041a03bc038816f090202cc75287df046e268c02840ef807a007c0038da3014a2e240638b7f1eee38746c888c91a1a09f45a98cd517f63ae428c80891be2043415785e700c2377479a816f01de12040598ea50fbe08dc4d18051970e3bd413388dd04ea039c7c4805081df031c0038da3170602945c48b851b4a229c13b80170bae19340d7891f02aa1e04097810702d2273c4e381ad0655031e01e801f014a2e145c48f77095238746c888c91a1a09f45a98cd517f63ae428c80891be2043415785e71e6a3c2c06384771d4a2e1c77a89a3044a01bc4da8f13042a266478f8f210f9627d45b08f890525031e01e85d8816716043bd40a5800e2e246d1801f16fe2e0c00b8c87170e099c0ef82a6813b2dfc00b809f170d02260038da3003e2dfc0448eb9013a13bc394409d9c3a007c6c888c91a1a09f45a98cd517f63a9477a89bc8113387400f8d911192343413e8b5319aa2fec77a8490800f001c5c340519d4a00f479a8e1d1d7201bc10589b5059e2ce40288532800f3e2400340518faa011c0b68a20800f2e0c00b8277003e2dfc04e8b89013e3ae41338f7702be05ac70e8d911192343413e8b5319aa2fec6f8810d055e166c02880890bce377438c803d1e6a001c686801f1b22166c02880891c3a232413e8b5319aa2fec5c1801716fe02745c4809f1d7214647bb8df1021a0abc2f3803d1e6a10945de84dd09c63bd4052809d003e3bd46868d910b36014404481ab00dd029614780cb04160b544d189b516721f540d5833b0c76011c1ae83e1144202940fc40078586097c785837103560cec1e78ea5011a0f841f88ef50fbe084c22c800704310296059894e813f099c0eb82a7084a13945de409d970e01446868b891dea2e0c13b8017051205cc16381b7057202742f086091702139c24f409d9706007c7bb827704ce0b047858f89002e0b1c70e8d91119209f45a98cd517f637c408682af0b3602242f38ddd007a3cd4690880303d6164c75289bd0466032c7cc8f9b0f9a1ea44d18495151e124c47f846908c61d1c24b812c8113377400f8d9104fa2dfc70e82a303ca2a3203acddd1a1a200c690825b00ea2e02028cb870016007c5c18b7f03be09ec0058277002e097c21284e51779007e70e8df11706007c6908803170e01440448b850456015c6d1809d01122e145c3819700ae2e045c18277114e30e433d819f17110276686896303ea0922044cb87003e34845c18277002e37c404e80611bba027c38c8157145a34346d2888b180e198432e80891711027e04e80611bba01445c3801f1006348470e8b8315ea218c5eb8211150e027c04e8e1d00a22bd47048e0704e211b45c3803d170609dc00b8b8904ce19640f5892f07b6097c1fb8425087a19fa04fcd0d12c622d46d28b8904ee005c13381d30096097c643409d803e051c04e8b8109fe368c01e8df10e322ed46ee896300160fd44988b88813b2e0c5c088a700a22e1c00f88031a4209dc70e801715ea132c1248d0d1872198432e8b890113074c06d405f858e05cc0254051970e2e245c18277002e065c16381ab170609dc5c48017170e017c0cb826704be10945de84e5170a321c46e8aa100a1017e5c38b89170609dc00b8197058e06ac02f8b871712099c5c18277002e00f400f819704be10947c48e1d1a4232b46c781f316a600bc6ee8bd519aa2fec2f38ef510063cd46f88ea50cb2237455089bd1a1a120402880cb00ae139c75c84b10382060c16a815d1b4a070c0e283f319020cec5d7809e80bf2e245c38267170609dc00b803d003e065c12f81a3058e05ac7c482a11c3a34846568d8f03e62d4c0178ddd17aa33545fd85e71dea3cd46f88b851d76015c5508c83164212445c08da31d4a28ac26c80cb09fe229c06888dd03aa03bc0ca8a81027a0b5457d812506c101465c18277170e2e040e9804b04ce0a8404488a70a76017c6238831065628ac26c813d00fa1dfc17e8119039201441e484671565017e5c3803d0096099c372833a8097079c0db89050629007e5c18277002e2e1c5c480c71702074c06e801f00962e0c00b8277170e2e240638b8103a603740d9815f007a1c84454808904ce14ec2eb805f03be0cec12f8a2b027a0f7c21287870afa2514093405f807a17645c181b302be031c5c0827701120fb45c48b8711ba12a4550803d170606cc0af80c717021c840d88277115231947c48df100be34342de810d1c3a368c57e814719aa2fec15780891dea3cd4052809d07e63c2c01f81330eae07b2025c04b09f6036a00fc03d003e3a941ef833a803f2e1c02f8d0d018e368c57e81471c3a2e0c5c08721002e09dc5c481d301ba092c6ee824d1dea3aec66a8bfb1be200f45c281df09ca099c12f8425177a07b424880cb01a23e2427f8f35003e082c4da846b059e056c0fb87f3060e0e5454a40dd8cd6199c06d40c7970e2e241338b83115209dc00b8057170a031c0e980dd0c52) (ReplayFast.packedGroup 6 0x10941658813004a12c2009c277002e2e2413383df0356087c12c4009970e004c0bd8009084a2b5a004c03d00020024100801305160ad40bd84b500720584134828d1712099c46e81df07de01e441f824502761fcc0f78142802700f402c8b8904ce23745bf8aa100261c3c1f7804d160e0cb42da82790265004e01e8b89002610944d9818d130d016601e85d880af01645bf8057170d0166000873f13a9013e0bb8512806300c40cf401f919202dc63d807f034d00660008b87041e2e245c38267003e10941538001001e3ddc5c38ef5003201646d189631a1a055c0388017046a34846568b530bba37744d283e5100637cc1318589055e179c1fa804f051e032c4d18b810766007c4898423084211144f987a706b201545bf8d8f05ba387407b84ff17f2094c16c89b50c02011c5108f89167101c60008b89003e108c5c3802f041e01465358042803f2e240008b87041e007c27283f504ce01440448df3002e09dc45382a100e20b1c5bf816b0596294402b872101161fbc29d805b0129022e01e8001170e320c46e820f164228ac0ea81ad07ea059c09e808b10ae251c2be408b812a01540114089800200646868b87017e0f944018d2104c6022457a829f1c3a00246ee408980022e1c10780891b1e29ac1018042811300045c3820f003e139402c863f1b46022401e8c8281133a940218a6b16fe13fc000800f1eee2e1c77a83e51a4232b400c8d0d02ae2d4c6068803017e098c2c485dd055e179c1fa804f051e032c4d18f89005e37742cc8497041626d459c800f0002180c40189131a420364023853314420a6c0458bf880e32e1c00b809e808700f40008097047e010a028cb0d0aa20002027c03d17563a941ef83d28087313c0d680a68047000431f823e80332e24000801904420acc15e8b8100862e1c16b865d0cc20a5401186e30251010e5bf8001008600645db83f514d623da011c661170e06dc01140438002006415982bd170208845c3826704ea2374514819f0462081401886c513960b22018c6910cf6069a011cb8704ce19ec3408b7880431f0404882c4803f073c00040198002091c2728019084618fa00cc001007a025c05380bd01e9003e01e8f34801b0a545c44007802608fa002cb8509522e1c77a8415007d0006000803d000e013c5c44001807a00045c28b87001e0012000c007007a3cd46f880091bba000452385db0042007400c801f051a2e0c00b8c8107e617645c38ef51d4a12a400a8b8904ce2fe400988dd009e00340e5875f079e01e413b83e109b2001441f807104be3ae47c4860b022e10943898d0d096202845c08da30b7a1da4271835b114e02ec38c8043094a17942c4872301aa17b40c48b1901c209bc29c896311d20a7c7bb8391052500560c5818d0d35004617a82730e7a03242e78c5d0ab50016044869a8003000401e85d8800300440038001190a005401e869a800300c40118005170a2e1c00880011702001c00f8b83002e2e24163807110da162c028801f00462e0c00b8b89058e217c0034051809e007c5c18017058e2a8446e89030282051409c85370ca1013e009869a8063008c0028b8500222e245c0800109f6007c0038b83002e21b4163402384ee2e0a002cb87002200045c083f500f2008c5c38007003e0a345c180171712099c46e8aa100fa196441f835b008616b406a825700a207540ed82e5014600140c282950392045c374896f02b21222011cb87003e2e0c00b8b8904ce008c13b8b828047097c2128b87002200045c48aa111ba001c1fa8079003e0a345c18017058e26cc272818b0d36283416684610eb207340a5804e8003001c5bf800119021dcc09181bf00262e22008c023002200f401840118022003c0068557007a02d43af40318046001c0c680311702001c5c1818d04ee3cd40048ddd1b460944588802305ca0234752800501fa038c07f8103170e007c03f80171be2015406f80e11d7201e41e98d2107c202f46568c4912c606e438c88590bca2304589809b10a221ac7c4884517123ddc1338bf903aa0b4c12f83410fbe10945de84c3053e138c5a0409b970609dc00f8017058e2e22018c031016a1d7a046c0070bc6037c01e892e80a3099c00f8b83054a03040a64023800e072c5c3801f051a2e0c13b83f301362e1c1f98089170a001c00f828d011a008c5c4826700a2001c14685d907be07fc06b40518cb201e446e805081372dfc000803517120f4c133807111ba0f8c41f806101a902365c383f301122e14003818d0bc600c4021807906520d6c46e8b8881130fcc003818d173a01540bc803116fe01e40218007031a003400f8b83002e0ca411d8319139a26ca038c01f1706005c13380db02e6097a028c83f01a9007e11e8b86800f2e0c0038b89003e2dfc00b809f170d001e0288b85120a2e0c5c48007007a09dc00b8b8704ce23745148205052a097c1b883f3079d014600f8b89170601445bf8b81190e005c5c38267032e0a9a028cb831712014413b8017007a0f7c0d583d706e20b1a028cb89000e01845c280070f822e245c18277002e014406180db170d01861938b8704ce237410240519706229c5c4800704ee005c41c86c50e0207ec090805101361a5433e81a680a31a0434b8878800f2e245c1801f000e368c01e8b7f1be234340308ddd1b2229ec09580511c3a))) (q (q (ReplayFast.packedGroup 6 0x12a47528d2101622c4c0f982350fbe331c77a806f041637cc2ed8cad045a32a42f285ed046e26d4235880319c20d742998385074a088a011c3591c39004665480ed053a08b2002cbfb1c3a05ec0724003971200240008013001a002c003803d00061c845bf872d0e5606dc0a98cd3002e036c10188451eee099c12f8425128212a46c888c9045a17744358e1d1d4a0d4c2f684cf0986321c6d1854d10ce162c7c488dd030e057c0b583f300c21a6c03c8b0701a6343401a8191107e03cc4d2859b0f3a03545468bfb16c20404070851918060d840d24003807a000400180110766229c1f9809719020d645c4826711ba0014000803d001217645c488dd04ce0ecc64083590006175c01281530046229c00b815f02d61f940e98aa10cb21aa4467804b01ba036c14b81b10d0e195408b858504f2269c066807d05fa267c359400596fe0a6447b83cf104a065c01a8191107e00c407080d480072e24009800d000e00f40008009002200946d185d91a4231241d98c8106b212a45888ea504a226942f285ed1c3a2fec07888031e16065c009800b000e003c0048da304a231244d28e1d17f62c4475285e509523bd47c488a702be05ac0188d0d049200fc55582410dfe0034003800f001212a47c48ef5007e3a9455a8005136a23fc001846b0471009601280010012009c1d9801702a623ec2738619171203a4133825f084a12c2013c00116fe05c414c8b8904ce237464389d509ce19dc01a8b170375008e01e8b8904ce23741f98b068023001c009800b001a005c0a9801105320a340c38b7f1b1e387427f88c9040e08b44d2899b17f6008c6d1805d0a322e2413382c903a603747c488bd06c22f2411482370356001c004800f06ba12a44ec82d480470044146829902a6061c5c48b7f00f60092008c02309d22e241618425005200040048023155e05ac0af801106a2277c4ee89e113c62e241618425004e13a445387e506162acc03b82e90fee0664087888f177900a65de8b7e80232e24013802309d200a40d580091542229c3f28275035a099c00b865911ba1a2c13983f3065604cc00889391276276a014c2c3084a2ef45bf4027971200f40008023058610941d98c810c320452011c023007a002413a88a7004e000401e827504061a6c0c88b8900b6099c09b8050804f2dfc4d787e505d22e240d6833a8047000415e8023000e000400483b304ea005c2a88025020e239c4e6806c804b00040a884e7012e0ecc15e850114ba27cc13040238012000402d85d7149500765e1820a80330f9400040139bba002e003800a801b001c75c4009970a001e000803d001a00244898b8900ae2e041f787f3170e0dc40a98007003200cc19d802b14562dfc0ed81e1050e020c00984e5060e199c014829701a9006601e87f306de008a003c03d0fe600245c48045000d003601e80091712003402280070fe500365c3800100ae00244898b81115a0034143804f03c2004e00083ef1712099c004891309ca0c1c0168029004e20f455080e9119e20c414a8086801b00340008b8900122dfc46e802b053200ec133827504ae0fbc1d98023012e1efa006c00100122dfc01583ef012e23da004c03d0012003401784e5177a108c4c3400d801a2e1c0eb400d807a0024017829902fa2e1c5c488dd00a2003419d86dd0fd6004c2728b16802707c40e8400d80020fbc004802f006a072c5c38019171210940b981a3001a0b6c067899d060e15440318099161a07f2004c00100aa011c02183ef00ae2e0400480391302368c6ee8251170e3bd470e83070aa201641b8804d134a2fec00e813f179a00dc01e8e1d00ae368c12889a517f60fbc5c482671702005c13b8013054209640128ea502d6064446e89bd160e03cc0688a8c806f0aac4de85f500823a9416e83df006e0a6403181c7012e102a00ec001170e154418384e500aa2e24133801d02922c34238842515860194000814908e202145c48267053223740be8035120e01ca032cb7f11ba241a02cc03d07de0f3a02ac00100860ecc1f7802309ca15444f98973161a2c72023c04700ca011c02180391bba0154535805880cb0154000804307de00e46ee8059012e23da02cc0571b4609440048e1d17022dfc6c780d109fe1c840a3805d14022f545fd85e700ae2e0400c85d716fe1c8445686a91e163bd45c38b89045e17c406280c90b9632242298ab115660d0202ac00f136a3ddc4d182831f122ce2023c001007a010c1f78b8917f2023c183855117a601a41dd8371035a0cea021c03d170e2e2413a8043139606b419d404380022e1c5c4855107de139413a8267054e109431f8b0d093a010c02a83cb0152011c0e34051970e099c01a829911ba095a011c4e513e6008a020cb89170e099c02b8da317022eac2fa8ea505ba237414c804104ad00e65c3803917f2011c01e8001171200e45fc8f991f3612541f7808f060e15440558bd306e20eec0d683d2808f00f413a8b8907de01441c189e5008d01460578000808f06b41ea4039970e075c000800f00ae368c6ee8b11001238741288b871dea00e46548bfb055e137c75d8f7717023e2402682ab0922032c4d185ff008e288459c89b50416019416e820300a22e22026c0011712015c0a38b7f14d6080c021403984ee005c5c482670476075c012c0010aa20fbc27282a704b2) (ReplayFast.packedGroup 6 0x1c6908c4900fa00240368e1d17f63a9404380a9001e364463688031702343405080a3036a01a40028043004e37cc03a8ef50051000678580b9008e0fcc03380011dea085401a806f00521e747898011013a2dd40f4401180160d82000c8f70001003e00180071a4231246d1808b001201b470e80a900fa2fec4018b81000a3ddc27f80231d4a027c02d807b010e34344b1804b0142009c0518097036a01a477a80288013026400180071a4201245c0800516fe002401f804b004e00940448df31b4602ac0458c4900fa029427f8d8f1eee3a9404f805b001d00260018b7f1b4602ac04580071a42312403e8049014a2e0427f8d8f000a3ddc0358df3004a022402d807b009600e40bb801110620022008c02300222e243818b8680233a94007cd0d014600ac0da80691dea00a2003c0031702001c5bf8005001e020c6d18d8f119213fc63d8f89002e3ddc03280b3010200e404781131e1600540088b88801f000c0038b81000a2dfc456806500ba00b4027400780062e04456800500da00bc003804f00ca0172003cd910006368c055808b002e32a40368e1d17f60294042801b1be62e044568f77007e01347c48a69000e05dc0bf80910d8a007c00c808900b6014c03c8cc7036a1724056806900e60a4477a801d00cd001e026803f14d2364403680171be6000c5c088ad000a21d405b80190006368c0458017195201b470e8bfb01122e04002803f0c12001c0db8b86800f00ec2a9804d14d2076405380ab014a0a6400d88ad00a2016c6638007006e0084318858518ee272c02c400780ee07347c482991eee008c02383f3000e01845c44007800e229404a80350f39001e0078007052500be00b802f00b6005c00d80311dea2f0a018cf77002e006c02d80031b4602ac0458ca900da38745fd80a5036a01a46638b81000a082c033821500ee020c0238031039605f40c888a101d6095402a8b77013a3c4c7858043011e0202018c3f3008e018c452803d008601644e5807e805f000c6d1808b195201b470e8bfb010e008c752401780062e04002801704ee01ac019802f00122e1c02f8b88805f18240368b7e8037000c6d1808b195202ac5c080051eee02d45bf8d9100da23240178e1d014a3bd400d80b516fe36440368e1d008237cc0018b81000a368c0218021008a2e2401880930011011668680190b36028c0578ea5012e27fc3b187af008a01c2057c00d1791006e78580231d4a02c404d80a300d2004c63d801b0f5e3e2405740b5802a000c70e81470026008c75280a2804f009c5c4406f800e01ba03ac00b00e9012e5c4800900962e1a053c243170d00f601e80a68027004c15540b3970e03a400440b1800e03c2035c03100d501260058048815f2e1c5c4800f023902b601880e68157004c58840a9800e004c4cd40a5800e26fa051c00d0fbd0286009826d0001027e0048b870cb22e2204ec00f1331026e0038188813300f42ec40978026338204acb611711023e5c4820d0011023601882048117004c1284089801a1462043c00d162502165c388dd1711020e2a88000810300c4156407f80620a9a03ec013134901ee0f08b8680f31f04004407784060002039cb59171101c6018868a80db22c40004069801e268a033c00f13690196467800880c70ecc000405d852a2e2202dc4a9001101660d68b8880af28a45c3405582920002029c905001101462eb8008809b068c5c44047812e0002022c2e9170d010e13a8b8680832e1c46e8b88807f05cc5c4403b8062096201cc031049d00de52080088007136c0188001170e00dc212806b00060ecc02989f2806f00041d9800109ce23ec30c84b0804300245c38b89041a0082019cb89170e005c013819b00cd00c65c48267170d0066009801900021c6457a88b11c3900be70e802f17f5005601e8015000100be0098da3119208b465489a50ed228b43428d0d1a420aa456081a8802b00545cd402d807a000400a8b9a805700040058d2110061662014c00d0012001c0078bc9015a0b644da810b0429009600c8013000237cc6c781f30e320aac5ff8e1d1436086a008c0130032002c00680070012003c5c38ef51be6176c70e801117f626fc15584910196268c06882dd004a2f2405682d90f9a3c4c4da88ff0101009e00b8277058d00960098009001a002c0078ef5170e37cc1558491019612a44d181350509008e01e85d8800b2e1c001c019001a00f40008013000e00241d981ab0952000c6f985db1d4a2e24011822d195217942f68c811dea0d6470e8bfb0312032c0138b89004a0012013c013001e001c0058ef51c3a2dfc27f8d8f040e0aac0378f8909b60b546d182dd06b90096000803d001232041d986af05320fcc46e82670406065c19d869b00f2211426c8035032220fc1c780e10211008e00488c9004a16f2008c0130021001600c800d007a004c00380010012008c0018d21195a08b46548005035612a46f985db1d4a17942f68b890766320477a86af0312032c0138d0d145221140cb838f0d1e067a013c001000e00640098d21195a08b465480051dea06244588e1d100637cc0ab82ab00de009c1ae866309b6096a013c00f041626d42358ef50a6608547bb4025842e3642011c009007a00040d5800317122dfc6c784ff0cb2343424083b31902008c0058009000e003c0098019001a)) (q (ReplayFast.packedGroup 2 0x4010807900ae3c2c05880691dea023404d805d00d637cc009800b001a177a005c06f0052019c7898011001621845c34011813a0852000c0031b46022c0038d21189201f4004806d1c3a2fec75280871702016c0078d9118da02a414c88031eee343405080a3198e06d403480011eee016c0018da30116) (ReplayFast.packedGroup 1 0x230006368c0038d21001e36446368c49011600240368e1d015201f45fd8085170200147bb8ea500b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000020000800000000000000040008900890040000200000a4000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000020000800000000000000040008900890040000200000a4000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000020000800000000000000040008900890040000200000a4000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 31, 53, 74, 84, 87, 91, 100, 103, 107, 122, 187, 205, 230, 234] 0x440000020000800000000000000040008900890040000200000a4000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
