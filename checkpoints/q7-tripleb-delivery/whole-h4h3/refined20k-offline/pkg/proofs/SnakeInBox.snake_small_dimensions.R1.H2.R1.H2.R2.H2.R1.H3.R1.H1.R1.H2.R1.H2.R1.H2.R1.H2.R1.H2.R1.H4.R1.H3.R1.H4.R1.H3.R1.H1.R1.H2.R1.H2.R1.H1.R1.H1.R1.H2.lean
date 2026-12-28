import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14267d284)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da374688cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x15687c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x107145) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15b6af292)) (leaf 0x15e29c4782f)) (.fork (leaf 0xc217c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ba35462855)) (.fork (leaf 0x19224444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21b42682d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14ce92522)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1696cb594)) (leaf 0x1762d459833)) (.fork (leaf 0xe619431823) (leaf 0xda19426845))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1151c7)) (.fork (leaf 0x1021c437851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 41 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 48 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x147e88288)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xb215c2a849) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x63e)) (leaf 0x1722dc54839)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x161ebc296)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1021842f85d) (leaf 0xda19416825))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x153ea028e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba16c2a81d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1528f4)) (leaf 0x1ea2d452895)) (.fork (leaf 0xea1a432825) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c698cb)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3345686d)) (.fork (leaf 0x1c629c51883) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 43 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(finish h)⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 46 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x145683286)) (leaf 0x1d22a452889)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x112a23))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xde1a433827) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15e6b5568)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe16c2781f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c634c61883)) (.fork (leaf 0x10c16d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d239454869)) (.fork (leaf 0x1be2844f897) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14fe9828c)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5b036))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c48851)) (.fork (leaf 0x102a03) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a432829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422744d895) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x150870)) (leaf 0x17a2d459895)) (.fork (leaf 0xe61ac31823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23646a899)) (.fork (leaf 0x16224446889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b234464889)) (.fork (leaf 0xf61d439863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 42 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 49 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x149e8c516)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x1b21642b849) (leaf 0x110a1f))) (.fork (.fork (leaf 0x107131) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd219c32849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2744d81b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1656c3298)) (leaf 0x1622b454831)) (.fork (leaf 0xd619c32863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x13e2444788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10f1c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121892))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x157ea8290)) (leaf 0x1de2fc588af)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1ac3284d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1548f8)) (leaf 0x1722dc59897)) (.fork (leaf 0x1ca1d432845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f636c6985b)) (.fork (leaf 0x1aa2744a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1438d6)) (leaf 0x1722a453889)) (.fork (leaf 0x1ae15c29847) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219c31847) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4b893) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15d6b3564)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x11e23445883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x18e31461883)) (.fork (leaf 0x1da1b43284d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1468dc)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1b61742d81b) (leaf 0x87))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c234467891)) (.fork (leaf 0x1f61ec3983b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21a432849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16ced229c)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xe619c31843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d232463889)) (.fork (leaf 0x1021c434831) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 49 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148e8a512)) (leaf 0x1762b45588b)) (.fork (leaf 0xc21642b849) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1722d44c839)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x14c868)) (leaf 0x1822c457831)) (.fork (leaf 0x1021842e851) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19a2744680d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa33462845)) (.fork (leaf 0xde1ac2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x155ea4290)) (leaf 0x1622bc5582f)) (.fork (leaf 0xc21742a84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b635469893)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ca1a432825) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 43 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x146685286)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc2b837) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2b9)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xde19c31827) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14b8e6)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1478de)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21742d84d) (leaf 0x73066))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1c234466891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1d2394718c5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1518f2)) (leaf 0x17a2e45a895)) (.fork (leaf 0xea1b434865) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19e334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1da394668ad)) (.fork (leaf 0x15629451883) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 42 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14be9051e)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xc21642a849) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21a433829) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62744d88b) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x14d86a)) (leaf 0x16e2d459893)) (.fork (leaf 0xe61ac32863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae33c638c3)) (.fork (leaf 0x108a0f) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x159eac292)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x18624c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744681d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1558fa)) (leaf 0x1722dc4b837)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 44 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x142e7e284)) (leaf 0x15229c52889)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3945a875))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3446684d)) (.fork (leaf 0x108175) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1887092ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xde1a433863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14a8e4)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xc217c2b81f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ba3544a855)) (.fork (leaf 0x19226444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x202304588a1)) (.fork (leaf 0xfa1b43282d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14d693524)) (leaf 0x1622b45282d)) (.fork (leaf 0x1b61742d84b) (leaf 0x85))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d21a433829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14e8ec)) (leaf 0x1762dc598a3)) (.fork (leaf 0xd619c31843) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x10413f) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a232463889)) (.fork (leaf 0x1021c436869) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 41 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 44 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x148689510)) (leaf 0x1762b4558a3)) (.fork (leaf 0xb215c2a819) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43b869) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1822e45a839)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1626bd296)) (leaf 0x1622bc54831)) (.fork (leaf 0x1021842f821) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x148860)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xba16c2681d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f87d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ba2844e895) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17aeee2a4)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd219422825) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be36c6989b)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1e23bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 43 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 57 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x145e84286)) (leaf 0x1d22c454889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023e47b8f5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xee1bc33863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15eeb656a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xbe15c2781f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2444688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x150e9a28c)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x6a054))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x17a2d45683d)) (.fork (leaf 0x104169) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1d6394718a3)) (.fork (leaf 0x17a2844e89b) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1736df2a0)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1ca19431845) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1b23544c859)) (.fork (leaf 0x16228448889) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d236464889)) (.fork (leaf 0xf61d439833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 42 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 49 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 45 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14b68f28a)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x1b21e42c857) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d21a433865) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62744d893) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x165ec4298)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xce19431843) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2444788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae324638c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1498e2)) (leaf 0x1622bc4782f)) (.fork (leaf 0xfa1742a81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1b235469895)) (.fork (leaf 0x18622c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1b43584d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x181efc2a8)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f636c6589b)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 44 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x144e82286)) (leaf 0x1622a452889)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3346284d)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15deb4566)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a631c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14f69728c)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1b616c2984b) (leaf 0x5602c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e234467891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x11a804))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x16fed829e)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1c61cc33863) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c23646a859)) (.fork (leaf 0x1a224447889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744c821) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 42 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 49 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 45 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 54 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14968b514)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1b21842c857) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e43a839) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe21a433865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x164ec2298)) (leaf 0x1622bc48831)) (.fork (leaf 0x1021842c851) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca35462845)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x156ea6290)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21742681d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b635c698c3)) (.fork (leaf 0x2022043e861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e6f52a6)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ca1d436865) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1b634c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12589a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x144858)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2bd)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xde19c23827) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1616bb296)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x10915f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1be27c4d897) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x152e9e28e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba16c2a84d) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1a233448851)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61bc35863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1d239471865)) (.fork (leaf 0x17a2744d88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x1722d452895)) (.fork (leaf 0x1ca1b434865) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63746d89b)) (.fork (leaf 0x13625449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1da3945686d)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14c691520)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xf21642a849) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21a433849) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62744d81b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x168eca592)) (leaf 0x1762d4598a3)) (.fork (leaf 0xd619431823) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1021c43786d) (leaf 0x122814))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15a6ad292)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xc217c2d857) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x13224444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21b43284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1857032aa)) (leaf 0x16e2cc53897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1a23346288d)) (.fork (leaf 0x1ea1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 48 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14267d4f8)) (leaf 0x16e2bc53827)) (.fork (leaf 0xbe15c29847) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3446688d)) (.fork (leaf 0x102175) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1568fc)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x109145) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16e27c4c897) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14a864)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xc217c2b84f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3746a855)) (.fork (leaf 0x15226444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b43284d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14d69328a)) (leaf 0x1622b45288d)) (.fork (leaf 0x1b61742d853) (leaf 0x5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x17627c4d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e86c)) (leaf 0x16a2cc51833)) (.fork (leaf 0xe61ac33863) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437831) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 41 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 44 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x148689288)) (leaf 0x15e2b45582b)) (.fork (leaf 0xf21642b855) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3446788f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f22e45b899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x161ebc576)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1021842f851) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca334648c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1546a128e)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xfa1742d84d) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2744d81d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1ca1d434865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 43 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 46 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x145683504)) (leaf 0x1722c454889)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1161f7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xee1a433847) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15eeb6294)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15069928c)) (leaf 0x1da2f45688d)) (.fork (leaf 0x1b616c2581b) (leaf 0x6604c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c2344668c9)) (.fork (leaf 0x104a07) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb5563234))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422744d88d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1508f0)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224446889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d234464889)) (.fork (leaf 0xf61d439853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 42 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 49 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 45 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14585a)) (leaf 0x1762bc5588b)) (.fork (leaf 0xf21642b819) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c32829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1c237c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1656c3584)) (leaf 0x1622b448831)) (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149862)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1b2354698c5)) (.fork (leaf 0x14622c41803) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda1ac3282d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ca31452865)) (.fork (leaf 0x13a2544681d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1816fb2a8)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ca1d432825) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21d439855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x144681286)) (leaf 0x1d22a453889)) (.fork (leaf 0x1ae15c29817) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3346288d)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219c31827) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15deb4294)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xfe17c2d857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c631461883)) (.fork (leaf 0xfa1b42682d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14ee9628c)) (leaf 0x1da2c45688d)) (.fork (leaf 0x1b617c2d84b) (leaf 0x4f01e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c234467851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21a432829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14f8ee)) (leaf 0x1111b3)) (.fork (leaf 0xe619c31823) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1c23646a899)) (.fork (leaf 0x16224447889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 42 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 49 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 45 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14968b288)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xc21642b819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a859) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f22e45a839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14c8e8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1021842e821) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1566a5290)) (leaf 0x1622bc5388f)) (.fork (leaf 0xc21742a81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1b635469853)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b435865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1422744681d) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xea1b432845) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x146685508)) (leaf 0x15e2b4558a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2bb)) (leaf 0x1722dc5a899)) (.fork (leaf 0xce18c23827) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x160eba296)) (leaf 0x1622bc56891)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15269d28e)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21742d81d) (leaf 0x79072))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e234466891)) (.fork (leaf 0x1021fc3d86f) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x11b806))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2744d895) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee62a2)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xda1a432845) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x340580a012223846010) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da3946686d)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14c69128a)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xc21642a819) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21c434867) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca29a)) (leaf 0x16e2d459833)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e31c61847)) (.fork (leaf 0x10a16f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x159eac556)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x10815d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1aa34c62855)) (.fork (leaf 0x18628c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1da1b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x184f022aa)) (leaf 0x17e2dc59837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 48 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x142e7e4fa)) (leaf 0x1622a453889)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a23344684d)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xee1a433863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15d6b3294)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc217c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1922a444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1942682d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14685c)) (leaf 0x17a2c45688d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1a233c64851)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16c6d129c)) (leaf 0x1762dc59893)) (.fork (leaf 0xd619c31823) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x10813f) (leaf 0x1b235c4c859)) (.fork (leaf 0x12223c46889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b232463889)) (.fork (leaf 0x1021c434851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 41 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x148e8a288)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1722d454839)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1626bd578)) (leaf 0x1822c457891)) (.fork (leaf 0x1021842e859) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744680d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1488e0)) (leaf 0x1622bc5588f)) (.fork (leaf 0xfa1742d81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f879) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x153876)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1ca1a432845) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x145e84506)) (leaf 0x1d22e454889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2b7)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xde19c31847) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14b866)) (leaf 0x1622bc568a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14227c4781f) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14785e)) (leaf 0x1da2b44682d)) (.fork (leaf 0xc21742d855) (leaf 0x72064))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43a83d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x107169) (leaf 0xb6565234))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1d639471863)) (.fork (leaf 0x1422744d81d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x173ee02a0)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ca19431825) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1a228448889) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 42 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14be9028a)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1b21642b819) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe21a433849) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1762744d88b) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x165ec4586)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xce19431823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae33c648c7)) (.fork (leaf 0x10716f) (leaf 0xce595242))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1596ab292)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xfa1742681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba354698c5)) (.fork (leaf 0x14624c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1b43582d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x15587a)) (leaf 0x1722dc53837)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b452825) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x144e82502)) (leaf 0x1722a452889)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1dc39867) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xde1a433847) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15e6b5294)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c631c61883)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14f69752c)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b616c2981b) (leaf 0x5a034))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234467851)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1706d929e)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xe61ac31843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1b235464859)) (.fork (leaf 0x14224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439833) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 42 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 49 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 45 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x149e8c288)) (leaf 0x1762bc558a3)) (.fork (leaf 0xf21642b849) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x104131) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf21a433865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x164ec2582)) (leaf 0x1e22c457831)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be35c63857)) (.fork (leaf 0x11218d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde19c2782f) (leaf 0x121812))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1576a7290)) (leaf 0x17e2c45788f)) (.fork (leaf 0xfa1742a84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043c861) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b435865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x154878)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xea19422825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f636c6989b)) (.fork (leaf 0x16a2744a893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 47 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1448d8)) (leaf 0x15e2b45588b)) (.fork (leaf 0xc21642b855) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2bf)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1616bb574)) (leaf 0x1622bc56831)) (.fork (leaf 0x10aa13) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15a2744888d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15369f28e)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xfa1742d855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da39471865)) (.fork (leaf 0x13a26c4681d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x152874)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xea1a432845) (leaf 0x20238440861))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e3346588b)) (.fork (leaf 0xf61cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16629c51883) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 46 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14ce9228a)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xf21642a819) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0xf21a433829) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17627c4d893) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb29a)) (leaf 0x1762d459893)) (.fork (leaf 0xe619431843) (leaf 0xba15426845))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1101c7)) (.fork (leaf 0x1021c437869) (leaf 0x122894))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15aeae292)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xc217c2d84f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba35462895)) (.fork (leaf 0x15224444809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21b43282d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x185703604)) (leaf 0x16e2cc53837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a23346284d)) (.fork (leaf 0x1ea1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 48 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2e30d8c0d18a10c0655e830086132c4c5858c66860f0f1c1e4820486070bbc54783019582085a17fc33d04090bf630a8617121d04c6098813304150bde1e183c104090bbe62a8a8b03922a3a176c3b9076e0812142ca5f05090bae1c6839304150b8e888912084f309e47b242df84f23d8a16ec2791ec10b6e13c8f5e85b309e47ae424d849a39e216bc24d1ced0b4e1268e7485a3093473942cf849a39c212ac2551cd50b3612a8e688597095473342c984aa3992163c2551cc5096612c8e4c858b096472542c384b23922160c2591c8d0ad612c8e448553002c71e429984da379a14bc26d1bc90a561368de2852709b46f0428f821e371212fc25f1b690a3612f8db284c7098c6d3427184c63692129cd9704e2094c6c4428b84e23612144cc49137901a66238068850f2bfc6998b02850b2cd457e4283912a33f44494281877e081213ec8970fde2182032c06500be25cc3d4427b845a1bcc53486ea824f049c62542799eb200047ad42779c9e1fdc7284129922e246448d891d042e296452d8c668053312c0918029025109be626886119e6217a133cdbd1b7e096e37e8c4e814f1c440538c5084b339041178e4284ab397c7308183900631440c18c5884a3393c6518e50849f39ec73e81b38366208c626424d9cda08cc737410d9c5a38ac64e8e00820738540818e168017002c7138e151c2e092c005825704da389c0868dd71bce37e4005826d021e389c0868e291c1a383c7008df51bca09dc6ea424b9bd632646f6410d9c2e38546e68c8d1b9d002e13c810d04da37a412b8ddb04ce372c12f8dbb049e0934128825504b2092c005911f223a352a005c00b1ab1092e1258d6684b309646b8425584aa35fa128c2511b1d09361268d9e849f096c6d6410d84da095c087825f04c637f46ff8deb1bda379c6eb8dd91b9a373c6e38db51b4e0434129824f1b0e36246c18d77022235d2086cd971b22364c086826e84f309b412b810f1c22384c70082751bf2379c6ec82779b8a36f46438dbe84eb38046f58c951bd909c61388d73043635d2138c24f1aed09be3cd8c4a84db37741188dde84af043c1338dc8821f09b4137825704a6093c6cc8d9b1b26361c6c48d831aee043c6ba426f84c636a2136c25f1b6d099e133826304b636aa133c25f1b71098e6d080031b45097e6d7822d1b61096e12682571b390936128824d1b19094612a82511af9095612c82551add096612c825b223a446c6a4425b8016355a12cc24b1ac9095e12682531b150936128824d1af5094612a82511ad9095612a8257223644646a342578016355212ac24b1ac5094e126824f1af10936128824d1ad5094612882532232445c6a242538016354a128c24b1ac1093e1268d69049e094488a91131a8109460058d4e849f092c6ae424d849a093c88b91151a85093e0058d50849b357c125cc471ab5002e6218d4c80130024678800a84930024677800a847b0024676800a84770024675800a846b002466f800a800f002465e800a800b001463b80068467001463a8006846300146398006800700146388006800300046378002845f00046368002845b00046358002843700046348002842f31246228c628417311c6218c60841331146248c5e840b310c6238c5c8403002c620800883d730d400541e99832002a0f3cb4d0015074e5a5800a839b275400341cb93a2001a0e4c9cd000d06fe4e580068373271c00341a3938a001a0cfc9c3000d06764c880028337263c00141999316000a0cbc989000506564c1800a8327205400341919026001a0c7c80f000d063640680068317202c0034189900e001a0c3c805000d06163f1800283031f84001417f8fba000a0bdc7db000505e63eb800282eb1c9400341738e46001a0b8c721000d05be38f800682db1c74003416b8e36001a0b4c719000d059e38b800682bf1c54003415d8e26001a0adc6dd0005056636c800682af1b5c00341558daa001a0a9c6d3000d05463688006829f1b3c003414d8d9a001a0a5c6cb000d04be3648006822f1b1c00341138d1e000a088c68b0005043e34480028217001c34380048213001c3428004820f001c3418004820b001c34080048203001c33f800481ff001c33e800481f3000c33d800081e7000c33c800081e3000c33b800081df000c33a800081d7000c339800081d3000c338800081cf0024337800a81b30024335800a819f0024334800a817b0024333800a81770024332800a8173198400440b78cbe002205ac62f001102ce3158008816318a400440af8b860022056c5c1001102ae2de8008815312ac00440a18952002204ec4a70011026e2518008812f12840044095865e0012049c32b000902461938004811f0c84002408d863a0012045c2d90001022616b8000810f0b4c0044085859e0022041c199000901fe0ca800480fb064c002407b8322001203cc18f000901de0c6800480eb0554000407382a60002038c0b7000901be059800480db02bc002405380f60012018c077000900be03a8004805b01cc002402b80e20012014c06f0009009e0368004804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3f65808d3b15f9002e12884dd049a095412f8e5d04b20a5c147800b021e095c1368e3d1c5638fc6f5827501fa37b471687511b7d03f66e28dd9020637b46f58e2d1c5637346e780fd0f1a312a081cde71baa37946fd8e0d0206388a147c28f1bea0aa40868e08852f0aa408682971c1a38940058e3e89bb093c74342519d363a6426e8e8904a23a2a26ec25f1cb20b3416b82c5849e3a1212fc2c509ba0a54712825f052e383a26ece3b052a387c70a8e171c7238b464f8e2a852b097c7058e0904ea098e1298df084bf094c1478df684a70a5426e84e704be098c26d825289cf099c6e144dd898e374a26dcd910d8a364a26bcf4b000e3d3226acf85000a3e1a269cf9313f23e52268c4d11896416424c905689a3415c5a29058899f430c20f90c4899b316c87085fb21bd132e880824922050a66884800922150a5e1478dfb0532131c12b8dd6851f0a5c2658267051d132e2638dd489933de462c831b1eed131e6e683dd1b9d13167158e2d0fa21f3410b44c39f8a3f647ed8fcb1f9a3efc6688fb68983314c4f38b1b0d3628521d0cc530d4a2c6c1d044bf842e08c410544bd86220d1c17044bb8d3e218a25cc9a1143912de2fd85ec896b246c48c83168967000419d84b2895b28ac51a86b9095a085c5228c66895b290c25644b385d20b82258c8eb189d12b6524821689572f345dd44a98e561a6434844a7968e2702252c7290e560822251c9dd17962eea1d3c3a71482314a250cc5118961c0c3d58171121d12766278159042e06340c888e68937223c0c48159042d05ce625816902e61eaa247ca8918a9121e4718c4e8313222c0c4888e89070ea41cf820a890325cc400888a88ff312c4b9888b073a1ffc381821688f7407480f80a515a63152140c3bb050111e65db8d1f177d023e208808f082d11d618c851e88df2d4c5aa820888d721746264187830e0634446446998961eb40af84518f72085a223c9ed13e60822222c5310a66082a220c0cb019a081221fca5714ba085a21ecc55151e34a4548415f98961eb40af87a888772a2c62a4439959e2b5410b442786022a42212cb051a222c1a211c8a718cd107e2c48bd518a51036299816309f91006299816309fd0ffe15c83fd834a0a421fdcc59061e14c41fbc529194a148a1facb2d1676319a1f9c30f0862104a1f8c9e104110f164498cf911210cc65638ac5042d0ace1e283bd0e5e0d820bdceb51d9504ae59e8b0880771c0c487403999f61eca01bc99b152100d60958c4a804b009401b8c4d0072314c01a802f0076000c010802304362f4c1c6817b10420f5a0bdcc53189a2f4c1c683310566314c6268bd3071a2c6c625812d13b6285c18b817b0dea313a0bdcc5b0efe057c0bd43ef841205e60bc8c50856731341c68c5317a60cc415943eb95263152198cc531636314c4ed872f142e1e0c3db831683930cc40e4877e87d30df450b43e38f1e1e6c3c143dfa1a208ec86942b398960acc096436193b62c12052d01d084e407a012c037189a00e46298bd3004a00dc62680390076000c10d838d014a313a190c217048b2684549411b92e625dc09340a78e5e312a052cc5316361bd41b040258072314c01b8c4d17a6008c0108025006a00ec017803918a600dc626811b064209146288977014e00dc62680a512a2313a052c0230042009401a803b005e00e46298037189a046c19080a516360914001821b18b605ea053cc4b014e1b0c59e839c87bb02940538c4a87233fbc802417b8f021cd4628897702f631542fc839118b10f56832823520cd0dee87583d482f731441ad837b064a0824400817b12250f3e4898c5082370f3c5a2811a847b08f487a43d5847a43ca08dc037189a00e46298bd302350dce397878286e3279450a411b86e60f3c01b80390076000c10d811a86ab17e42f6419d833a0d5208dcc4d06e2029c08d83d486e30dc462787ef06b50f6e1ed87ae86c31bbc1b043d587aa313462983a106e2313c1ad86ef0dea1fa410b899504110f563ad876507aa0f6e67c87b0848731441218c4f1232244a1ebcc4d10ba063442d433182de0cc21eac75b0eca1eba198c331042d0f4639486ea86e70f3c01b8c4d007200d401d8c5316360e341b943cf9916312a198cc530662072c509433182de0cc21e5c89911250efe44c889d18cd0ec6854853521550eb651a8cfd14650e866298a151a5a284a11ed0ef047a43c21cec39d18950e3e58d838e873b1ea468587aa872f1cd43c0417982f605e448943918c260ebc2f6437590422f02190cb1b06ea251c190438f8e5e2cf4580438d92a2313a1c1c171031e085a1c0c88b1a3622321bdcc530efe0d6c0b8818f062e0dea1beca3b147a319a1bdc2171342284a192c32518a50dd6148812712ba0dce3c08d0b0efd0dc64a88c4e86df05cc10b4361989a314c1ad87e90fde082410b89e1132a28521adcc4d10b6346c42c435582fe08220e4cc5302e60c5c10b81c914250d4e4dc8a2a8663072410b432f945a34b4515430386063152196c5251992149a195cbd310422fb4194c9dd17710c9e11e8632864b2764191c99b14290c8658d873b0f010c7e19c83330409020e27c8501010614c410542ff86860bfa115c22f0fd2209c3f24213884a1084105420f84263194112820f1119084e109822b11190c764a5895318cd0c5e51f8a39042d) (ReplayFast.packedGroup 6 0x127e45282210a2d09264a9824916462f7c6008c3880d7127c035425384a61802138c2531c3609c42678e32856b094c15a84cb1c390f7e1ef84cc8bf717ec2664641a14e42da31fd0a5216d18f685390b48c77429485a4639a102425231bd081212518d682182de8c67406c8184631a03240c2317d01b205d18b680c902e8c573fbc80346299fe24012313cfc71fb918967e48fdc8c3f3f247ef461d85a63eca13ccf2904f1186e79582788c333c0478a46179dfe3c5230acf011e2d182e7698ee88c0b3b54775400b80163b0a301c00b1d81180670d82b484a718041298df28c0337bc7034299a1f20a6216bd0f705310b3687c90fc858b43dc87e40c981923aaa145c0c91d51002e064800b1d59097e1458e928193180416282d7059a032412f8e5a8c030a2c74b45fd85163a5214cd0fb053108f6876823c899b43742664543a1b6150a1efd0c107bd17ee85f83de898f42f426344d1a176131a16fd05505bd0b7682982dc87ab41441ea84d120bd0f561ea906c8bef40842f9d00b0bdf3fdc2f6cfe50bd73f3c288cfb909ab13247d242d39eea0b4a168cf7305a10b2e7b882ca89a73db416444c985b2134c26a8f6b09923dea26ac4d51f11134e2698f9684f33cec13c42c19e720b02149cf370525135e799828c85b317a416c84d71e6214447a044d789ae3d3a2f4cf1b0bcf3c1c2f2cef10bc73b6c2f0cec909b73acc167ce9f058f093c74642b59c6209c2127c4cf049e0b3c1638e531c5e0ad2127c24f1cfd133e70c84cb9bde380a133cd8304cd0b8e6c0826685330b8c14c84cb220d0a6614c910e85c70b8c26784cb2209133e14c910c87bf0f7c86784cf21910f7e1ef90d6898f131c86684cf218d131e1ef90d485bf0b7c268906285bf0f5483842dd85ba134483042dd87aa41ba16dc2db09a2417216dc3d520d50b4e16982db09923e0a16dc4d51f210b4e2698f9e85a30b4416984c91f010b4e26a8f8e85a3134c7ce42cb85960b442648f7e85a313547c642cb89a63e6a164c2c9059613247be42cb89aa3e2a164c4d31f3109e613c82c90a223d22164c4d71ead0b0616f82c10a223d1a160c4d71ea90a4e16e82930a223d12149c4d71ea50a3616d828d0a223d0a146c4d71ea10a2e14582d30192395c165428b849e3a0a138c27105a20b241608e5484e3093c74042678526131c133828d04e20a2c26d4499968a12646254423957e2aec21183008a0f407480f847b0a0d0ca65e9832889cf316430984e6897b000425e44bb989a226c25d45df98b617e42f644a998b60ebc2fc85ec87a3086c25442e180020ba4170406180ba01845f6888a845b08b41e84243846e090a13ec27d1899176e71687bf1c55106620b8cc90831175e20d8c8b082917563c18d010f11174e57f8d0f160d174662788ed1a0623aa2bac463049215d432c41a1846614cc0bb820d02c606822e7cc5b0bd902fe11880be8b9b17b462d451f8a3e31622e5c91118a117264868c508b8f23a462745c591ce313a2e1c8ed189d17064878c50800f001c4c345bf90c631321f6c3ed18a916f60008992847708ec5fb45b9800a275a2dbc2490cb116c611887268b532a4462a45a7951a31522d2c00105c1168e5478c548b2f000c36d4595846a2d422c8ca1d18a5163e50d8c52895f08d4257458d846620621b2c36518a5162610d803286c70d8c62945298a523162293c52718b114962928c588b0708ec2e541e183c231320edc1db18990206001808083af075c62641dd83ba31320efc1df189915fe11787e485ab001c16a436d86da314a1b5c36b18a50d9e1b38c528af7217c626457790c231322b7ca1318a515b642d8c4c8ad728546294567849230e22b2ca1918a500260048c3e8abf23946274125824a312a091c123189515763d78c4a8aaf08b437545558f66312a2a9c7a9189515063d88c4a8a7b1eac62545378f5a312a161c0090cc50a5629b853d18c9098e626882117a6217a026c22f118608dc3f2880118a1012e026804b18a61aac62640c98586032471a810d1c5638b471b87bf1896385c70d8e0504c637ac0708dec849737ac3a58dec8193150414a8e171c2a092c14a8e150a8203241318e071bde0a4c2638267051a09c426d828b1b0231f46c1424b9c0238141258262819337ac0648dec86634074198901e83b307646264551868e0d34102454f81ba035c102454d92861bec3c2454b9d5e227c7584549967a276c51945478436277c36086908a8b2b2c5688c6689b7136c6ca4295852a387a266c4cd21c9150e26690e28a830a54710426784ce3702263c4c71ba114ee62786f90a4514ae50b8c528a47313c48d88e88a4316ac2cc8c64872b3f2c1ca8fcc8a3b3c0c48f8f048a37313c48c87ef11d9146680e8ac3203d145e4568229042e1456002820a8a233cfc14b8f3c8a173c447898f031e0a3bdc65c8eee8a133f2c5208fcc8a0f2b346334505921231421b4c36918a513de2d18c5889cf0c6429444b9862e12e410b44dd957e2aec633439b85ea17e427c42bf8b5206a42b442b78d3a2852154c827105a082214bc2b7057e31444bd8c4a851f090411f820484eb314c0a78157142509b62918c5884b316bc23a425784361a4212ac83710620822128cc5313ba2f2c50e424d989e23b468b88e8825b29a45338208821f312c0938c8b0259040e7e5839b1f99))) (q (q (ReplayFast.packedGroup 6 0x8243f68255189e0824237804c88c3118422a415b82b6044410440d381a6034457f480f8632122420d480d8e821d141044263989a226c41082628eb7314c588875a8d2f1a5c628480b80be201a404cbed14551bf6626820905521fa437e4807807a16220a5c14b02aa14f2402ccff0f051ab662887030d59200e62587b70e0615523fdcc5505f21fe637d843a8fd734041f547db8fb633fc32a47e59896085c35c84688fc72fb436182550cbd157662587b70e0615723f0c5a10ad11f7e10181fd0a4d1f76629858f0b221aa420f81d8845b1c241164655989e246432a47db989e24643f984b086b731345ec87f506b51f666298bd50a551f5e4a6895706f91e3e5f686c314551a3e29581bf0ad50f8e3c7879b0d1e0f8a3e7c6a90d4a16243e3c1af189905c6626882102e11f164ac895105220694626418f8abe063c2e346ab989e254435547c386261692239c7c3165611cc62947c3965231523e0c0410b11054e0ab81530efd1ef6625870f07391eee14f81b105211ece44b87ff05051c8e62983170e451ec67f586e7a006405437347af98a60c5c10b89a30b211c86390859089ef13dc51743998732082a0b8cc4d112e1fbc13e8cf70b7d059e0ae825302ce05c429e47ad912e085a3d5c9970b7905760b5815d0a791ea684e90ac8f4f31640bb853306591e960f686688f47313c48d86f904a51e86627894b122e1742138cffd2022409a129cc4f0b8a344c2e3403b98a20c5c25a803a821b094c08682708f3f13a429347959f563efa3c8ceaf11623ac23c6ceaf042a3ac23bed01d086e407a021cc4d0416193c02186688ef71c2c2caca3f0d95108e211859518cd1dde0c1877598b209b466385268dd3422c84e457b8dd215ea3b9c2c505ad1dc675788ad1d611dbe76c8ee0832331443ff889303220f3a3b6c03d0cd11b2651f86c88ed312343b2c035011e04c2292c2b9052110e6664852482eb407421c901e82d305a40ae85a282db05d40b685a282df0fac0b7843a8ec30c5428f460d855a0af436f452f98b21834297826c8eb70be434342a5854a0a7c6268bd304f91d4615682908e9328bc6958a308e871ae4517473f8fd2082239bc29f034a0a420a4cc4f12320522399ceaf114a3ac2394cc5921320ec431d90a121621b82393cf6705f63da2392cf6705f23da236fc52f0dbd1b9e31986490c6a40fc31b82dd0dcd1c5e48b87168e3b1c7462c4723842e12e44d0872199ee163a38fc6c31895094644b8bed111907ae62989a704a106560ca81eb18cd052662782a5053e12c43f78c4c828f38b471581470292082a38ec31506a11c6638c8c4a8b0716b416142198432160a251c46f09451c6e10d828e8e330ae40914717923a319a38ad01520551c4e815903e8937041407f814d09351c460a781170a791c2e18b82170dff26dc51a46fd8ada05442bb46eb978e2f44633426384c61ba6689846a8dcf18ec83f86e10dcb423c371d0a121611b862fd84d1047a150c162837b05ad1b7e2968c648dbb05340ab853c8db70a7c1ff46d9846e31443458d090ced1b5e4dc899d16a616f236ac91b042d1b4e48d85b08da30d2c1a2828e8d9f206c40f82088d9b3b8477b46cb8d5e34ac36346c998a61a8c35a46c78d762fb451846b597a61ace2958d250ac91abe35d8bed145d1ab648d85c08d571fbc2af469792361c1c2e0469198962d0c625870f0d86154a339cc530d4214ac33981570d1f33fc3c3468d8d4614ac0ac846a8d1731443ff89190b951a266298bcb134e1a1e2b581530b210c8662a830306021be419046858d421ee43c346838602085c4d085a88cef08dc33b8c50857f15cc15f468198aa269c601843a8cff314c3528bd90ad519f659286a50cf71bec4a887808cf30a7415582908cef1ffc12145ff980e17fc62a467598aa1be432c467382ae054c3c1467189e21732337cc530af201241b2466d98a2172c2e087ff0e060c5a335c31b156a1042334cc4d03b632840f046678e061edc3da46658d36095a0d6c1ad0409028e1ee80a30aa5198e24680c708a919865f3889d111d197e5158a2f0346126a32ec69d04ad0d9e1b38cc106d5196e62a86f31806196662a89a70c8d195e25a83170cab1fcc2e244b98972314a329cc550df2171c0ba85a28ca30c542d2435586aa316a17acc5300820bd20ebc1d719520762327c20d0422082a1fbc0df091a115217acc5305ea161c1b2435187ee31621a7c34f06a20812326c9b90b79192e3258b1708e63152325cb1d18a50be617c89a918a51926815902d014a40447f98ffc8c8f3154588843a85b741e482682da8c8b408c81b46439ff2404a300cff9201917de7e88fe68be70a347dd45ef9f4e3eea26bcfa71f81134e26b84d28bdb3c2478e45eb9e123c8a2f4c4bf1de5179e76e8ef28bcb3b7477c42cf859e3b2a127c24f1d4d178e7478ea68bc3093c75045179d1e3a82288c4db0bee40e226dc4d50be6409226ac4c90bde403a264c4c90bda3fea264c2d90bd63fa216cc2c90a223f4a164c28d09aa3ef2146c4c9051a0b2416c8f6e899313247d4428d899e0a342f48f34899f13342f38f1e899b132c2f28f0a899712fc2f18ef4897f12fc2f08ede897f0b3c26d8ecc859f0b1c1678eb6858f093c1638ea2849f0ad41278e908067003c006821b00be0c7c01943a98752291c528839f097d) (ReplayFast.packedGroup 6 0x22e437687010aad1ace3598c5287770eec18a84b28bc717f42f1496b852e25ac14849a3962a1cbc581499d93ee27d41044035989600d464b81248d1f2f4c3474999934e2f2c2b548119022313a4cbc24118b526560568c6493271bec4c749918d42163a4c7c9a718062a5239ecb05084a1cf4148498d843608224c5d03f05b92626361888a80c7018c2c4458b8b1616da4c3c20904aa200445b897a930b314c5e986a50ad5260e360865e93030394102497f8d4a1a9c1b2497d8d1e085a4bdc7ed0afd230e35e88c292ef226c44849719802159a44ac155025e22524b0c961009925b614b829092cf1f9c48c85c292c3059427c4487989e121c2af495f981a173a248c6d10922115206ac0d501b608124aec46f08f118d631a863692ab3e8c7d543a787460e9c632494b858e0b3c0bd878d1d3925268138947919a40ec1ea4945970e42aa463c78519e61e1a3d6c89b0f59231646388c5041104ee7168e2b02761efc6254713a02a1c4c16e494193de244249fc3b118b10e9e7e583a71f9924f65138fb6927311bc4cf85bc87473f347e583a3126f142462949359f9633447e646458c8a0b6a499ca6b075e31521f8c9e707e124c659e892f8d8628ba37fcb350dfd154e6258b3d0aa524b659e8b15161124ae2e08d190b9117fe2ff8c4e924f1cf46f6810d1c2e38543df80c51c020ad2492c209076f1cd437788b9076d248e0d581af0409121e6918486924340743be8093041524566288eed0a3a3bdc7864877989a1a9443b46e589a20bec3724913967a312a488cb071a1a2bf23fcc7f918a9243e62789510a352436627891904a5242e5368a6f04110ede537870d0aad0b9e1db82e706661f0a14ac1c5001a0d0c09bc03f121104d609a8137052a04c2285cf130a163bb477b43db87b6312a484c20508821622483c6c1103e1a6412b402989322cf40144547903e151a45fcb1515fd1fde78188bf1e090c9e626829f03b5089e21a83268447088c1138c6482cb05943fb8c4c818303040618204920b11b46324903a05642c4480d03f21420b7447fc2fb211d23f618c85d691f71bdc10b48f98636175a478cc4d0af223c247bc0030862082a478c04903b105f60be851e91df2b3c10b403798aa2c4401b45cb852e172a476cc4d02ca0772475c1630a66140a036c12700da048a474cfb71faa3f5c2848fa30bdd21a62c8868710d1239e62989a71796164434488698396085a11cc86904723142230cc5b046d08a61d580d109121182110ceaf1d620884114820a88a31edc22848e583b201fc0ed48e3989614dc682854091c32c6c58048d9830609b246ac6c30a6d21e609a813718c9025604a820a8adb31343fa8bcd0ad9219e02087eb835e076232ec6bf0cb91d6611982168ea71a843ac87530da6085a370cbe7147a1d22320cc550fd6169a171c2e32146190443c86e08f630b8c43390731fb63fb47ea87b08dcf0b8c43390730dcd1ca6171872891a70b8c370463590ce18d216dd07310ce0b6a1eac86707a917f613b85fc89a71c94269428d84ee1c94133828d1f810b2e39282ca899b09dc13384cd1e450b4639282d08c3b1c9430e428b84ee0a2a12fc27704bd093e1338277049d032613b80c88993099c392827709924032164c2770e4a099c16445f384ce09dc39285f28bd309dc13385e8899709dc13384ca89ab099c392827709a90b6613382770e4a0b647f345e184ce09dc2f044cf84ee099c26748cf84ce09dc2668f1c859f09dc13382ce858f09dc13382c6856b09dc13382b4821b09dc133810c897f09dc13384bf1df1182e005860a8c0b002c30245fb85c617ea1efc2e307bd131e17184c689a30b8c2684639a0e618e231bd0730c6d0b7643382dc85bf219c82282de919b41cc83e42fba0e641fa17cc2f905f63152465c315082123260ec803103bd06de0db81bb0409230e39588370cc9070e0e181c5040923062858ed71dc111a662581050d6e11a2443cc4d09761a7c44d8886917f24a44938216917b313414f81b103b10c6e18d8c589177169c69285a2916310cc048820a8b7f31342df88879a2a11aa441cfcb07523f323fccb150ff10d9e629803f06cd10ce215843318c9220619d834104091efe71687bf1c5509c662a8ff5014a09c243fc99f170121e68599099213921de4a8856c90eb099c13b82c70a9605ea439cb150e722bfa358cb3516111a56358869504ad21c61ca8fbf1f423eaa431c23d0a860dec431486d93b2277c10448699176313a430c9dd1775180e0328588801709dc30188691d3a1c9c430800a90d30a2c00547278f1a3a2213bce4f1ca21c9c13b8c4e8e4f059462642e397da432a133c72704ce1a9c1714727989a1c9c13386a905c51c9e62982e3009e099a392c72518aa1c9a433d04908e6411a431d0ff0531218612f80c88d071a0c62a485f8e821c242ab485d818a0ae439b485b98b2147c13680b90dbd216606281af1015215e0d8884b8b3e15a23f1cb3d0fc520fe3a286bd0cb920ce2a58e8a905f316418c859f0a3d201e0d788069057315437c882995aa123a02ac055004a162212cc25918b1209662d861306a9025e04e8097082d208e23e84548db7031436d481d86360c6451f86c690370f743878414902f082412a88169033126459c841a902f1d1435e8256902b0c3c21085d69027017459e8c4a9023)) (q (ReplayFast.packedGroup 6 0x38446084ca89ab0ecc46080e10c72135216cc0e10766230416c45e181c21782267c0e11182133a467c0e11182233a167c0e111820b3a163c0e1058d0436070810c82f723040bd44bf9182038425f460b9182182a005c8c100163b4c775423d8e7e08f21bdc73f06f52be61d98fea95eb23047684ae191823b3a56ec3b31fd91e6659286808d6327bc35847938f261e645154ad995b2314462788b5128630b439d883512d224ea126c24d13c52b6e62d85f10c12173256ccc5b046d2b5e2fc8ac7876a2af2562c1530602085c0dfc1bf0b512af6280850d0b992ace02885889563316c2e68cb4955f063c1814aad85de2a021c1c2ef07052aae02083648dab246436a4aa9808200ca54dc47306c9278e2e385d10bfe278a06ec04101b92a5e0b2855e8d632c54616873b0d612a4e616873b12752a4659a8a58859323041d980e1059217dc3c482d890c71cfc1ef8862951f1b0c5f6888e8bd717ac1494a8d88521482544cc4d00922a22545cb3d13de03f2544cc4d02c22a1e2c381d891ab312c59e88d48927124c1614a858d46085a541c9a713cd2376629858706c51e2649a8fb68e7f3164873862321d118164608ed10c09142e77e850a8a9b1e1467a878884c3247c1308c5084eb314c13a81571a62163a1c1c8dd0a9a1e040a783828d331a6439f4a818abe0e0c2e34a7f98aa297c58a85a294f731544d08a64918308e476342b598a23bbc77d88c081d703ac36082b48a9f153c6254a63a056298a53cc8ff214127c64f589f104110c2618483ea835b06d40d64a779042296a538c5ed09a51a9e353804f1899241e39c89f1120d16f6070854b189a088409d894a84bb3c0c12e8f04888f082448585bc856b111c3a4424b856a03866f58ded0496038462549f99dc63bdc4fc4a6f919a3f0a532cc55164a1bec2474a6393161b9252ecc55091e34ec2d342b5856a04343df8e1693cf315458883ea8fbf279c3ef4a5b977a34dc5dd4a5987520eb20becc59063205f2016c02d004e0da24bec45912f9290604c8a408fd7313401e87ea8eb310c4567875894af1b0439c866489073f2c2418fcc94ab3f642618fcb1f9a27ec7d58a470fee294e1498f0d1e4129267e588bb1f99290621b8418945b165c10b466b8cd631624d4c213102a105c04c820a86f30dfc1bc836884ef2c5413b472589ae186217ac88105e9136e29189a887ab1b1402f8a3084ef1bec54a42678c720f5413b872504ce136c81e42938c720a4a169c63905a5134e31c84d2858318e4160461b8c72186a13cc63904f10b2631c82c88be718e42f942d98c720b62513c5f90a01287618c83ac925b1cbc49647598eb2082a27bc59f09ed286e2b885689433171c2af877f025e0e0a50bc417082a126418d8a3480f301e403b81de81bb037402e8588942b037c39886909427316418c84e700fa147a508cb3d0cbd01be20d806f0821283e1408205069e19421d5c45d07561152436c86d0d65282662680491179281e07c80f10d8617024bdcb5512f5281628c90088edf3c44285851d0edd26c662784b50ba1019e6258067021d172e14889b10b95280e3be817500061112500cc53062e12e435186b292ef1aec4bb498393e2260a462cc5112d2231410489fd90020f3a459ceaf11663ac24fdcfcb14a23f324fccf0f1dae179a348c69112e6312a4f4c9f10d8228aa1cccb1113b61092081cfcb1f9a040c1cc49e389f205960b28c4e93b30414084868293af2c444e749d58d76226c44748fb91f631524e9c07d0a5123ee47d830293a324e42af49cf966a0d824e6c1830afd10fe7e5843f1f99272e3f78919112e16324e4c49b0d95241623b8904850b27bc14246399e5e24e479640c98c7203244e38ea48193032475e49c79d5e3ac46588e9c87673f8c7f083b314d631524e2c9510abd270e39a827a93831154233845b18c91cf639e86f19a6e2c0a2abc6f10aad26fe633891d17f6171a42acbbf1a3a2ed2428c85110aa157a4deceb90a9626d24ddd02b131623fa4dace8b0bc6313475c8ebb0f1a3a7428b49b381a20a7c4d8ccb3052126be62a8b170b4522fe09688be935b0ebc49988bf18a926ae29d89a9831e085a4c9c99b025a16f22e0c25511150ac614b82b10b811fc681390290a324024300437597da0dd22bbcc4d112e1fc42bb43d181de0f424bec46318c905ae0b5897c930f312c5a187bc87a30aa41e846199faa0e5447446158c3218547818f051df63bbc65c8eec8f0717e42e7416b8f0605ac3c0465793b6247425a83f5145d18de6258e15049604322a0c157029a1502018c4fd03be0764018844485f7195c62742df85be0bea165c2df0c6d0a4e14982ca85170a2c75e463981923afa17dc2fb0c71144617d909085b70f54811903c85a70b6c392826704ee1442168c2d10e4a0b4c7da498185a23ec2466c2d11f5d0f561ea88cc85bb410416e496781c626024acc0a518aa05d445588a70a0d1cc6070873118951d2e070874b189524e64ac8c4e907f11bc4c340f381e624e236cc2390db1194e3298c4e903f2c944c9480b92ce313a3efc81f107d11a608084688fb7030c40544398fb6313a0fecc5903fa080c21c87de8f8b250c3e247c7928625644a887c705211b5e4f186d68cd7188c33548c393d2230a45dca47090629443ac45478d3a151a403c8bb18a91c0606688068ddb) (ReplayFast.packedGroup 6 0x1cf40a2877e8e7b05946258c4f04721f04093803503d61cf46298851109e1fa4436473d84ca0264018450382ca086c62786fb13ca2c942ac856117de140c39e87bb053e1c043f582970d8a2114447408f93ca20dc52b402180a2008408a88e50832023c219820a8ffb1a240ba4793885a201a39ecc4f0f02153435087cf150219fe1ea81b914f519b62ac85610ac6212c62c46658ab215842b187e118b118a6097877e85a7316c11f8023012e1184628856105a6312c06a865118b1181e0b281de85a71cc44f28b2517de0b4c5458b3d17622c140968c590b4211de361848086ef1ce434d878085a727945458bb10099025e62d83bd012e3162136c9dd189e1bec11b8c5104722c942ac85610ac61654054824d127225443e382970db21a0c1188445004a076c01585888153246c48c8682814328c467d8a34812f2b6478c8c5b1dae182c627823718a21474776861704f21bec11f823900462c9486c85590ac2158c2cf85a10b2616741d8826b1f6e3a7428489dd0142078c6258e1704e604342fe80c91d4a2bd44de8ee515c23bec7708f11122a3c9479082c105260b444c086271f863f6456e862b0c2620941fb848d0b9e3fcc4be89c10bea40047d08e0118ca3eac04e80a91f7e40747158fd50c5e178457c8ffd202e40ac12890090836025c808830f0132409c110909905ba05ec16f85e70c7617b426985ef0bee180416d8511214242c41ef823d0ee60dec2a184c7215a4274845908d210a0b4c4d3867f1d1509464ee859514be316c62782390d022af42ff8aaf064224e4116c96d0db1078e2cf89dd0b42313c37d8c510ab2158c5f78b3d0d8625cc3c784f7063612d4126866d1272254431184b70b8a05940c388c9062e08c4381844511b20f3a050cb0f12cd026e5538a7e809b1afc3324029917208b2011cc5918b6078c2ec85dd14d6026c81980231f462b6478c8ed70c16313c11b8c510a3a3bb430b82790c3a08fc11c8c5321b215642b085630b3e16842ce83b111d63edc74e80290b3e27bc2ce85d914d62c5456c8c4f047e314c2ac85610ac61ca459a827b1896244439a873917622ea40268041051e0bb4000860712c20822026c2730e721cd44f785d911d629ac6278c5306ca0da41e680a10c0e140427c86df02ca0a84026829104120a5c4dc86d9152100a680482f7075e01042c48ff306ca0da4362802d01422484014872f0c0e312c70b90850a02020c139810d21321b7c09d85fd054211dc0648ea50522380457a89bd052e3b945708efb1dc23c4448a8f251e420b0414988cd1f563f0c2618fbf0c3e2b7431490010c5a405431a902b0c76262c47f90a121620f7c11e877306f6150c26390ad213a422c4a3902720223ff457c8fd51fae220c39987ff04a23a2c2f940298ab215842b18c530082162401686c506d2086c2cf89ef0b4223ac2ce8b15189e1bec56c8bef160a140c24c8b3d189609cc1bb82a105220a5c08a8061111e06240c183a914620c6c209826d0e7a2b3c56a8431086e082c0018029042e0ae40c4473d888a16a4118819f042e1eb439e475190260174053c0a716091cf645681da86ef0d941b480a1189e0ddc4ca46078e721cd46278c03102217c64cf87f883c7078c62c4575948e085a281cbb1106222fa14dc29b05560a4213dca5f166a2c120f1c09b0046316c56c823718a2314c2ac85610ac62fbc2cf85a10b3a09ac4f786130ca2173c14785f5008216244ca86c5053609cc1488c4b052e1cbc59e8a8b0cce2ec4508409b98b60ef456c8c5b0ac2008c62786fb048208fc11c85590ac6316462d8c5304f6313c2c9859d04d6026c14d8291010a184c50785cf008217fc0f181db02ca27121bbc6df0a02140c601843d02ca089c48f85c48137314c4be8c6506da026c22a427b854215d2139c29b0ea109ae62d85f10c0e1732027cc53008216241bb83688047316c11f85630e6209cc135804f162a008c53583c10f261cf2011c731009e09ec58681630ac2316c01185610ac615643f08c588047008c3288c58804727bc11b8c51047e314c2ac856117de0a3c06a802318960da4545893112e61b0c5d8818907511e4e06a89128cdf02947f944bd9236246438b8a45042d09ee2b185610ab2212c62c404f8ac219bc586816318b608fc11c855917de03944b383070b4a0c6c25e823f12ce000406f8c4b0e62313c37d823718a2314c58a844913de2cf41b68365145628d402783e30d7e0ea43c3827b04121ff43c98242961f15843288c58961b316c62985610cde08e4586466f81da19ba586cb150ab2313c4a5826b0e621bec2b18b0d047e1584020828f05ee194462c4b0d83b2254433d884f0abd15d62fa8574960740444c5902711fe251c850908b216242741ef90ad047a131c3b98b018a860dea394c7291a6e2bf24cac36506d202844ca4afd962a297c46049a38be217d4632494b8bfe300c27c48c18e5e1cfe59c8b048e53297c59c89a28b7b23042de43b38e7e144439440e1918203844a5426787662304070826685a70ecc07088c105a50b8e39f82e28f630ecc39f87b090eb230407088748dcf1cfc37348d38e7e1ca231cc73f11a517de1d985f6851b230407086390519133607088c1099918ae1d9862a87230ecc1c8424f81c2093a264c3b301c2230431c84c88be7038446085f28bd3038446085e88997)))) (q (q (ReplayFast.packedGroup 6 0x14aa337c3c10ca1194e52386fe8c0f3ffc80887f10cde409a2b6c5c70b8a24e430345638fde1742019c03f006515861de846501a21152212cb3513de10922accc0117f6319a247cd0306410f9e2f785f6871b0ef423283f6833f06e40cf83ea84df22dc45c820884c32b04403425198a611941b2402184de1cec01041bf9e060984782402180423a2412f80c90c0a2bd476b8ee50c2a313c37d826f189a316c1c690d90ab215845f78f1904f231642cf85a11f6e3a742a58ea51d722b84770850b1e4a0b04168825118b216842cf8c4f0df600846268c5b071a15642b08bef162a08dc52f89ef166a31441f3823913c6221c28d850d0ada0c0436a86ff095206fa128d009091e184c6288eed122a23dc28e8f21210a0a4c1d884a913023fcc7e1861f07222c5439789ef1c2e043428b817b0bce17b42698fad09863efc56e88e920022be480a86330c920b2c11c89e3110e25b428d9099140618ec2b1903315d60ef42b68abd04a21b522b6c82112ee346424d448f98b608da1f3cc4d1042313c37d88f7180615b4628848f07ce25fa0aac1550efd10ae62789510d56194c10b40bf813204e421580be8bab1a7c3dc85d48cc70ef42328662913720042bf43d7989a1a945e983d6910f140427e85ff152d123e62688210df62f342bb88870ada0c044d7897e8867269c247426f804231341378951189d09be11c88c9004231342ac8561189e1bec47b826f12da3162137c021189a232411c8c4f0df623dc2ac824d162a31646268821189e247448b8c5b0ab2184c25489ef0866308c5cc889b0daa0bbc2ff88df157a09bc1de889d12c110ce4f78c4d18b6184c254882115fe2c241de8b2d16762af437585ff113610ca4b6ca6b189e2af43fe85ff0436157c3f4812c92c30fd4582492d985a25a449d48f791ee313a490c3bd1359244643c810e91ef300c475c7f5090d226e626889b0d3e11aa1f3c3cd07ce2ac2464cc5118b608da456c83f189d078e62786fb03c61e040a789aa8d633a7435848a593de21b659e8b049053053c3c2449b89361aba409c831100225ea3fecc5b0ca20a3a358c5e10d611fae36082568c9b267c5a9864c8faf267c32647998df61e623c9c6350c751dce3be820b0e7b4074218901e8d6305ec41980e08d03297c358467f964a0c5c0f5455d8aba1f922b1cfb71f5a130c7df8add11d240042b1466d87ea2c22332d01d203e1df447b81748caf1bdc414454d914a22b410b41e383c6153462945f388a211a435b8d070aa917764ce8b391611158e80a8af920563ff4581412f825e1e1c08b8151111d04be0978155111d12e635986a10971150e118821688670bbc26d437b8d8a223a136c9ef1259078e2ea86a70a9a2a6c3c2416d85de05b410b4097918e1e1c35481d8804b0094559402180423162011c12f1121008656c8f1918b63b5c305823718a2313c28e8eed0c2e09e437d80210bb2177411f823914d6008c04b89e520662c9486c85590ac6167c2d083b11f6e3a7428481e3075e0bdc1598ff30d02312c70b908509f21404139810d02ca426429a853104da17f480480c91d4a2bd44de8ee515c23bec7708f11122a3c9479082c105260b444c086271f860e447ec8add2002405431986350c7610cc4a88e8b0be61d8c3aa8e011c5a03842f385ed09a63eb47df8fd515f23ff43249011131623fc85090b107be08f43b9837b0a86131c856909d2116251c81390290efa180411085028be7313c4a6895112ae24e437d89e5164a15642b18bef160a0a1c59d8b2d173217cc5fd87d707ea08ec45781db0d52010435945f3989e171417784b50e2e0b4c36a4433a0121564280850f0a6a426427c8165210a167c2848fb7076216742c98c4f13ca15842b18bef049a157c4d8891712323004501902b131623fc85090b107be08f43b9837b0a86131c856909d2116251c81390111ffa2be47ea8fbf1f563e8402087c10d8a014427b8657010612645e2823b013222bc44e841303b60a8421945038be617da169c8ab04750ace59e82b284a317fc17741e394d61cc45828b3d07820354625402198b2008c33685091f6e199474e8adb05a62b6478c8c5b1dae182c04b84611dda3144627851d0c2e09e437d823913ca40cc59290d90ab215842b185930b3a0ec40f186130ca220946258e170b9e0a3c7f9825104e604342ff85f5201217f463280c91d4a121457a89bd1dca2b8477d8ee11e2224547928f2105820a4c16889810c4e3f0c1c88fd915ba400480a86332132140c49c89510f8e3a2c14b80210e021f0433f8e011f421d547d58e2d1f7e03847ea85e715f217b47fe864909a640444c585ef05be17dc31d86012052251c28890a121620f7c11e877306f6150c26390ad213a422c84690850c8a10e43fe467f9c023c6476b860b0c2e09e470b810d0bfa032457a8ee51df63c4479282c105a2189c1c889811f863f6456e9001202a18cc6258485189e1bec59287c10f9e3e843c38fab028a3efc71580351faa03841ee8af90bce19dc7fe86490bda40444c584d305be17bc31d85f70c0240a44a38511214242c41ef823d0ee60dec2a184c7215a4274845908d210a1ff432245039896121462786fb0472279459285590ac2158c5f7824d090e12d428187350e7a313c37d86a10f9e19fc4d5473d8e7a1b141ea84f711f22b943c9473d8e02) (q (ReplayFast.packedGroup 6 0x3c9416082d11f4623347e1861f18a640cc84c8c4d21722d346258e170db6043474e89b50a2e2b8477089151dee3c8452a829315ba3eac3158fbf0a16313c5a68c51189a09dc62586db018a2c5437d8c5300920a7c4f7861317de300c2548a570ff20bbc5b2899f16e62eec590883904aa1bb414886690472270c14b854d0872171410b88f50765142e84283b10b0e10342858af921b21b9a285cfd50c32220c269873316b10ece35d888c84ef42645a68f19189e314428e8ed71dda3e8c700824b136a2b847708e17122a3c841498fab1f7e1c9457c8bef2172142c6278c511e321474745825f01922bd476b8ee51dda3bec7888f25058223347e1824b136a2b847708ef714aa2b74302861504f20b4430f862b2006402480a86330c9240cc4c582df169a385c58a86fb13de184c85c8c0321b20ecc4a386071176313c6018b150df6314428e8eed1dae3a2c62688b90e6a270c21c86ed160a0f742ba84990bee17bc26985ed0bce038426289a505de09dc1d78cdb083122ee2548a570ff22d944cf8b868a1742141d8850a85b30b642fb8e2d1c5604ec7e58fcd0f9a22ea5c3c25517751bfe41f86ff15291b9e80486e696db314c62c8c4d16da06ac0d78b1d04812e1624a8b1896db31646268c530632184c5a68c4b092a2aa458c8b1d047d2a5658a86fb1806267c3fc8a95075e2db25c1c9f713ea20fa5bfc9a1159e279a22ec42d08350bd6629845d047e090417a828e96ab0ef411f824101c622043e087fc917f03c445f4b2d8d762242585c1db11da2d524c7c501194213ea171ce8b04be03243028af51dca185478c82791dda3bec628851d1e223c9416082d1021a26d45708ee1122a3c8414989811f563f1430f84c315ba18ac86c85170c2640246268e010b7a179c2f684d309ae2dfc57c9003202a18cc324898b05be23f484284a911fe3fcc1718ffd211640444a38607204e407480f877d0e7a08841648e2d1c561f440a0875891fb1bec3098799131e0ebc66d88fc9553036c554458596162cb458342238446082a233c6f915aa201a1c6c5ff0bf210ea153c5850bea119c15385b6828b22041c641439c56050c0a24b7f8a123f525bec7cb137d2ab62ff85f915592dee66d8a9496f32f144df41138412044c2e04b679f5a2d9c2618fc515ba187c3154b67a0123eb47e285090f623efc26b8fb716ce3e824dfc9bf189d1e9662681a504ca1e922e5c5cb1272171a479c8f3025e1b525bbc51d1ddd2dd65ac84d296e30dfc1884b6d99b6106a42cc37f10b22d5a5b5c291019a0a3a5b3c37f07121f045ab4b6198b608da5adcc5b046d2d2e0d581af1696248a288c5112141158624483350ac1292e7e58a4b1f990d96629833506ca06bc5ab4a47948e0e7c269897f16b329142f6450b9f463a2c12f80c90c0a2bd477286151e3209e430e8e01049626d45708ee10a163c9416088cd1f86187c81990d918b6402411b8eed122a3bdc7908a5505262b747d5862b0dce3efc3928af896af08fc1478b4a96ab24e42434b218e6a1ce445645bd9c023a2c590817b000a16f25a8c15911190d96629823f048222041de858706ca0a3c1884b4f929a0932392ce8b189a1c945a784d3020e04242f684c501c2179a5a7cc531d1631343928fd509a63f2c7e685ed1176179c09d80e08aeb3f2c7e689fb0ae92d3658a896c96970bdc18847259f461c946294b4980020a3a5a3cc4f11721cd426d882990521e02543c63704961b6c7004935989a0a7c543414b8296165a474caf9126a23a25a2cfbf15d524464888c4a96832c444f28afe940f20045034a91891a2a4259fd01d203e2cce216843518c9245e7db8509122d2a1e6268049150d2cc63ff888c965f18dc12587db1c012cae1038e9c86970d2c42c4b2991b2222a465c50f0a1a14cc04a4867989a161c43345bb835e06ac1408b23124516d679282c08b1310dc3ac40398aba114401c425198a6012412840ad8c26081417b88ca80d73ae45704069977234fc5da404f98a62fbc0728341009e01042c48369005a01a4056806b0b7616d2071c0e312ce2c8e4408650964338047458c4d02f6038439984c4963b0c7c5814b1987862a4258bc099086e104a557c0e5155d2c3e24f8eb0961b20fc42fc6f310bd2c0e17b87c304092bae7ea8af895b301241934ab38a2e05ea557cc530672013a54dc04b009215aa45fc735117d217e45c885e952f407480f8773086a10b41114a91813e104225ccb2509712a2e48c858c91ef402444186651fb218b456e8635200218ec80a88f6950305ec7714a5796e22db421d4a4582f6179a507d01d203e1df43ac49e38bde29242fb49bd9f5a3efa3accad50eb126b62f38a7093573f5457c8ffc815702ac05781de82d3312c3db81690aa925fe7578eb1044225ee118854c92db1cbc4524961a0123bec3b78f250582233477b8f0d0c4a3f0c7908fd905262b747d5862b122f3efc3d840a78932125405348f7920618e246fc297025d182647f90d90c11219e4338c4c91933c84149486382f63b8c77b4095883601bc04a47f198a6011c1c983688c13428485884d110c505160a28c6486d70dac62943118622169205ac609016a106a37fc31b01e50d966298335009e0104224836486d70db463f836a899f133c26940d781ae027c09146e38c7623fc371863889730c5c25c46ab8d42) (ReplayFast.packedGroup 6 0x12e625c8c5285672c6c159456d84a615b231bc78318b518664ce881688cf119c62a460796fe315206bc0d71895181653087d681d703a407545f3821627621e8c0e907a103ce07780f28bdb06a42b987e08adf255c2b745dd94d2217a061c8b7102500ce061803284eb1e6462a414f829e09d2196c32d18b109c630382708b7706bc55744d3835e2aa2182c3050b4903761a080dc850b30b414241a7919e134a06ec1a701b915be59389708a1725a445a893a899b3c342f540b7816e27e2082cc4b020a17ca149c4cd05251366625874b09232c4459c8276891f163c698856e88fb17fc4c7445d8e6a1ce41044453966a250221ec7050b6110be24789d887572c945e783aa88532b042d4441982f617921f7c5e707c725fc0bd43d9966a27a21d5c95712e10dae58889e5160d0c9658a872f0bb90a264ce82090e722c1213bc6f11609089662684d909c207760ef8c7903b9012e02586b2840726d457041ed9fae2be2014cb6103da313c0148c51116a250c4b48a9283db20d401441e191fe234a0bcc6df0f610516626829f03562a22071c8b512861cec05cc835125902de5bb8f0c805300a462d40b586360a22059ce17021902ae7578eb104420894214842f0a41028644087c0813b18dc125885d1c0100a60148460809f2cf43c7402d862e24c2014c02d189a316413b809d18a200a462580df0472013c0d283ff053624e40d285ad0b362c9462786fb13ba0ef43098bef0b9e17fc0c785c70a7612d405a831b0a1e28c43628b5503d612e420f8886809f00a470b810d1d163a7428b8c4d18b209dc1de809d005a312c24680df048208fc11c8fb704be03243028af51dae3b9430a8f1904f2313c628851d1dda3bec7888f2505820b442848627136a2b8477089151e420a4c4c08fc31fb22b743158b250df6277430985cf0bfe013c18a881d051e248c10d8273016212a44d0899b100e1b5426d85c512721f1c0b28297017202ac4d1842d08320f744e183ee809f0ef430985cf0bfe43647ec8add01be12345928c4f0df6147478c8ed7201242e42eb84110a160f848428ff3100e0bbc800843112fe40540bd86330bce17b42698fad1f7e3f5457c86490596234c47f82dd0c0e17dc2f78fa1110216ec5aa87fd004a013a014cc5904ee313404e802d189e1bec62883bd0c262fbc0148239047e090405980b706360c544b38205043631446278bef13ba028425a8a39147e31340d28b250df60ef430985cf0bfe136c2e289390f8a05944b5820303da2d542b681e1083e00f43548325167a082419783e302f102de6268bef189e31643098277077a314401680b3034a16b42cd80b7047e0ef44b384530b4902de14d80b58df60ef42e785ff134612a423e845d100d02ce37d8029164a024c4618209133602c62e784a90bfe10ea049c973140d00b66268c5904ee02741de8c53005a312c4f780df091a31443098c4f17de1bec11c823f048216ec440814504e619441fb83ab051e118c10d80410f820094362804f0822106418d850f145628c40498b15189e1bec4f7861318061bfc21e82ef168e29043ac8ad312ae253452683f48127263c2c380b3110e265405c87c6809f086c62786fb0c260f7408a89c30f8e1bfc2c388cb110d00b66288c4d18b209dc04e8c53077a2fbc11f824101c616ec4408651167a0a3c3e086c5005a0c6c4f78a2a805b314c62c8277077a08fc0718241110231342dd8651051e1f046278613005a166c2d6829b04060d4414882a1009e11f463280b10b99013e1de8455016a25f2016cc53077a08fc0718241110216ec328828f0f821b14020821b162a184c4b982f506d6161c2068369005a024c105806f016e1234027436b8df600a4601897310220bd44cf8b7b08750bd62eb841b103612641ce409d877a184c62783190b3216ac244880f00de104417a836b07ba313c628850b0df625cc24483bd0e5e1b4411f824116ae19dc32889671246015422a8445013a0f644c789a30bfe09cc4d78b7f0eb2114430c436b98962a4406f85ab0b320ef428586d109222d5c5a5809d00aa09cc22287b085eb0ef4309831918a60cd440c8c530df60cd42448613077a0c64037880f0ca20bd46288335077a0c642448613152a2c3410d87fc85eb0bd42c3840d0fe20bac105808306d610c42ff89ae9033312c54886510b762aa414747b19346263a30cc6b70aa9142e3cc8cdb103d09de13b823685c70dfc1c4870116ad09de13b850918b2142c1d8908516223a2c12f80c90c0a2bd476b8ee50c2a3c6413c8c4f18a214747768efb1e223c9416082d1206642643099009189a42e45a68c4b1c2e04344da8ae11dc2245479082931302189486c84a91fe60e4430c8613189a0c642d7837f070e2c6474e8b4b10b20b8c7d08aa916ad18667db8fc312c23f643d88fa115ba3efc2c390011f5a103480a84d311ee18cc2f687330c6a179c0bd88d30a2e23fc74e898b0db640ac7008773058e050671681411c55142e5f7827718a231646278c0313ca184c37d808f169a1e6440f850b18960ebc66d88f901e62c8441f86ed1172270c17d86188e4b3ff4373c4a91fe518661ee8a168a170c64588861311fa1e6440f8c4b075e336c397881916090ece27185ce84ef31645b68fb704ee3a2c12f80c90c0a2bd476b8ee50c2a3c6413c8c4f18a214747768efb1e22))) (q (q (ReplayFast.packedGroup 6 0x18bc31a88d311fe262c8158725202d0f2645087468737008401443999dda10b4628436f8e3e154a1b1c0c5119d0a6638183ce847b08f414c428593ca30b45dc422d989a08b41714251818a1362116c021005231440428bef07c6313462c840d189e3a7474588bf0a2e3b5c12f8ea50de23b8448a851d1dda03247728efb1e220b04005861705a208b4629804904a226b484290330a323e8c4668fb71f86187c77b8f1914aa18ac4648fab1f7e228c382862f0c6a0a7c14283631fe6289c1e983cd0a6203ec098881c86c740cc85c90851ffa405c815898b11fe2782142c021005231440428bef07c6313462c8c4f1d3a3a2c45f85171dae097c75286f11dc2245428e8eed01923b9477d8f110582002c30b82d1045a314c02489ef0bd60a14238839b06c61bec11c816506de194c42e428587c6008462c8c4d189e00a4628808517de103474e8e8b117e145c76b825f1d4a1bc477089150a3a3bb40648ee51df63c44160800b0c2e0b441168c530092094484290330a323e8c4668fb71f86187c77b8f1914aa18ac4648fab1f7e228c382862f0c6a42e47f98ffd202e40ac4c588ff05090e1617b87fc850b436446941598d5e1aec0ac425198a62cd44f78c51106a25a44c38425050a2724325874d0e9e0d8c3298a590daa085c4dc8707118908b67db90330732275c2848f190c4e23244c08fc31fb218ac85c822d21b20ebc78c850916222cd44f78fb718a2313c28e8ed71dda146485c90851fe61bfc317863504a21ccc0bd85e714e23eb47df8aeb1ffa405c815898b11fe234a128c595189e2fbc190870b0602340c4a5891b0e0e059411c85b10eaa1742116d0d91e3214244f7859516223edc6288c4f0a3a3b5c7768519210a1db455e87330bf205ec7f985e70dfe29c43178fad0c6a3efc5758ffd202e40ac4c588ff11a50216626825113b231341f1802118b23144014822d0da2021439580d1053e0f244918291051e0a5c3ed870118961b1459c87bc845b00844f28b1113b20344626829f07c631646278029166a112c4ef838507920f1c491822c870b31341f1802118b2313c628802913b22c444f28b350896277c48c80d1053e279c627802100521b62128cc5304a20d0419d828e810b1cac2cc85ab01a231341538241051e248c3808085070a05e407389c093cf313c2f58297052208e412089230b4a143c27e81650df617124efc59501a2313c5f788e70eda08c41e483c7076a248c19089df051e17fc62580250105112e4f28595162203446278c5117de113422585eb0eda1b643ff8c4f12320a7c206829712e60a44625823910721bec2e28165031a13f444885310d8a04c408d476d989e17ac19085f9157902160688c4d053e0a4414780850ed9278686c88d293bf27745f78b4311ce09841de85ea937726ec46949d998a2313c41a88b512d2270e4a18a92936b247c2b649038c763ff431c9017120526be58a886c935b1d2c0628690932b313c48c88b70fce17124c9c60708ce085a0f3cc4f116a1bec4a1873b090e079c126498d8bfe2ac24c3cc5112d222d445045eb8bfe2af22c7c1170b1d050e0a18e2c852717ac5bb829292fb0c6c551841a8e8f1a5c47342618df209821f5c16f10d20faa082c1010209088e218822282571d1c0954941a04e0b7249dc27105b90f8e01083e2924f26047e14913a0520b72450cc510ffe246445048e7862e1c2c35d874888531bdc214415982b2224246bc21b051d233e3a588ce90db1cbc43648cf92262c121b7c6bb14a21d2216bc7f306dd0b1616282d68e6f092c49387371c01228e7d18c5315d607b47e58fcd148e17ba450c3cf1a121a2a2a0c915119110de45088a318cd0f8e1f18c51046d0f8e1f18437005231644738541189a2b7c57b8239119e235a2a0c23917962bec5748adf15ee312c3878c4f1806269c40f843906021a842a08a1e925b1b1444848fd8d7a11ba47ac6f90e0e16c2473c3e3086e00a4473802911ea00a462c83e3086e34dc62688ce91eb1ca462548e79a6e2c4411c88d7989e300c40f84391582239a467c239189e300c13a881f08720c042ca84d305ce0a3a302cb530c09232e086851691733f0c326cfd90dfd0f8e45c843718b200a411b8c5118a608fc1208881189e030c1de8af7076e1ff4326898c873f3edc7d18c5315d621647e58fcd0bce0e7c1f14289962a0edc14448bf821a22ee3948e16917310dc69b8029162a193413d82371642314242fc88112120f1c22a485d8daa171242ccaeb03da27ec2f787f714e1207662586c312e6261a21bc029046e314458a89ef166a19345908b08885b313c76b851d1359088e21b842d0445206e7d0881287332cd41cc4819a02e40aa40bc31b06a1204e26b850915d51fc658889e70faf340c2d447b1820e03fc47d4799a02e298a3c1cb0f1d5d191e1cd894b0c8d1d6649182908e733abc2a68eb08b1b1fcc2c6472b878e1f0a1c1c217060216c20f3cc5511ae0e0a009c013051d074e56481d31596079c516461b93c203e44c940e981d222fa026c9df0e56013214ac011001e0a52168c61b05a109e613c82d08c3b186c30e42cd84f2187211ec23d05990b1611e82c48c572b74315470595ba400a37fcadd20010a2e1458af48193032457a42c19e4e0b02378cebb15c11aa63118c5888570bbc2154651958a315201cc0391895) (ReplayFast.packedGroup 6 0x3b5c7728efb1e22002c30b85b505a21bec1d880212172004c86c8a6914ce297c8198bef1d3a3a946268fb70a12058404786271c2e04b41c8810d132a145c3788ee1122a23244c08fc3213225847d08587081a23da130c08f1021079e0c385c483c73b8448a41619186024c104401380263162094c0a9070503ae62989dd0971038e17188fa810b0c0445584dc80270e6c28c80e318a200840e38c5b189a004c629858715ae3fcc7d18c4f0a3a3bb4745825f01923b5c7728efb1e223a7475280851c02092c28b86f11dc2245416088cd162a04a40f38f1911923eac26186ff0016185c30e8fc50c3e18ac31786fb05de1ec439c817b0732135c0758c4d18a6161c1308c53189a161c56b8b15189e1bec09482ef0f621ce47f990d91d3a3a2c12585171dae3e8c84290b90a323edc1cf826d0bde09447fe8e1720560b641658643204e0b7447f88d28253314c6278587129617ac0b0844d08862aac18340eb8736038c62d8c4d0026314c2c38085047231440e38c4d18a6161c56b8c53184630a458a8c4f0df6168c09482ef15f60edc2c38241047e22040f1893904c2314c616823f048222041778af715d2313c2c38bef01d628545268a4f06061b541b686d90886279a130c5bb068a0a3a094cabb189e1bec26e8717129a171a075c6cb01d628d418189b90771004e01089e5162231440e38c5b17de038c1cd8c4d0026107c2c38023050a31340718021038e316c1cd8bef0026008c57d8ae9184630a409485ff131e14341de85ce8253314462783b70df6107c4f28b110ff209844cd83cd04aa0d145dd8239189e1bec2c3841f18a20b4c62786fb0be6161c628812902fe082410d828e8253313c24385c50ef204a43ec42d38ce60c844ca820904360a3a142c00917722efc4188c4f0df60edc2b78255064a00040cc803718960e34214856b10d2037c4c7850d0b9e0a3c36c844d0f9e258c43d805f0dc21372011c3b50bf20d54286898e802700840e38c5b01c60e6c6268085084a31441858239185a30a46118ae915f62fbc62786fb16220a145d38b95004614d40098c4f17de05940b084e1090e171455e8919076a113c183832111be1f1a009c4f90bf20e3413085a313362aec1e6834507a6004c2f98c4f076e0b4c46b88f3041205fc2e242d3989e0edc22585f3189e20044ca85cb064204a416987168897023c1044023989e1bec44384fd144e25340b285a309ba171405486a1025e22ac3c38d1900450a166148c2315f62fbc62783b70df62794588844b08e230a46118afb189e0edc37d89e516222fbc0b284e1090e171455e894d12320ed419087f90b460a1426e8bc50ce511c627c85f9071a168c4cd825517762f1450584dd129a1e02225cc4f0df6221c4c78a27129a0e342d1899b09ba09545e28bba884b08e4628830b15ae2fbc0048c4f07560edc37d89e5162210944cd825517722f142d18abb09ba1c5c5a7442d92d220d44e14009966e302c4ba8008884b1fe41c68ac680270394009896687a706bc14743cd989e0edc4f285950e160f2604783b9932a08221a2c3450e550c2e1de85ea85c7268432041c787c6316a071cc5918a2071c0718c4e838f3a2c12f8e9d1d4a071c700824b0a2e1bc46288eed01923b9c77d876f001618541cd8c5b00421ca470b85bd13f20b0416883e3189a3c64464898107323eb42618fc50c3e18ac171858718a63e8478c90852172436481985190732204c382862f04a218d4815898b11fe234a171c39b08a6316c0108d371d16097c74e8ea5038e380412585170de2314477680c91dce3bec3b7839b0e52385c2de89f905823c6446489810016185416883e3210a42e486c90330a3231341cc8fad09863f1430f862b05c6314c7d184d707720e5457587050c5e094418543b998a2313c28e8ed71e32421486c90330a323bb47db88a30e0a18bc12886352056262c47f88d2861718d44dd42e39d16097c74e8ea5038e380412585170de2314477680c91dce3bec3b7839b18b600843948e170b7a27e41608f191192260462683e307323eb4261800b0c2a0b447e2861f0c56313c62590b90616204c59a85091f422bac7df8fb709a60b8c627894b0bd6058417b42e385c60ee44cd88b705110ee6745825f1d3a3a940e38e010496145c3788eed0736316c01087291c2e16f44fc88c9189a0f8c1cc8fad1f7e3edc6288c4f076e1bec28e8ed717de0b8c4cd89a1050a0a240bf89950b8a131448d873905190c2e84290d920661464382862f0c6a0944815898b11fe234a171cc5b189e1bec58a87f9071a191c1738abd02c20ee41024285933628345c3425198b60942116d0851f563efc57587050c5e18d446988ff131640ac80b8fff0bee0e642f741c797de071c62d8c4d004208b420f8587106a0a1462941c7989a316c01083e3045a161c62989e5038d094680b8ffd0c261b9a0e3cc4d18b608b42c38fa11e323a2c12f8e9d1d4a0e6c45f85170de2314477680c91dce3bec3b785b5119a002c30a82cd038e0b8c62d41c78472161c62985090c4a2cd41288fa121b242e48428f1917de40cc28c8eed1f6e3f0c7ec862b0616071c757817b13f223247d58fbf15d61c143178635073217bc2fb8fff202e40ac4c588ff11a50c2e7db90d918b6421414f8f1905220a5c6278ed707923b84185891511923eac7df8aeb0e0a)) (q (ReplayFast.packedGroup 6 0xade62c909907621ea2136c32106021f5a128c4df0a5108b63908c52840f31643098a1283e7251485441c78d2a08220becc590c2620ba0bccc531a7629a409683f1056d05de308849282c33164309817c828731640bb85330ee9040e244845481cf2c8c10240b1919a22e204ecbef0026314462788b50859008e125836480273c646288c4f0a3a3bb4745825f01923b5c7728efb1e2216d462680130f1a02742f1806b1dc2245446489810016185c1688c590b5e3edc7e1861f1dee16842d680b1034a27bc62d802314be29a480481030046004c62c85a114d627bc05880e7213231640098c5b0046297c5348a6714d640cc0a186130b9a138c38e826c8207314c7d085091f5629547df862b15d61c1480a86330c92058462985091f6e3e847d58fbf15d629ac52f86130b9a17fc11c9099201243644f78c4f217242141d888250bea0de41658ff32066234c7fe8af111fe40445dc82dd083e409c20681028287436478c8c51189e14747768e8b04be032476b8ee51df63c442da8c4d00261e3404e85e300d63b8448a88c91302002c30b82d10b5e3edc7e1861f0b4242e40d29085076220942c38ff3047210342f5839111ee24640f986fb0ad9039e5788069038d008e628801318b216846278c5b0b5e27bc78c851d1dda3a2c12f80c91dae3b9477d8f110b6a31343c6809d0bc601ac770891511922604005861705a23edc7e1861f1dee42e40d283e30052421428c80e718a63e8458885091f5629547df862b15d61c14317814300460ef430985cd047217fc1038a150b2a0a4419089390df6063a0a1d0330c6a436412889ba81cf316400985a1189e316c1f1802901ce1bec1c1823881cf316462790d9189a314400985a118b60f8c2c385af00522cd428c89ef1e3214747768e8b04be032476b8ee51df63c442da878d013a178c0358ee1122a23244c0800b0c2e0b447db8fc30c3e42e42d6859b034a40cc0738c4d0026161c0d281f30649039e7008b150e521bec13b8c4b1c2e1d2c15c829b07fe1f14150823902f2093407383a3123624640a18fd90ef603843158fa30459010e00b8042871334e45324043802a006402143879fb218aa1bfca710a3a313a0f8cc4f0bd207c2144c5091f4507c628e8a70816302c45348a6704a9071e62d8c4f189a06942c383bb0bd62d5411c828f03e2010437d830a816300840148c51189e31641448c531622071c62d86fb076e184c1de80b1133609520e3c0210052146478c8c4d00261e34745837f0bc601ac6288eed04be03247738efb0ede16d46278ed71dc224544648981001618541688c590b5e3edc7e1861f1dee0a247d08a550c56314c2848fab1f7e2bac382862f038e421485c90330c6a4364128902b131623fc46942898026313c0108c59038e00a462d82890df60e0c11c428998a2313c0108029002631642d78b3513de21f44188a2b13720a221c1cc4d18a2313c40e82b901ba037c2c387c5051e221c1e3833b0a1e0b821bfc10d0e6e0ae470a437998a63e842848fab1fb218ac48b436d8e5e1f921b2c5e300d50c9656c8c4c861719a447689d0816702cc28b42e396be15aa009c01318b10b6606287ba85a7314c4ed8a210b210b067db850907cd05fe5c1806880273144009817f116a313a142ca43097905fe6288c4f085a004a0b0cc53134e2c946298bcb177615ac34d846e8207407c3328a9714ea24642b640ab820608c421f409f81fe05d2009c23918b602ac6268013013e314c5358c5102fe02ac009802117de05820bfc587189e103437d85eb18a6161c5f78ae715da299c534825507760f4c120823f06ca0a3c5aa888100821b141b48a2f02fe0ea2136c71b102105865768a6714d22bc412a80688157027c7d18f1918a2313462d80ab189e14747768e8b04be032476b8ee51df63c442da88cd0016185c16680132066184c53585cf0bfe314c2c3840d095209b41bc804102c109b662786fb1fe60ec48428a5f21b2299c5348255004242e45f78fb71f86187c1c8826d0d8205fc84c88f684db436452f90b9025a42644ca88f682ff313c3ff8919112206342e241618ffa090411f831e8157316c0098a5f14ce027c5348255004229ac5f78c5113de01a45778ae313de00845f78c53162a184c12a85cf0bfe313c120823f102210e437d821b0d822c74517825714561a4c0d186d5042e11fc2e288f907c220ac5b18b6f1775027e0098a5f18b6004c53586130b9e17d4055826b04da314462689dd17de008453586130b9e17fc62786fb00462b9c5338a6915e2098412a8161176a20040bf8bb91896171420f84b5081a027c0ac8a350daa05ec47c426d8026314462780c304c3023c09640ab98b6004c535903314be299c53490d9004209ac3098c4f1dae173c2fa8261210a3c642548ff30bfe02ac136417b959e29ea04fccc7189e1bec52f861314d6173c2ff8a6914ce2fbc1bf838702c22dc4047841100de106c625812d033a027c117848716062d2c06a893900aa0a4410582ad151902ae2d58599198e314428e8eed1d16097c0648ee51df63c4400586171e3216d4168823f04820ec485c861317de3a747528c4d06fe0e1c1c4816116e22d5c5a5806f08361c046258e1701aa42642698b2f015638040a18fa10a2e01ac0bd81a7119a27e44648b6684db42146288c4f0a3a3bb4745825f0192) (ReplayFast.packedGroup 6 0x4a462a40338ec2092c700810d1c2e2fb4745825f189a00cc06380b91272250c1ff896b1d3a3a9459e803a81731d840868e1712e61d841258e010066043470b8bed1d16097c62680b90ec200cc1098c5313ba31345438239021a385c6298539138630b458d883b025604b462a83d681733a747528b3d00761cb411c80b88077031c0f1823f04820a7c03582910242047c17380c7053e0a4408c8121136608e401d80c7053e0a4408c8121048208fc1a5828f015a024c4618001124900ee4ee87330d8624bc5158317147212d401d87030f6e1bd42d8897f05fa2a7c1f942e798a61194024885e842731341258e0108ca037414783c706760fda019c761021a385c5f68e8b04be313421681e3150e27bc74e8ea500d6084c3b0810d1c2e25cc20a8b3d04961b0c333842d03c63a2c12f8c4d150e3a74752806b0e723804062829f0522046409089ef048208fc3a78033051e02b4173873718a9084e62988c31636024c4b68933121604b462a801b003216fc309821312fe26a42eb8a39093215ba355cc53123212d435547618406078c11b8c5112d21d6641a82391386313a390c72118a91aae35587ae86ab0ed41aa43e3825a0f8a0f1cf1903c623223a7c04f17da068c498408d811a024420d44519d4a01aa20ac10d0e5e385a17aca6b077a174a051c41b082a028c2eb82f51895028e24c80a318a10dce22883728d1f314c352868e82c331642d781608e9b2fb44f78bb88e8f316c30984a882d7314c4f28c4d18a62f4c0b54673866e19ca3a1cbed120e11bc255464789ae191a39bcb1504f51cae62d8c590bf21c82392cefb1e211c8662d8613075e173a1cccbd3073111e64f284788e3f1ffc4e5471b9f6e14245a246478c8e21621ebcc5b075e20921b2c74b14be275a0b5cc5316361a941eb836502d51c067578eb1115222bc63346e797da262206cc8b301b11ac658a86fb0f151abe04e8c548423011c10881da8d4f2c6c4e74695829a28d221ec6f708791a36485845286472c9419146738ae2212a29fc5710fc114e641e804c8a6f1a9c42681d8860b15c4010856885cb0b94182443d8f6e2b0421e425793ee095a09ac1350a7214fc43c41bf9d623abc7818f05037e24a424f415f902e28ca0abc15f0a6e055c10b465b8ec23162325c6cf1135191e3c48aea84bb29c40df825c8b3f31642cf84e68c73081417b831185d20c420dac1b506861f02319c2170f5a053444846238dbe13fa30dc67d12a21bec685839a86b73134352835a84bb14743fb8c51000609741054611989a2a142bd46058fde2a2a2fbc6d5060223d410b454381920a2c12f85fd1d3a2a1c7444063819a00fc03140d98f22150c09e40cf81b2033c290817683c708dc6278ed703c516de15185b6888f08244dc84468af7313441087ad0af517ae59a8a5f06d517a614b89690521172e3098c588b7f184c1d788148b7b2f8c5f4871680af015c08745bb8bfe17322dcc57905fe06a22d5c89f0505165e51f87428adf0c6c50e456d8036220a23fcffd202e18cc31a863b08fe18e22b5c9ed0c0903b60768e00883b0c6424a841c85e7082c22282f28a9f268450f40118022003c36286c30a9e1f02261cc5309861642161c48b058507766268163041a07720d4c1a90fc111c6125847081c321d40708c4c87b7313402088e48747312c3978b3907b50a2e1458eaf0192097c7458e89195e3ac2184cc590c46303a149c30918a905e60bc8c5485030a4c62740e398aa2c94071426d84da3152073c28101cd0b3e11687dc816f0b3c05b40638022018a1b2c365189903e607c83a28acf2fb453b43cd879a314a216c8b508590d8e06883628acb04243d8455395063152298c92b18a1124e199849280272fbc009450f81de186a00cc019002a04f200dc01f003604f2255c8210955025e3c28939012d078684281e08a1b1fc462a41d783ae313225bc6a9096d13f640d8c5288e31ac423844dd92b6159a26cc60108690e8e62682a917a60e8a22fca3f0b2d115e22f84570dbd0bce179898e897f12fc62743a38fd221da1a4c3490745130e67a8564897f1bd4291432f8d822fb419744bd967a03f2170c31505c10c9662685790649124e18982e088ff42c485088ff131602948154479979611e2016c9db005911c674e8c4d1d12152c559446b93a6147a186cc59061a082a041c20b05e2020a1a9cb3506a510d681489468183312c060820500ba043a111c43504450b563b28c4a80f701ec16a430989ba0c221b8cc53134e314c5e58370889f314c4ed8a00889b316c30985ce88971104120842487fb0a7c1fe4443840a0c7c031443f916e226a031c1b700c50ad677082b51dfa1dba214c9e511c1109614f875887d7313c4a888ea87d31bec58a878487c340245518a7e83bf107c5e981de87a70c6403740b7849617f4752806b1dc612fc05b8c4e879b28fc4c8429389960a4a0d3ceef034d07760ee8c4c85833e8416042af9266184c2e6422198aa29a432d413d8442152c62641279896111436f8057055e04f409343b98af2215a1d1c57310ad0e7e35185be861b1114186852887372c94352877e87331a9423541299622297c190826d131a340c4d0812918a10e2e84582b68707314c4ee83e886f30e44316417982f20faa1b2c68d18a50bae18d85b885bb2cf44f880fc80b7082c175805b0715))))) (q (q (q (ReplayFast.packedGroup 6 0x2947f9876c8bdf179437885ee886f0f9c00a8a0e842711ec10984368e7738b43e88e2a8cb7316c2fa8764899f133c62d823683bb38b471581410fa2283a025c04318a631343be873d0ee6283c32781dd147e19a420f804a886f10dc4ac427f9c2e09fa267cc2d18a2250c39d84ce8a173edc49387848a0706dc32d44cf906a142a13fc27f099d120e7d68fbf082908461448502803f0eec108401d803e0074241478781fe04042ba40178212042c2ba4015802a005c24147858c9a0a243b645918b22314a2c7ca450f0905360a6858e84e309c44a3478594e20b023c0c3910eda18bc31a89028533246c14c477b93161b8e86c86e28c8f29c43234419883216c20f6c1ed1ff9199e75286668713315459282f907121fea3bccaeb0bdd1dbe0a1830c8bfb249c2fe476d9f561bfa3b5ca810831135e26b81ec824f312c222813f024d1d9630985cc8dff178c37f44cd948a133223fcc551fea11fa3b0c3bb0901078686c8c5903c20f5c7f986fe8273316c30985cc824b312c04c8139090a04923acc2ff0ad11d3e120823f0aa11aae62c86130a5115b62898a711f46314c1f3856d059105a61778169042d1a8e74e86250bc21aaa2edc6251d3a385470087bf0bc2176a2fec64d10e217f2131c6a304c515de52f8320873f31345ec85770f5a0e7c10b4741843e3b6415a45b39f5616ca033cc4b0572019a390c5ff18061c822f6c34f0bd91cd612081c28a7f06f43f043439f5a135a0e0c343038214fa292c0c50a491cb62898a4502761e0a2edcc4b1c2a176c3554713a1522e3485543138af20c4a138d00904e10f4e30983d28907120c49b4709870e1bc42f34705849605dc74546259d3a189237fc64d0bfa1bc63c48fbe899b13343ca43f198a60fc419182088dcf316c11b46af96362302355ca811066111a34cc23718b5015e625813300ad092e125806b0de2271c01946958802020a2d8ced7189e294c2d8851d1dde2912185cc4d0b0e0c2a33dc13d1489199e035872702190c9652287270a2501fe192807f11e1169e62a8c030b4d192e30983191709021655f843701090d6e4a8835a8c7300cc5224285850a1b522c8c9a716221642221cb350885155e39a85568c6f24e42f4462b989e1bec60183ea8a57314c3528b1b0a5513ee27f8cc109f518a64f78808821b043403586f1138e232a312c4cb1d4a1bc40bb8e8b1195008e6268e890a96008a095c60b0255145e29b856f0c2a087c28b461f85f2022c21d85ff0899187648d86aa849f132c12745fd9fb61bfa2f7cfdb0e09179e7ed862a8bcb3f64382403b930200ea2f1c9811f8916fe466803a8b6723347e245b19e1e2322145c28b1dc916961458ee680170a2c00540c981923b922b7c0c91dcd14de064800a81c303842f2451381c2179a223c0e11dc5092e12585e2878f092c2fe410d821a178a1a0c1070add01d63978074819f09bc1e340bb8176033a008c34100210c7e4f8844685030c7c31c40b7816e0a02219c43318a911d623a8c5881130224289850083271cbc0c943238646314a199c1650a6d0c46199831080c70ce403144218e0e108226ec0db0686071401240f997a2308c58f84dc81e303c407c456f8f5a1fbc432454384be114229ccbed126104ae30a812a8a2f16d413c412b825609e228ac515189e150c28b8c5b046d145e2168c508a2b002c76b8ee50c2a187428a43d193e60f4228acc4f043e316c11b44cb821a17f21e8c6bf07a1087e6288eed0a3a1c9210eca97043a087c59f432d83ca0cb20d3c4cb034d141662789510df619ec34c855e85830b04629437f9f6e3efc20a41e1a10a18bc31a871303c1045e08b8628835b15cc0d68568834f0dfc0d3448f891e314a27cc79d0f3628aa252c13b02821454262424598aa08cc00b82170b120912003c94f000d10ce601843288eb184c23a4481851e316a238c6951455110e4ed88e688431be448d8ac10b61094612885a4882b23a457543f39266316a1e3c2090fd2192a0f6caeb03da1e242f7436198961d04384836e867f0814020844286772cf41b04313867e15a217ec18302f90bb6402878685cf275468c897684ff38b4715813b0f9a2922109d01d159a407a108c0dd0409080e4cc8c5283b7236c298419392e6064a048c421012200a462a41938d862cf4333404f93de013a0c5c9ef0e9d05de74e854b08a104ae15a85b48253064c0c588908057164c2ce8c64804f009c01581da824311c42f340b98b6605da04ac2111899023604a85288077187c31287891f85004e0098e15021a080c0f18c4b12de1d62009cc59002608dc62840338496145a009c033189a06bc0098033189a0a3c4f7827f03c6080c0868e17000220e45f686c3034a12042528b3d0d8625cc01d40758d8625cc59e89ef0077199c32f4013806601d4745825f189a08e411b8241124606bc13f81a5189e078c74e820310723a94086824b017201ac70b8e01082a04a400982ed01161aba009cbef0e66006c00c8eb10626004c628897300022ce41db870f02421e5c43585050d5218dc249803a8027184c24a89a900de315409e808d002504a611b8c51021a385c4b9812903061b9a094c3130c26147a090c97309021ed43b58618806700cc627411f8e1e2d0c3da40c785f213e2019c033046e314205cce8b04be31340f18a871d3a1dc4228403b98a6) (q (ReplayFast.packedGroup 6 0x2fbc2cd85ad0b422eec42a90b9083e30a40fd83a70bfe17642fa82690e96110400081c70fd2226a134c4cf1e3208dc76b87e50192087c2da8a6f102e421402b867906cd095e3da8239078617fc12b87e90df6271212bc239099e08dc62887b5078617fc4f78c59047e067c13485250c26015c2ee83d1025a0824000844116d625ac0ff836c838f2f4420f8b3d13de08240e386bf04ae28bc4298333050a12c2232c5d9048208fc0688465110219e441189a2874f149470a8c590b4242e465285ad0b363edc4f783b1210a08fc84c87e5017a0abc1de83c105d640cc2208b6b0a5e19e4595866703c624142db83a701822c54460436d8f462cf428f831b0df61eac486836c8787133c62c861300ae067c13480bd05d6147c1e081ff16d50bae18d804e853b3eac7db8a6f18b20ec48429099201203040f0877d149109a61208c590c2607dc28141bd847208dc62880570f6a09a462c861304721ed411b8c5100ae17744f7865d04822f4c0de823f01ee159a134c2690bfe1e8c227895100b909a662c82b3017906f662c81bd036e2184000831517de082428f87e91399067e2678f19046e3b5c3f280c9043e16d4628851d1dda182c1688289102e31641eb8ff30722015c59e89ef1f6e1ed41d89085048208fc11c8613213224e414f82a3053a324c134826500ba11b462c8bd3104a31641eb819f0bfe0acc05e419f93de19745e98239046e314402e85dd18b2090411f86130f460c5c22780f714b6067c533812d0dfa1fa42bf82170abe0f0c0c189a114ea14d4175851e833f0c5c4f7865d16222f4c40d86fd042e067c444854888db314c7d180f714de42e40af859b0b5a2cfc1b383bd08da220c326862f107511b662c853306a20c6c0274367967e31641eb8ff30762090411f86132132173413589a3074e11b4326862f10760b0e440882282bf3164120823f18a603dc85c83d71fe60ec430990990f4e1994441864d0c5e20ec1de876108ca0eec4408823058600fc1b389090dbe0ea4362815e907740cc31a863b0bf60b1427d84d1216229e44c587150e524022412cbef0b42218240dcb110a1e266c0cf8a85143d205e3eb82370c5631421e1cc590472184c38e828f043607041048a5b078615fa3f2c25f09963a2436d8e148faf315462c83d68f6b316462a83d68f5f42e4268477ba03e05d453a890c838f26740e34745a162131a214c72f08511c6e4b2897918cd1b765d890b88b07131c2c1414b8dba1c440a6814f02950afe2a882be8dc742141d886e28cbb1d1432e438b94f229c485882c10b06180426382db07151b9625b85c488ab31641d8909903520d5485c8ff308a91b2662989dd0d911a9e39786a68bcb29e44a487da8b070f7c3f2423b908608ea2b1ca790a4f3ff4858901107be2524162908b0fad11562fd8ffd0b050f3e137820903020f3a0e3c80d038d07d623281f48787060c5f7852683eb220422a40f78b420bfc50d40f59626254c4b840c1924e3eac3788fbf0c6a2bac31d86490f6902fe31788190ef5017648c856280af31642678c4b05720314309849700ae0f041e181b705220a8c11f805d051d015e2678c4b0db6031415c8c590c26125c40b8c4d08c202f40508c510bfe17d411c824103ea19e41488c4b0572031402b8c590df603d407b82530182247c38e8445017e1b7a0facc5918960ae406281b7062a1c740fa871a826b17942f7850912a90176060805d026a0d4420384030e31160e16290110dc907e62fd89490f5d07d60fa81f90a3d125e24b8582902f31543a38c58902b180416d480998a614ac25f8316900b2f4c2bd47bd8c761ef23d7c5110f5d1fde31a898b0f63421462c909907621ec234ac5870d291f5e15b87d68fe32fb422146e592821b923cccffd0f3213ea3f2c4fb05891f8644286288c1318c480886350f2218223eed0110f0e26aa393c10d0e4e01aa304c63b131618223edd0b121160f7c15b82c50faf131c27d47cf8c5a1c543bdc6350ef51ef62fd87afa1621ebc16247b58bf6262c37282c48f6318f430447af89a213ea372c6e509f51ea631f863d0762425a3ced08b0f390a267db8627051216fa26ac19d0abd099e26a902904cd0b6e81382da8c7b23fc31e479d91fe428a3c8d017205918c680a86308c2f405481645378a6e185a005c00b0c2d182e30586168c2b14dc30a4765801618522fdd0d90bf50f7e86c83de89f74364580408d811a316203bc53309f601dc3ba40a1847e316a006c00d0141021655d80848683042c1a045db93d61e421aac35518b50a6614c8c50817b1d9462d40bb817a02ea2abc5db1895111e534855681c3111c07045fd8bfa142a223c24b088d0e661cc8c4c8edf1e8c391424f98b216bc3b741a98ae60d3c0d4406b849e01aa3cbc3910c5d1c4e6298fa10e251e4659a89b9146d02ce0598a448daf242c36b82088f1b1fb42e2478185f20c7a38dc135021d047e35c87b9023d11fe2848fb714de0e1c84c83b1210a43647d5871b0bde11fc28c878107ae3fca179c13b02820bca13fcaeb04fe1052227cc5317a6113a3c5cbd30f462802058cfa118a63edc28480b0811b082c187808c889f314c588844e8e273eac38d41f383e61c4c1fa478998b60ebc2ef4785a1621924480406380c60a02324d0090c9113b627685cc8c9319242f790148de34024318862d202a) (ReplayFast.packedGroup 6 0x95e62989e517a614aa00ad011002a26aa052c26709923fcc05282da84a71cec13342438282144a11dc409081e173a115c0c90c29025e59286f70f6e025a112c271211504fe31184ff027e1112108c9b9157107a674e81e883fb3a747008c4d1d1600cc0dc41fb941e050416441f794be114a0dcca45106606e20f7d0091ffa40444a484350efa1cf4300813d02c107a66268e890a9618e20f2c4831ff9075e5f6882105cd071e33f8c52837b385c0de8c4a81c717fc07141bd85b6099c0a08a0e83770c5c2a7821681c70c0407141b99c02291439985130e5a042426241b38326385a08fc72f12e6047a0cdc54d166105867db8211059104de5b282e2826b0ec462c410d80ea385a066c949086a1df44f186008197064c0164063878e1c1201fc03f18b5015e145821e809731344a8839880870b0440a403f93de015c267803f0086314c0258c590c26051462681a5019a110417b871d037a02f2025c06318a6316462681a50c260a7c024866907fa1e940f282eb0a3d010e267803f189a0a7c02181a507822dac147803d03de19a2021c4cf007e066c02581b91f423c6462682371d161b6c70a810d1dae3b842a08fab0fca15bc10f85b50bc6145c2df8709026a015c068874b026e40240688b112066032c626829f18b205840218613017a0afc3be81b32172078209ac03f189a133c0d2804b07fa31643098319017a09641a881e50449012e28484cf1e321f9401f8e8b189a1b6c70a810d053e08dc28b856f043e16d40dc8fa10b7e3edc5378387034a004c38981350336012c3178b11048208fc02b8c592132184c3a380bd07623fcc7fe881903664214165863b037642e40d49033131629e48588583056e422c4a490110e5240220ddcc590762426428484cf1e321f9401f8e8b189a1b6c70a810d046e145c2b7821f0b6a3e842df8fb714de0e1c0098713026a18bc3a38ff31ffa2064165863b0c26090411f8c510336015c41d8455103a40220d9cc4d134e13b45e584f3036506e602b82b3037206ec066803f189a069462c861309021c740dec4e1126906ee01f8c4d099e0ff46268049053e069449a86690f4a138419641b98b9a184c62c41b39536075a0cfc97306dd010e62c8613189a0a7c0d28043047e111438e84408337315462c874683032cf4397855c81eb308c07a415f802a283c3e740d981b21142070c0e114a5052662c83b1210a426430490090a3218bc40c87f6826f297c248403f899e015c01f806318a6279462c87d7026e2c445e985af09ce14d430982590306067c11b8c51047205242ff8c0117f6340c05e82af05ea0d8c6148b9b0cf2057c6298b1117a614d411b8c51047224e4151826500ba02ec22786df12360a6411a85c312ca1c6c1c1837d0475057e4b58299089e1fbc02e86050f42211c1c14149807e018c62c87d70b5e139c11b8c510a6a08e43d1871f089d04de62c861303ee096201fc03f0fae08dc6288c590c2608e409b85cd0bfe1e8c227895100b903b67db8a6f0a120e1c62c83b1210a42640764147a10a18bc4a082cb0f6104de01f8c530566015a076c47f018100fe2678f19046e3b5c3f280c9043e16d47db803f1f4629bc628851d1dda182c1688289102e31641eb8ff30722015c3eb8b3d13de184c1fd9085048208fc11c80ed046e314462c80570fae17740cf823f047206ec17b844d0ec217fc09b86fb12a20f4426a4137962a04da076c0f72172057c2ff85d90bea1e8c0a48525038e385481981810e96110438e82e90a66051c07682370d223142076c29d03c604343938e8901da012446e86fb121e0ea429c41818a4a385462c8241047e03dc85c8b3d13de184c148818116561e3c0ff831b0a3d060681987e50cce078c394829c8293324c0a4415f8fae015c58a8c59017a0ef415789ef10d904de4f7886c807f08dc62880570fae177459e89ef033e090411f803f036620b441382a9173a2e9c0968001033628ac1b5828f0d8a04da01fc7d7162231641eb819f0c26015c0af81bd03020004533819b033214340dc84cf051e00fc5b5823f1622015c59e89ef046e31441208239077a0bd419d8c29173628d427c8a2b147a12d451d82b10d8a07a4484831d06b20d5c37d824c8373173437d838c8303015c11b87d718a208e40c085ff0f4606e44a8805c837327bc18b8538830308e43eb823718a2015c2ee89ef0cba08243f487a118b2067c0af81bd16220abc1b1896b03022fec48e86fb04a5060611b8c510bba08240c08239053227bc59e8b11017a0bd45cd85971852308c15783bd06760df4517879b079e090c36a89a116220f5c59e89ef017a0abc17a850d184630a45cd81b9095904de4408136838f034414882bb18b2090411f876107762204232803f121214b40fe41bd837a066c02741bd847208dc628893913de19742ee82090fd226c429c415f846e314462c80570fae27bc11f823903760bdc22685ff0df6094c25a853882933164120823f01ee42e433c823718a208e4132814902be166c2d68366833f208411b8c5100ae1ed42ee8c590472184c0cf8259030608ac4ce806318a62f4c6298b110cba0824287899b05a5018e120823f00c5067e4f784cf1e3208dc76b87e50192087c2da8c510a3a3bb430582d105123edc02b87b50bba316440b823f04720f5c7f98391033e06f46298fa304ae))) (q (q (ReplayFast.packedGroup 6 0xb2453882c112760b7c7ff901118b2184c84c87bf1c2a08fc12082b3014a08e462d823718a2314c4ee8c4f03961e22052d0850bbe0ec453c8ff30c7a42c43008583056e422c13882db20661df439e81a9027a3a74052403998a62c9462589dd0872080c0e381eb021214ec38181bf159628f44ab875d00722b4438d40a798b631643098c550f1102664a88851101101ce0ef82c080bf314c4ee8266805f00bc17a81d5189d00be0178c4f085a1a64628402f805e08dc62d402f9c020bd478c8eed189e314428e805f020203fc39d802f18b63b5c6298b250df6015470b8fa113ca02e47d580a7078e032410f85b50bc614dc16685bf0e121a841b89085189608fc4cb80030a32316484c83b1024e42e40398c5907ad01ce7f986ff0c5e3ff440c82cb0c7617ec16284fb09a242c453c898b2066313c17a8c5b18b2297c37d8c53077a184c05e85ff14fe01cc1c48ac3013a10741038098814f3e84629881314e2144c2278e8a8133026418640678bfe02f202fc02f05ea313c629806718b631646258495047e297c62886fb164a08e41eb85f30152026c2ff80bd08160bdc02f80db024600d414b88a10d061f342fb409b94fe026c552853080cf314462d89e514be2bf43878973077a316433b874701c602f2017c02f18b101563978684805f314c17a8b2500aa279403380a700ce316c120823f189e0bd402a8127217208e46288c5313ca1d1c0e590851e323e847768e01078e147429b82cd1dae032410f85b50b7e3fcc1c883b1206640245929099135e312c70b81490bfe02f417b81af01b6017c05c8fab0dfe1f3c80e901f07f229f401a8123130a0f34132802f0b11052617a8c5b1e32313c70083c71dae032410f85b500aa314c120823f13ca31441d887471f423bb428e8537059a16fc7f983910472072c84281272172019c4d78c4b2066184c18c86fb164a10ec3fd82ef0b46266c58b8073013a0524103830d088e2d1c02c83dd127202b401a81af005d052684c8ff320123144009809d1f561bfc103830d0f9e000c1e4817481730b4c6294073989e1bec6298b250472254412b81530855019e62d8241047e313c17a8055024e42e411c8c5118a627943a381cb1e323e847768e01078e147429b82cd1dae032410f85b50b7e3fcc1c890330c26402437d8b2514d616ec033849518960a8c461872f0d0a15040968fab132a178c0ba81e080cf0bd402a8c5b0482314c627861314d616ec62887470632106c0bd841107ba02e470b8c4b07a60abc2fa823913ca072c78c8fa11dda38041e3851d0a6e0b3476b80c9043e16d42df8ff307220ec4819909900ce01cc1764067a172053c3988aef00ce05241958e8a829f314c627817b047227940e590851fe6402437d8b251f4219f40098fab0dfe1f3c80f826114e62b544ca814f042d049e2a882ec81731cbc1a040558912316c3098319077a10441ee841b07a61b4411f824118a23c6462782f50df6314c592823913ca111c1a48747017a42e40e585ff02f601546298c4f05ea184c2448319077a106c3a380bd0bfe05ec11c8c5113ca072c8428fa11dda38041e3851d0a6e0b3476b80c9043e16d42df8ff30722196c20883dd07a640245928af115e619f474580131f561bfc37885e30682312c70b80df00ce3a740fe8a7109fa19247fe82cb20221ec40a3893b203e1cf4539813d029e07ea02ac38d0ff6168c233899b068a1ff4218825512ce248c10d80550412093c2c48445041620044ca86a109ce2fb420687d90c660272033cc4b0c260c6415c80670172049a1a0cc51189e1bec6298b250472230c4b98685025a1b544fe43338426141c4b18892865b1a944a88bd310420d020e5c6fb18a62c9460189a7179609d421985910d12130409681cb0daa1e3218ec62f00a5077661183aa80a70ec47ff8819059618ec2fd82c509f613448588a7912820774321402f80a600ba17acc5918aa0f5a169c01317a6152c6278c531c02004c0f186a512a2208434782d300d50aee70080330bc20aec745416b989e314c0788c4d12a211740b542ed8ae6215a039c55100e620ba164ce01189638543df8512848f1884123841081c3380407082c908310bae5cc84b8837f1bd43db86d282bf40240af40e18832152c0df8e8b01c105b6414816c85c73144383891b0a610b3e400889483ab31344a88c530d4a2c6c0ea86fb06ee0b8a0f8c0c3076e023c36b41dd8e8e3fca0a4ceed1c020f1c628851d0a6e3e8416680630ade1d042da85bf07223a74804908518a600cc16785411f561db437881490c6a3ff43d8881313161c5480e901f0e7a2b3c4bf81dd03e10b8e6298c4d01e21a945e983f085a70d0426242cf9c02018c3518a81059338b4715813b0f9a1e0a154cc53189a1a943478804829f314c350814f05d905ae62682a902d50afe1ad8c4c83ab1bbc1cb40c7839e0754063898485771a3c26242b18cae31520afc93b086e2502060c0c10f0e3fcc62a900901821db40af42a398961efc70a8e011dc21c9c2ab41f9931618bc16f863b03f10a760a08694848729e43008912808729c40214225978a0e0a10ac225056d00be017866883bf090c5384127824e0d42075cc53164a2774075831703be0b3c10a89a11416085c3dc86b908bd09a60728967060e124a133cc530d4a1ad212cce170a250866296857d0431) (ReplayFast.packedGroup 6 0x10f470b8c4b164a042426280ff0662025c0178fb71e323e8470083c71dae032410f85b514de08fc12080df00e63eac38985ef009a314448d843d18962c9407f857303620d3c2b4802105f2014c1da83e507ed014e52f826c809b42e40298c5b189e08dc01c82390099014e629802f0a123edc78c8fa11c020f1c62d8ed704560b343138c4f046e032410f85b514de0e1c317803918a2246c21e8e1718962b0459286f5210a277428e8eed14fe316484c85ff00a60b04538851302423a2c06383fe814b17ac39b81dd18521d4c3aa89bf0402089204ccc5b189e08dc62a803904720b8c3548788812f313c62d8039046e314c0f88c50809b17e462883b512be0b8a01cc039189e075462a83d718b100e6629802f0a123edc78c8fa11c020f1c62d8ed704560b343138c4f046e032410f85b518a208e402690b9014e00e403181e3014a3e840178fb71e32313c62d82371c020f1c76b80c9043e16d4537803900c6078c3898fab0c92314c284822b059a189c1c386f11d3a029c37d804d21724024628851d1dda08e41de80990e66243c7458033148a29c4160893b05be40240178c4f18b608dc628851d1e323b5c77687331c0208e437d890f1d1600cc5228a7105823ffc808810117da314c4ee85091f6e3e8462c909907ae02f404b8ff30bfe180421c818f05b606f43d8894d12ae11ec4988c2906f9029681980a501d9032e39980ca81c7314c4ee878a8133316c1de8c5921320f5c1d880bd0bfe40240178c5b1c0200e403181e30e263fcc7fe90111f423edc78c8c4f046e0f1c76b80c9043e16d45378fab0c92314c284822b059a189c1c386f11d3a029c37d804d21722774628851d1dda08e40528099210a3a2c16580330c7617ec16284fb09a242c453c893b12820b0480e873d14e205ec1f7405580aa385a01cc239189e00bc62d823718a2029c052908518a62c9402690b9201214247db8f191f4238041e38ed704560b3431380c9043e16d4537838718b242641eb83b11fe602c4071802f1e32313c62d82371c020f1c76b80c9043e16d411c8c510072029c0528c5907ae3fcc05882b90df6314c592804d2172277480485091f6e3e8411582cd0c4e29bc1c383bd01be02f43e285ff0a76063c2e384b9123e2f4c0d080130cca1c4c38a8ffd2022051c5788afb02d9038e81980ed0f9e004c80f86a512a22f4c02e86c90391029e62a83d718b1025e28881350f7901ce62989dd0172316a026c04d1c2e08e4627802f18b608dc6288097014a421437d8c531636277480485091f6e3c647d08e01078e3b5c11582cd0c4e032410f85b514de0e1c28e8eed18b242641eb83b11fe602c431880731d3a02e47d587130c923ff416590110c76029c080890f0e663a2c0fe8a710582057c3008a79037a1f6a053c0a7213208e4627802f18b608dc6288097014a31641d88c530a123edc78c8fa11c020f1c76b822b059a189c064821f0b6a29bc1c3900907ae3fcc0588631210a2c6c0268e1713ba01cc05c8fab0e261924165863b1ffa404474e851d1dda041c07f82bb02ea06e44a0838a814f426411c8c4f005e316c11b8c51012e029462c83b118a614247db8f191f4238041e38ed704560b3431380c9043e16d4537838720120f5c7f980b10c62421458d804d1c2e277403980b91f561c4c32482cb0c763ff48088e9d0a3a3bb42278e8b03fa29c4160893b0c0229e48588583056e422c16d877d02ea1e0c129407398a600bc2848fb71e323e8470083c718b63b5c11582cd0c4e313c11b80c9043e16d45378387201208e46288241007208fc04b80a518b20f5c7f980b10c620ec484c804d1c2e421437d851d1dda17b42d090330f4e18d431d8073213208e4627802f18b608dc6288241047e025c0528c590762314c2848fb71e323e8470083c71dae08ac16686270192087c2da8a6f070e40241eb8ff3016218c484285ed206618d431d804d1c2e2c6c4ee810701fe05d438a80b913161c4c2b14073814e04044878e8b00263eac38986491ffa262c8088a792162160c15b908b129209c40398a0e814f426411c8c4f005e316c11b8c51014a31641d88c530a123edc78c8fa11c020f1c76b822b059a189c064821f0b6a29bc1c3900907ae3fcc0588631210a18d431d851d1dda1994252844f0e2a3a2c009898b0a261c4c53c8a7121620b0410a8582809b31646298c5b1636313c04b86fb00aa00bc159823718a208e409c85ff014e316c120823f167a313c11b8c51012e314c4ee85ed009a10a448c891b05d5029e0c58bed03261b0c4b986d503ce085a052cc5303ba1bec58d89dd18062f2c10181eb0c3a171c17d85c50d361d7451e894d0fda04b440f8ad10a8a30a4336409798aa31641eb404d967a1cbc6298c5b056615cc62786fb164a06c411f8241047204e42f685ff067610a42e285c71762059449c804d012e03ac3f3812c80733e840178fb71e32313c62d82371c020f1c76b80c9043e16d453782a30a823eac389864918a6142411582cd0c4e0e1c3788c4b2012314428e8eed0472316484c80a52172029c30d8e8b059229c4160893b05be00e437140a798b231541eb4039980600e2052cfa1005e3edc78c8c4f18b608dc70083c71dae032410f85b514de0a8c2a08fab0e261924629850904560b3431383870de24024628851d1dda312c053861b1d16)) (q (ReplayFast.packedGroup 6 0x134c140408998aa1464317815100aa04243158f191c023b5c627810118b608dc07685ff0df625444f78b15047e00bc62c80b91dda0ec48428bed0a3a3fcc84c8fb701ba27bc11c851b047e09042ff8587189e3154044888103ae0c042d482f9129609340e886d50152194c1b440dda0661ca431a8e170c7602f417b8405081617ec16284fb09a242c453c898b10323ff42418a7102460482035ce0101ba01ac3948e1682471d4438c40ed98aa297c02a8109189e254462a86fb090e213c3f487ef17da08e42918b15076e241c1778651041228642ed405598aa297c0a88f191c020f1c76b80c9189e31540808c5b189a08dc10f85b51d16092c77085411dda2fb437d810918b200bc02a85ff180603b439983b713de02e40a38239048208fc36c829712e6385c16381b9024642e402681b105fe0c142f482e912720a3c405821b036a05a4104412398b6313411b8c4f1e323b5c7008e8b04963b842a081090a3a29c47d68e17047e08e462c8ff3078e032410f85b5025600ec1c88eed18aa146437d802f02463c64538802f18b2316c05c908521323804044811f1d3a0dfc0b0831c82471cdc05e82f7080a102c26987c70246202c362835308b903b662a8c4f00aa316c62c8c4d005e08dc5f686fb162a27bc59a8239048208fc0b590b9009a06c417f830505f216a418086bb0d9611c407681531542076a0b5cc550a323fcc0a88f191c020f1c76b80c9189e316c6268237043e16d4745824b02563b842a0803b07223bb46018c590bfe00bc2c38401094a051c317823f07624214084851d213202f41de82f720661ca426986351c2e3edc31d85130bf629c416284830f3105a63628352828f3c640848c4f0a3a3b5c7f98c5518b631640178e010a161bfc08f8fad0e520964538411f89a60a3c174834480ab313c62a810118b62fb408486fb0472015448c87ff0db226540c785c5052e24e43e2818d0f8e17a414788390002224436083b70411015662d8151047e09047f98f191c020f1c76b80c9189e31540808c4d046e087c2da8e8b049604ac770854100760e4477681090a3a1bec0178587162a0edc3fc8b350ff60bbc2b28303013a13142ba87390d76047c70b851314e23eb437f805518b6316401783e102aa18a202ac05502be42e202aca711f5a315458a8c590762146437d8ff3213200bc38a814720223ff40b48c5b047e090462c802f14e23eb402a837f1d3a0d1419f416989ae40cc7d187cf04ea42120afc1b10eb105562698b1c828f315428c862f17da25040fc82df206618ec0a385fb058a13ec26890b114f242142b58a5716ca095452d40559c0200cc5228a7109ae2bac7d180550519037662d8c59005e380401180630113161c06e8155051e173404484b282ab037411f830682a31a0462a414f82a205520a4c1b10af21d620a3c1b1062504ee62a8c4f0df6075c2154135989e1bec4838951025a06740c2855e8213314462d82368203037c39889ef0e6d030684c8c59210a0ec406040ed95322a7c51540eb838619ca063cc4d104225447168e2b094a1f543e986eb04f902e609d829c814f0b9c38f8216814b1c9c03140998f7205a2026c337077100e611c820d136a0682017cc5b046e00bc627842d18a100be627804d18a600bc626895102e100be11c8c4f005e316c11b8c510072013436c80c712e6385c62989dd12323e847db8f191c020f1c76b80c9043e16d4284822b059a189c053909918b2013411c8c4f005e316c11b8c5100721b64063908512e6385c4b18975103a314c4ee89190a123edc78c8fa11c020f1c76b822b059a189c064821f0b6a29bc1c3851d1dda08fc1208a15017200e40178c5b046e314450a804d189e1b6414b896312ea2fb462989dd047222143e286e10e9228ec04c86fb0ab2063a04cc239189e00bc62d8237048208fc01c804d18a21b6406380992172426462c908512e6385c3ff8733103a24641198c530a123edc78c8fa11c020f1c76b822b059a189c064821f0b6a29bc1c3851d1dda31547fa83b50bf202c44af82f30b9201ac0f18713166a02943f08e8b1542144c80f8a7105820c7205cc06303c63eac38985ef01721bec28c890f03fa29c4160831d21720d3c2b981b10ad217a4139859d004224e415082f90ba2063c0b285ff18022fec311837d046a2de426140b998b20f5c62a40a7a0662c6c1db808f017203b485c8573036203ac37d83650bd617a45d48939014d03ae62c83d718a9031e4b189750ffe2fb462989dd123210e45e58bff17f20df43a484c310de2da42c640a790161e0412640a5834a2464629895117a6243c3f783a100ba12c412d82f918aa17fc4c783b506aa0fb430784490536115a04cc5ed18b1025e17c847c809b314c0268c4d014a313c0268c4d12a2314c35280f10072316c11b8c510dea025c11c8c4f009a31344a88c5b046e314425f85ff077a02f462c40979636095c1bb80970efe1a346058c090f920262052c31704ad0266611837c812f013401c8c5b046e314462783b702d629b401c8c5b046e314438380ff18a601346268bd3189e25443528b1b166a0edc0b581c9042101ce7fe90110e2a25042f2405394f21f6a026cc53005e00e43f88c5313ba00e462d823718a2313c11c81090dea1c1c04c8b25158210843e587c9014a314c6278c5b046e00e404c8c511236) (ReplayFast.packedGroup 6 0x402428e86fb1fe6426411c8237048208fc0f1851b08563bb401d81750bfe0e442e6862d07820ef417b903310da18d470b863b003e07a45388fad0bc61bfc0f08715015242e200fd09918b20ec48428e01078e032403182b50b6a04ac01d83910c5a18d431d802f0172134c0908fb70a1629c42418072802338041e38ed701923a2c12582b518b2316c01190090212313c62a86fb1fe64264017802514d6299c5348011099e3c6409585b5003e08dc03b8315089a014a00fcc4d0572090430984970142069484283b10b0e02f42fa801f0b7616e401c8239002640cc02390b9006600ec1748391051e1f3c269850a8023316c62a802514d2299c5358c59189e0424008883f043608dc147844d062a014a008cc55004600bc62d802514ce29a412a8109189e10b45f68a6b189a316430986fb0b0e02f413585bb0472090411f85f5002242e40d8875905fe008417082f909de0a3c06a8a5d10ce086c02081b504e624e40968b0b0d8a00ac291880111221214520849e802300bc62c8c5b18aa042462786fb00463134012861314d60224120823914d6184c2dd8a6714d209545f689ef01be0eec08f8ae7051e248c10d8011025a28ac5178801034605642e0863709b502268198ff31c020f1c76b80c91d16092c15a842d1e3216d4095801300760e4411f82410b7602f42c383b1210a299c534825517da402484c80890482004c11c8c4d0b0e0ba4277828f1246219c10d84d3008224e4096850b1616148c0c788010f9e1df40ba849f1659022620681551f6e142c06087cf1f4619944ca826080ef0a3c10d88ac80d7315458a8a5d056223ba029c4f109c6027435540259c020f1c76b80c91d16092c15a8c4d18b2316c01186132012313c7f98c55213200bc01284cf0572069478c8497048204ac2da806b0bfe300c84283b10b0e08fc00f80bd0b7210040099033078242e401d80d5067e0e441ff82730a161f3c1508b3f00a61dca035ce01078e3b5c0648e8b04960ad40118c4f004a133c78c85b50256316c62a802f162a402437d81091fe6426462c87f90ff6011c4cf823f1642313c62a8c5b162a1bec17785a305723164309810900d61f1406d80d505ee1c742e684e280a7166c1d28218808f313415c82410c26125c0d290850762161c11f840d0b72007c85c90330472004c01d839102aa142c3e7877300660a8404a4033989a1dcc10e804706150096011802f18b627bc62a8b151c020f1c76b80c91d16092c15a8c4d20120424627851d1fe6426462c8e9d085a00cc78c812b0b6a00942ff8c03210a0ec405e80b907820ef40098237051e40cc436803b1dda134c70b83911f6e142c0dc89270c6229c431a8fad06fe18ec32481ef1316014a012ce01078e3b5c0648e8b04960ad40848023005e316c627842d1e3216d40958e9d00662fb44f78c55162a3134804851d0df63fcc84c87f90b461fec1778239002608dc120823f00763bb404e839100ee09d44cf80c30caa3e8c22e84c50eda3eac0358939129a255c01283c1077a248417b892301aa40cc43682771852086c26985e91c2e07cc05f88111f6e15b438a86ed1f7e228c7ff8643042e07e436e812e804b313c62a8109004600bc62d8b150df6168c1778ff31dae14744f78e9d085a3c643fd8013048208fc11b8eed013a01dc06187f9133e11740358957129a38041e380c91d16092c15a85b504ea3e8c7d585e30eda08e432a812b00760e440198c4d201242640638939189a316462d8613005e039c24680df110206bc3e087c7148209cc1fb8025057a0454231808d082e02241ed40c7a06621b414382771c2e30a40f981b90c8e19247fe9011017e07e40a490b8817f3164309866502ea141c103846b149a0c6c36340898b022cca03bcc4d18b2316c309802f0b0e10340af90b900ee0ef462c83bb01ce123406f888112462904012808c80ef31641d890851c020f1c0648e8b04960ad42da812b00760e440198c4d20124264819886d1c2e06e45388fad0bc61bfc03b86310f2501de70b8c59076242147458c4d201242640178e0103c217ec39e8773058a25fc0a084fb051a134413f878480d72c5462786fb090e0fa441482d680ab121c28287e908b9008e62a8a5f18b6316462a810900aa313c4a886fb005e08e4120823f0a36008c85c857105fe14fc0eb8301162a16a417c83050cde1cd2011cff302a23c6470083c71dae03240358023056a16d40958c5b03c600ec1c882371dda315462786fb021201544a882390a3608fc62c862b076242142a5882102022fb428c851d21322c544f78089060617fc5fd8613017a0bdc202840b077a40cc39481f71c2e30a409181e9017e3a2462c802f1c023a740f48a711f5a10541bf828d00ee031a05fca711ffa3eb437f80be8153262c0758a7906fe149a044c95109761aec0a988290fd2176c22e406b98aa297c0178c5918b6315408480550c5603b42ff80b91c020f1c76b80c9189e054411b821f04563c642da82d10a96254437d8ff30472090411f851b162a01ac0f1803b0722022485c81b101ee0bfc18281d705f2109a044c02f18b2316c62a810900aa18ac07685ff0172054478c8e01078e3b5c0648c4f020208dc10f85b51dda161c28e8ff30112142c37f84d3023e3eb4147872914e20ba470b81211296073c1ff408998b608fc120802f0112)))) (q (q (ReplayFast.packedGroup 6 0x5066288c5316222794626827b089e1d5c210404b98a6142401f8fa11d3a314428e8eed00160b34744825f189a152c228856f0e8216d42df8c5b210a40cc8048ed70d9a294c2d98c5921320ec43a38ff30c9a030431a863b0282404430b898b14f2036c16284fb0e8a42b437489490426012a0a0cc510a3a3bb474e8e8904be31342a584511dae1b345298c530a1227947d089ab0f2a3edc17e813501e21a941918c4d120e09bc6268c5313ca1bec08f804b0d4a2544191845d0d6222745be413f98b6172c3c4413984c6313209ac9630795032e74e862508a2032c70b410f821e1a9c70b412f8a6a1c7c5014125876e241c22e899b063d048e62a874718b1007e4d5801f014904863578e16823f314c4f28b1b0551045e16c8c4a800f258c003410f8c4a3a746268e890a96232c4314109818a1d2c25e8c4a81c303143a5873f1895036607089af1c2d0076744825f189a142c3268a53003a005c06c86cc820b203416e4101901a0cea026cff3011a404402640fd93de30a459d80fc81f32dd404640ed85161d92072c0e10b49037e58a8a5f04ed03763b585b0809b3fcc02640cd8e2a185c80e901f0efa404456a8783099a26aa05fc23f110102de31d898b14f2031c06a84fb058902961a181ec81470f0418840a18142281405f409f98aa1bec5e9832d0be61842032c23f04820a02026c065020e013201cc79d0f52031c01c823c81331aec5a886c6811b3edc0f2406ba10a0102032cff318aa252404f804d9f6e0332023c7e7087d01063ce87a9018e0b1401cc4fb01aa037c1d890970dd100be3b680ec803f007400b825c802304b44d7400d98b600346288236801b316462d86130f12316462d8613011a0034017804d189a315458a8c4f0ce61bec0e280470071003e85680dc801b003462c83d6801b00446258c5b18aa003439483bd014600440068c4b18aa313c0078c5912a21c3c37d8c5b12e6041458a8a5f01f20e8a007c011001a3154625872918b60ef40088c4b005e316462d8c55001a1ca4626808d0e5e312c59c8493066a1c3c120823f051e248c13480410c05003662a8c4f0df600446258c5b18b2184c0518b15001a254446380470baa03e41de88a4801b00446258c55162a028c62d800d077a29ac452400d80d6313c0178c59011a0044625842d1e3238041e387bf1c2a02942b78ed702560ad42da8e8b058e007c01d8c4d0146402462a86fb0a3a0ec48428ff3072a426424980bd08c2120411c85ff1dda06bc020830b001e29c4064864d018202dc0d78c55162a316418c8c5b0c2600446258973005e12240728411001a0f7436280650cee15545738098816f40cc31a863b018e0b1427d80d514f2262c38a86170efa1cf4808813d0c9e02da07cc0bd04722ab205bc9ab1d3a02da073c63b1032039a035c011103a028c035862b18a9028e008872f189501ae0088c4b18aa03e458a806b14d62292035cc59011a0c6462d86130022312c4b98c55189e030c37d8c030066177410486190d7a1a4c40180a300d61fcc2438767167a238a035cc55042e269403540f998b2023418c8c5b0c2631541de84890ce202f4123809d09c614a207bc3af027103d61e082e0811b31643a380111896313c62c8c5b0c2625cc62a86fb01ea316c62c80111896313c62a86fb0c2600bc1de83bb0cb6173c1478239048208fc2ff80e5167a025404640f5967a1cbc2ee818b13de2c5458288d508d215741f98a670b761b544ca861904721d9c2e3408d98961b0c4b9839d0e062fb4397818b13de013c234808d0a720c6c26d87ff093a1f1c44681ff0556216a076c71501cf031c4c582c514f2035427d40b7816e069c7d6828c81c31894265866681bf42cc3d740dda166131a06dd0b107bd035685887ae81933eb42f140c7a17217ea060c3870c6102fe2f3863081730e4431840a9870e18ba050c5e70c5d025622c82c2811b0604625408982f6315202ec05d189d021e0cf8c4a801f0c94090400d801e0032004cc29001101de5e880f480e716d4095828880db0af405d400997d60022031c9ef189e1d0c377872107d500460088c590e8d016e1c78e1680ab4264846909d21660adc2c14039848208fc01c4047989e254458a86fb14d6299c53485bb0472015201cc2050c3e2c72019cc551806299c2f8402597da09540bf40238c96134c140401f9dae3804745824b1dc231340708c4e8023315462786fb0212316c62c861300222c544a88239003e29ac5338a690b76015200fce01078e3b5c0648c4f18b604240118c5918aa1bec00889510c56007c2678237043e08ac78c85b505a208e428d823f0482184c15c849707f60ec4842802f13de2c548048ff3213200cc2ff85cd07820ef417b81b701aa40cc43681c10ea20a4485c810f004a021c2c382a1039e188c092813e804b3a2412581e300760e440128fb70a1603043e78fa302ea1f441cd403398aa313c37d89510472146c4f78b150ff203e42d182ef090e10ac2e387e90d3e20a408b814f02a60dcc3bf874b08ba074c3e88001032e16f408783d5051d009662c85af092a0c640a1833900da016a00fcc5b18b231540848c4f0022184c483801f14d6299c53485bb026a033a00fce01078e3b5c0648063056a0424011802f18b6313c2168f190b6a04ac00881d718b2315431583b1210a25444f78b150c26) (q (ReplayFast.packedGroup 6 0x1b3406689ab1316404416f863b00fa421453c80db047a13ec3a290ad0dd2252421a847b0c020774380858e816702cc53840ab934e2f2c54d80e680fb314c087405f98b2184c02a8c5118a6048462a8b11007e208402f83f30b7608e45f6814101c5017e0908c53007e208400c8c5504922794628805503620a7c588836b01a617a411c858517da05040718b3b17f60efc4478a2300bd015609b8c590c263c6401f8c51189a04847f98c55003201541f985bb04721e8c08f405598a631345e98139104227946288b1120660dac2e98e1700aa3edc49e8a250b0a28a41ba8b3b05fa04d4359822d11221a740cc8897113a09bc2ac876e80ab31641d8909918a214746268e8904be05dc7768ed70d9a294c7d0854b1d3a232c5228a71014a16943a085b50eda4024808879100160b342df80b913160b7c31d8c5317a604e4196909920123e8462981751292144402a86450c020b041f3817d0b3e01f4055413798a60064090812318a9044662989e518aa2c441108479179604dc088895c811f04fc04787f0827f0bb43a74123966a276c5888a5f160d048662c8746812f00fc74e80568033006462d82368033316c6298019012e313414f872b18aa043c0d581af00a70bdc029410f98aa31645e58c4d162227944d38a9b01ce0fcc13a405398b6316405e8481062a014a073cc5b0c2602f427684f303b1036662889730d5a00b204bc097065a314a060c62503c5025e62d823718a600644f28c51018604fc6298bd918aa300c58889a702f1023e14f81b10bd21b62042cb110aed015e78c85b51dae015a023c9730f65006600c8c5b046d006662981231f4240cc01f8e9d18a23bb428e800b008e27946168f19059a0064399808514be14640a781210b4a1d0443185b514a616fc62c90990095021600c893f007e1ccc0238bed1f423a74628851d1dda002c6168f19059a314c4f28123210a40cc8048c5921321d1c76b8ff30516087c2da85bf010a0cb462940859d16097c22886cd14a61db405c86350c76031c16284fb01aa29e44c58617202202945388a451196385c049802f811e004200cc03f1d3a31447768047185a3c646148c2318a62794091802f14be04842d287410b6a316484c80c11f4200fc74e851d00160b342df8c5313ca297c0908519162240cc3a38ed70d9a294c06c8e8b0292012c7578eb10032050c454808504621be4222809681b3314c4f28b1104f6113c3ab842081833e8401f8e9d0a3a002c16685bf18a6146452f9033189a3a24087854b0292294c025c3b1210a1d1c76b8ff3148a1db45388797014a18d4073402f98a614247d0803f1d3a314428e8eed0016011c6168f19059a316c6148c2313ca048c8429033201205447f98c5921320ec476b828b043e16d42df802f00963e8474e800b059a16fc81981d7089e05d41bc86350c76031c16284fb01aa29e44c587150eda294c0aa86cc80973a2c0a98831106e2e5c09680d903c616cc3b680c10c6a18ec06382c509f6035453c898b0e2a407480f81750cca2b543ad804b013a081c7db41539d163e8478c909918b20ec476b802f1d3a002c16685bf18b6184c5f68c530a12054c62c83b118b642647d08973151e084c1bc86350c76031c16284fb01aa29e44c587150eda004a0a9ce170c4a232c36681170b661db406086350c76031c16284fb01aa29e44c58715019a054c50187771f6d05560d98624805f3a7400582cd0b7e313474481d704be05d40bb83790d9a18d4529863b005d025e2d48097100d01be39c878313422c5c03783f30a19054e1098b2d02e905463a38c58829f3a740a4832d1d15052645d88ca8243048431241438ee210bc39c41179e32294c76b86cc81c3280c46c8332809704b47f9825f18a6279428e8b11210a3e848198e9d0aea012c32689a11336030439c82090c6a11442ee86cd1c2e294c4658795148a03344d58a71131640441f384d900d5011e6288c5302462c444f28c2d17422ec45cc8c231852316c023829f036215cc070804717622e846168c5313ca31440918b11210a00fc0a0844f022e10843ab827a822f3e8401f8e9d18a21474776800b1e320b3476b828b043e16d42df900903ae314c2848c5b206605d462c909907621d1c7f983790c6a18ec08b82ed069a0d1c14741179f6e02c438a898b14f2036c16284fb0e8a42b43748949202226ac3ca8a5301161b32070c143022e297c0708b3518b216542f482390db2110c21086f912360b8c6048146822f050c7db8fa11e323a2c12f803f18a63144065856f0e8216d45378e9d0a3a3bb400582cd0a12189c842903320123b5c3668a530f2a1de4060863502921ffc49f8c5921321d1c31d8ff31356404430b898b14f2036c16284fb0e8a42b437489490426045c141414998a614242b989e5210a40cc62c909907621d1c31d8ff31356404430b898b14f2036c16284fb0e8a42b4374894902ea19943ad840c828f1d1c55a826d075a0be451e8a3b032a09320a1cc5b18b20bb41a68347051d05063ff88970f66045e1e28297022d022e08686248097314c434850c808f316c6168f19175230a46118b9917622e8462989e518a2048c588803f189a012c52f80e104f631640a0810702160a9448c871f0f6604a4023857b0bd214d436081c50ab60a3c11c80010412056c386890d0a6217fc25b808b0a01) (ReplayFast.packedGroup 6 0x14202dc661111e226442488450ba2246c48e83f50cbd00ae4f2802b18aa1caa028c38518b500ae373801900563164054402b80ba00ac5348a6715de314462d80190196151c5d480ce8057314402e8c5b1622006401f802b0d862cf44b98bed009e14e45d8847713120624016831b13fe316408082310df20e3400080f7051e184c286829511b205cc0288444805731440158c5913ae2c441b18c5b00c23134628802b00ba2ea44eb80190ae2016c01f8c5118b2165459a8bb117da30a4588836318b60a7c0d8808f028208e42f486f908421a5c48d8c09028d018604787570841016e0788124805700ac3a38c588057312c588836318b600642b88c590c2600ac62c83b121323fcc8048fb70a123c6401f8e170c4a132c28b86271dda316c628851d01823a7407287410b6a142c05c8ed700ba2ea45cc8bb12066152c0eb805b007e314462c8b1100ba2e645d88bed189600640a0823903ae15c413a86a5027606ec2ff80550462100426e808280b73a244658a4514e20234808879100c2262c28882df0c7e036c16284fb001e1ba48428c03134e19d432c87f50aa62e0402d88d1039a0e7a015cc4d028a282414f804903620b6413981630cd20af412082ff0eb2027417c82e906be0bc41ae84f509de139428682051212162c098822309ba047425780fb010600ac038822680bb316c11b801918b602ac52f805d014629a45338c51007e032c36780d3015e312a054cc5b014619cc0e2848080c32524196817480bb00fc62880ab14d2299c62d801901961b3c069805d1fe61d1c62c405d807e006462d80ab0212032c2a585091e32314452f8ed71f6e40241f990331c2e0174572803f18b6314470b80c1189614247db8a5f1dae40245348a6707e63c6400c90330a961b3c2a3812d04de08bc40081d718b20ec430985bb04821dec17f80a905c20a7c02481b1051e17a4030890880bb03045f681d718b20ec430985bb047208fc12087a30ef60bfc05482e1009206c402e81ad12120c5c06640d3820a2fb423b40cd8d8a13da065c571189a051450481b104821d6404e84ef055e3162055c0ab18b617e407b8c5881533a7474488cb01ca18943a085b50bfa1c5449384cb0a2e00ec054898b05be426431d8c510a3a3bb45228a71137a26ac80889490a22036c11e84fb0196003a057cc590c9603aa055c23902462c4458384990ba6312c57f80d318a2316c00c857118b2184c0558c59007e2c446288b071676161400c824917da20840578d1900b62fec02a83bf125a0a52057c03f10422fb400c80af17f601541df837b052902be588813a815731340a28a09053e01240d887bb17da09cc0b281630cd2090415e82ff0eb2027405782e906be13bc14789090b16137408a88b10ec6104c4d880aa81971ba415f908481570c6c1ea405b807e3144588813a80ab316c2ff80bd07820a3a00cc01918b608da00cc019085a314201ccc530d0e09b200ccc5b046e316c02a812118aa02ac5348a6704aa0fcc01c8c5313ca006402d908500d231645f7861306320ecc294405b807e00640908f19026e015401c80ab18aa29a45338fa120123fcc6298ed700b6006402a80ab01963a2c81981211fe604dc8048fa11e3200fc74e8c510a3a3bb400582cd1dae0a2c10f85b50b7e097c39984510d9a294c3b680b90c6a24fc3ff805518aa29a4533825507e6314c00c8bed0e9a2f145e78c592132184c31d85cf018e17fc11e84fb01aa29e44c58715203e0ccc53a80fd12ea2654089405b9d3a314428e8eed00160b34145821f0b6a16fc12a89e520662fb43a68bc5179e316484c861307620c6406683790c6a18ec063823d09f6035453c898b0e2a1db452986cd00b61892066c1751406038435d88d912ea222a065c32b18a502ce7f9876d0f2a3fcc62a87150c2e1f740ba40ab8032314c0908c5513ca0dac01c8a250b0a2cec6288c53162227945a081dd0df61d8c3af88730d66123c3ec8bc505f2266c38b826f049900e6629805518a21474776813720123c640908ff318aa006401f8e9d06562fb4745825f019616943a085b5016202cc5338a69004a421476b8fa11d3a002c1668fb718a6142431380b9206618d45f6832b1d16097c06589e50d9a294c3ca89ab20221e444c58039129210d480e901f0efa1cf43008ad5027a0b0453880ab148902ce0908ff3026e402478c803f1d3a314428e8eed18a601545f6801906563a2c12f80cb0b4a1d042da80b113ca31545888b410ba6044470b90851f423c6400582cd1f6e314c2848627017240cc31a832b1d16232c08b8795135640443c8898b0072252421a877d0e7a180409e82c114e23b5c52240ab9196385c4b987e280bf2fb4071805d8282210402e4055826e316484c8fa11e3200fc74e8c510a3a3bb400582cd00aa06c404b85bf053e4024629812118aa2c447f980192066279402f8e8b019a0fcc5338a69047e09040098ed70eda02e41d881271f6e142408487950bd226ac808879113160b7c31d80ab210a29e406d823d09f61d1485686e9129210d480e901f0efa1cf43008ad5027a0b043f180b2819b017c7458c5313ca426462c8fa11e3200fc74e8c510a3a3bb400582cd00aa06c404b85bf053e04dc804812118aa2c447f9801920660dac2e983b1027e385c76b80131f6e02c431288cb0a12161459d87950172))) (q (q (ReplayFast.packedGroup 6 0x3b41458c59076242648048c5500221ccc3b88175002a42147f9800f1e3240cc10f85b504f200ec1bc86350c76031c16284fb01aa29e44c587150eda3e8c4f28bed012600ba00fcc5b046d004662a80110e520052008c03f1d3a001c745851d1e32316c0088a531dae097c22886cd1dda08da008d009007e3a740038e8b04be11442d28c55002a177400c8145210a313428e8ff3001e3c6462d903318b20ec476b82b5025616d401d8011072a008c70a88cb00363bb45228a710192193405c8635213218ec06382c509f6035453c898b0c2e40440528fa313ca26bc5f6809304c1004674e825f08a2169478c812b056a16d401d89731fe63154819850b13de2fb404980b9213218d431d80c7058a13ec06a8a7913161c5480e901f15aa1f8c07780108037316c11b4017810a315200ac03f1c2e189428e8f1918b63b5c00a8a530d9a3bb411b4015807e3a7470b80e50c4a3c6400c8c5b000e312c76b812b056a16d401d8c55002e297c28c800f00123a2c4659085189a14747f982371dda31641d8801f1f6e142c4f78b35213200540468a71148a3abc758801b0e661dc445488af11060c0458a86fb03ee1cdc4d585a318461d5c3ca8bfb08460df47d14017807e385c3128e9d01ca006462d800718963b5c78c82b5028a313462c802300e60ec42da90091d16232c842851d1fe6003c81982371dda045c28580b90c6a426431d80c7058a13ec06a8a7913161c5430b877d0e7a404409e80f8800f003c0108c55002e312c003803f0032316418c8c5b0c262f343fa8c030bba009c29a8065043620fc237887e804f2f344b9882117da236452d88fd0701008662d8021046d0056819879710320052010c017004231543948c4a804300fc0078c55002e312c62c83b118b6426478c8e9d1c2a039410f85b50996189428b8eed210a001c28e8ff32066402418c86131dae1b34529803b00420de431a863b018e0b1427d80d514f2262c38a876d1f4627943ef8bed01260042010c821203a407c0978ad5159e2fb446c87ad0789005e00b862b18a9005e00b8c5b046d005e01f8e9d0a3a3bb40058c55002e297c28c8019000e003c2a58f192066316476b828b043e16d413c801f1d12097c0a4817701ba00ec84c804b1f462794588827b013e1d5c210401f98b6028c00f4017807e001c28e8f1918b6006400b8a5300423bb411b40218a963a74010401798b608dc62c8017001e018a010cc5b0146007c76b8e890a861b3200bceed2132316c62c8613000e00fc00789ef03ae40240628019072a20842a5851d1fe6315478c90331d3a42141d880a3003e3b5c744828b04be087c0bb85170b6a00ec00b83790c6a18ec06382c509f6035453c898b0e2a19343b680c91f4629c452288cb1c2e0f440788010802f0c6424a812f141e236400b401f89a60a3a00bc045072601640998081023616aa003c00718b608da00ac635016d001e01f8eed0a3a007c62a8015007e297c59a89ef17da075c0038fa313ae0cb43ab84210e15001e62c8c55002a14647f98f19007e3a7428e8eed0016208400e85a5043e16d413c82891f6e17f43cb90990f2a315452f8519001e00fc5f681d713de208481983b1000e20644c582df0c76031c16284fb01aa29e484284ab16ba2d9438f83010b4e1bcc37c846f014e26dc1ec40078012075c62a80771fe626ac7e6828518aa297c59a800900ee254406f8b150df61d5c00b8899000d005601f8eed0a3a007c8048f19007e3a7428e8eed0016003c410801d0b4a087c2da82790512426462c8fb71fe640cc2fe801501723e8c01080632109008631a9009007e075c62a83b10c76031c16284fb01aa29e44c58715065a05d200ac5150512316480490991f6e3fcc2fe80b9206600fc00781d71f6e1e5400a898b05be0ec431d80c7058a13ec06a8a7900c6421200fc821003a3c645298ed70d9900765f6808a802b40247f98c550e2a185c00a8a0e802f31547e58fcd1496293c2ac84870b461fbc2a28574801f1cac007801901523162007cc5b001e314411b400f98b6315400b800f007e26b46268241003206c42bc823f0eb2008417f8bed00920c9c45e829f0bd201fc59a82e909de139427a8c59121208ec30986c5004e23643148083111a26dc4bd4017807e075c62a807718b63164007801900ba2fb44f78009166a006411c8237051e0a5436286290e922adc55a82850a61003e00c800f18b202a2007c00f0e8e3162007cc5b046e007400c8571189a06c402483271412058c62d803f17da0a7c0a28ff318aa3edc804802b1f4614548198c51012e0a2462c909907620174220828f0482004c2f482950eb2142c3ca86c5004e027405c877305e213d438a820b210a262c16f82310c7a29e406d82c509f6003c3748949202226ac00b819b0ae9007662d8237003200ac7d190332012314428e8f191dae00fc62a80511d12097c0bb8eed0d9a294c2a5882100b629c4026909918b20ec47f98fb70f2a007c74e828b056a16d4537801d20221e444c5807301720b7c31d909918aa144406d82c509f6003c374862b2109017619e80f480b72fb47448e9d148a0434465405198b608dc4f7803f18a220845f68c5900a203143a58c4b010e25cc36187031421014601f8019104201dc62d8bed0362012414f85e9047208fc12082ff00b61b1414a890905d2) (ReplayFast.packedGroup 6 0x1c1de8c5b000e034401f80010022314400f829f107217a411c882117da0014083810b046624643ff88a10d1619dc35483dd0032061c446854d0cd200f400786ef0dc9001601f801f053e316c00880011072001c11c8c5101a217a400d8c53002a007462a8837106204b45888e9d00ae3e8441080131f6e27bc00b900901661e542848ff31356404478c851d1dda002c13c8289124e1de405090850596008c7458291004212340028bed009e046433580d8800b385c46582ad057a3b5c120823f18b242641d880bd04d618ec2ff8025000a031c3b882c5148a13ec53880d50582090a012c0d1069e15cc4e085930ad1008e4108c5101fe08c448d86f902ea25048428c5921320ec405e8a790c7617fc1c680db0b8a0be4162816509f600c42b980d4804320dc62a8831025a2fb462583610d862cf4016825502e6057401b401d87ae316200ac0150036314c00088391042007c14f810e8037001c0688c5b0002090411f801118a2007c14f88390bd220845f68049110202540fa86630916312c361804f18b20c6c30982a7017a24d4334826b09c22364107400198b6001c1de8c59007e001c78c80111dda314428e80d113de008462d8ed70002008c62a8ff3004a42146298017201214247db8fa1003a078c3ca89ab20223a7414587250b6a02c43c8800b059a189c53780a1059600cc5f6801b004e385c015802f091a2c4411c8613017a00d42ff800480572fb474e877109361aec5748b3b111e229c0154035846606240c886c507ba0b52002d0091fe6315462981750e46085c4a08e8b000a01ac46582db0c020b045388a45027a290453d40278d86284200dc033000e00fc0088c5113de00846298001004600bc62a8e9d0a3a3bb40058f191f420b347db85090c4e316c76b828b0e4a16d45378ff3016200740f187950142009484289ab002e40248088791059608e408380ff02ea250403582db0c020b04538801b18aa2c446288bed009e1ab418d85cb096e009c2eb401b9c2e316411880ff020e31540108c531622316c76b8241047e08e400380d113de00447768c51007e2fb474e8613017a17fc00d80271d16175c465830f0cf500ce003803f0022314406889ef0042314c0008023005e123456d8c5b048208fc00f81b10f760d3c2b9856904e60af44e0859318b100be5f68c4b01261b0c0c58539167a062432f815702e605744068af3006d005e2ca86d918b2019c00b4025804631540108c531622000400389ef007e2fb411089a71806009401f802318aa00846298b11180608e40088c51003e0a7c0d8805f00f9009603484a315d22bc40b7898280470f5c62c400180020f5c62c400198b23edc0108fa118b600fc0088c5112e6385c31281e30f2a3a7428e8eed00163c641668c530a12189c76b828b0e4a16d4537877918aa028400380d113de25d44b1801f052e1eec11f844b0002312c2468023210a3fcc4d58239053e17a40d78b11004a4024808879105962fb4309831500aa175c013806f00562ba4578800701a227bc01f8bed0022314468c81590042314c11c8c5b003e0a5c3dd897318963154588829f0bd206bc4ba8963047e112c000848d0046015418a8f191dae385c7d08fb71dda147474e828b0e4a16d453785090c4a078c3ca877900160b3431380a11fe626ac84280250c26175c0138241015a0f741d8900920221e441658607048a1b542988973189625d484c863b018e0b1427d80d514f2250423d873d061204c4609811b094e1b1405a8a2a8057314c5f6874d06522f145e78e8b0a0e232c4a08a4500860102013cc551236119c37c882b15e22bcc53485c5176a1d340ce8a0b0fd5009662a8c5318a2165462c8a5f00aa0c8448c8c550df6026a011cc5518a62fb40618bcb00d208844d3859115d2308c5788c59041214341be8613065e2b4c4be4021802231440038c5b007e2fb411f82411102198c03a8c4a803f313400f832d003e00fc626882100421c7c5f681290d8a1ecc14b80471896316c6298007091a198c06b80be804331445ad401f803e001c62c80210046316c4f28561004a31541de8c4d17a604e458880bd047217fc3b74025800e08a43684023803e001c629856118b500866288b5a803f00fc5f68c4d1042001c62c8c5b003e0ef430989ef047208dc11f82410042314c0118c590c2612a2011cc550b9a17fc58880e280430ef4068888103ea198c24c8c4b12e61b0c32f84a102ce12da00fcc5b18a208da00dc3bd091a07d46298b110edd006636286c30ed2312a003c00718b608da003cc51085a001c62c8746802b1d1c62c401198b608da003cc5b000e314411b400798aa004460180c3000e005462a86fb08ba29fc54e80de802b315452f89f501e6267c5518640801f2d2412a40078032315400380110186003c62c8319002a006a007c03f0022003c62a85dd170625cc01981930fc5005662d8c590c26313414f81450042086c43384e909ea0f8c294400f98963164007803f0032001c0a28c4d18b6008c5f689ef0c26004406280c318aa300c024829f003e08e4010821b10ce06bc096816309d213d42f480e707c614a43cf831b061e101c201818302ca03cc04c86fb026200542e28035184630a414283d48043014c62d401593de3154074802480230054008872918a9004662d800700263b5c00f803f1d3a)) (q (ReplayFast.packedGroup 4 0x27423a400f80061adc2228bed1651002e0038c5918b60ef43098001000a203c24483d30632034400f86d10206116c2398229046e314412082a7053e00fc14b85e912e6346421280bb107206bc62582e50f860be405e826b00aa094426f882b17de1664290877510f2244436280591122082c24f807a800b316c62c800701a200041de86d10206116c239822918aa007c153856118a60a7c52f80050db202f413585ff0642002c41c82910022001c068800118b60ef4368810308e608a462a823718a2158462989e5003e1c3c2ee8b3904aa003c4cd834b0295004662582730c1a0042005c00118b6001c2b08c530da208a406883bd020611cc01f8c59000a1b6462a8a5f017a17fc1908241047e279400f800b0002316c003856118a61b4411480d1077a040c239803f18b2001436c8c5514be02f42ff8321046e31444f2801f0e1e177435b8b3900120d2c0a587110a7a266c16786188017312c1a58b0300160022008c52109cd002e17c814c801331643098319048208fc1478b0304a2137c5f78b28800b000462d800701a208dc62880090da208a462a8a5f077a040c23982410472158462989e5003e0a7c14b85e912c6346421281af0f860be42868abf154a2a9c2e48919007201545e28bcf052500060008c5b046e10b4628400198b6) (ReplayFast.packedGroup 3 0x189e00340008003106a08e44e1400398b600044b48c51046d0006003800118b60ef4368822918aa15846298489003e0a7c62c813f0632184c00283d3101e10441ee800b0cee00244108839106e20c409680bd0bfe264c001844509ce1dd40488029041613ac03c400998b600fc62c8613000e0ef400083190016034400f86d10206116c153800918b600fc62c8613000e0ef400084890632001420883dd001619dc40783d301a21b440818473045208dc11c856118a6003c05e85ff0022022410b400998960d2c036828f017a09ac00482510d8a166429082ad1221004662a8c5105321e8c415818305f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084008008000000080002000000004000024008000000818000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084008008000000080002000000004000024008000000818000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084008008000000080002000000004000024008000000818000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [51, 52, 59, 87, 98, 101, 122, 157, 175, 207, 219, 230, 235, 242] 0x4084008008000000080002000000004000024008000000818000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
