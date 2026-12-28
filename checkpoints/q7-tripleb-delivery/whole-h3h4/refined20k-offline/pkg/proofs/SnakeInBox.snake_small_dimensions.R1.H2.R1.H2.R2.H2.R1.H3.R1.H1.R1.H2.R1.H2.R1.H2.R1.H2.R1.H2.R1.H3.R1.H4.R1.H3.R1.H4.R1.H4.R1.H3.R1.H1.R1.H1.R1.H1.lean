import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c61cc35863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x17e2844f88f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12581a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23a473869)) (.fork (leaf 0x1722c454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2644a893) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434865) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1662ac51883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235469895)) (.fork (leaf 0x19a2744680d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc2a835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b22844c889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x15a29416825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x63e)) (leaf 0x118a2f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x1922a444809) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622b448831) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1161ab) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16e27c4b893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b897)) (.fork (leaf 0x12223c46889) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023c470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc33857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbe15c27847)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(finish h)⟩,(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x18628c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc48831) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762b45588b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x1822e45b899) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239452865)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2744688b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x1622b45288d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c6985b)) (.fork (leaf 0x13225c4a889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a232463889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11b806))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1a22c448889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x5d03a)) (.fork (leaf 0x17e2dc53837) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ba36c2e85b)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [45, 46, 109, 110] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be2844f81f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234466891)) (.fork (leaf 0x14622c41803) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc54831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e3346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2744a893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x14620c11803)) (.fork (leaf 0x1722dc5a899) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b23544a855)) (.fork (leaf 0x19e27c4888f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d459895) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xcd593242))) (.fork (.fork (leaf 0x109147) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1c22844e891) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x15623c45883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be36c6985b)) (.fork (leaf 0x16e27c4b817) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111b9) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c69857)) (.fork (leaf 0x14224446889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7)) (.fork (leaf 0x1722dc53837) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e29c4782f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd619431843) (leaf 0xba16c2a853)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x2b9)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4e891) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15224444809) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b454831) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61dc39863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1101d9)) (.fork (leaf 0x16e2644b893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xda1341680d)) (.fork (leaf 0x1f22e45b899) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43584d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c69857)) (.fork (leaf 0x11018f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc70881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc33857) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2c45782f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x17627c4d893) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x14e29451883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x19a2744888d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d439835) (leaf 0x120890))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1da2c45688d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1422741081d)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1d22a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a625449883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e434839) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023846f8a1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xea1cc32863)) (.fork (leaf 0x1fa2f45689d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1d436865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718a3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043e841) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1d22e454889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1aa2644a893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15e2444788b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d432855) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762cc4d83b) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x13623445883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x112a23)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1622b45582d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45a899) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c69857)) (.fork (leaf 0x16224447889) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0x123896))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1422744d88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ce38c51863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae35469893)) (.fork (leaf 0x112a23) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61d439863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x129822))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21dc39857) (leaf 0x122894))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2c45788f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1121a1) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e634c49853)) (.fork (leaf 0x19a2b44688b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d439835) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622b45282d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644b889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1622a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12e25449883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x7506a)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b859) (leaf 0x124898))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x116a2b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d45689d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639471863)) (.fork (leaf 0x13e25c4781f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233448851)) (.fork (leaf 0x14624c41803) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822c457831) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c437831) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2b45588b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235464859)) (.fork (leaf 0x16a2744c895) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12222408809)) (.fork (leaf 0x1722dc5a839) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a31461845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea35462895)) (.fork (leaf 0x15e27c4788b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d42a835) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1622bc558a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1762744d893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x720dc1a833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d2394628a5)) (.fork (leaf 0x1822844e821) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10d197) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1942682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0x16228448889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x5602c)) (.fork (leaf 0x17e2dc53897) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x17a2744a88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbe16c2b853)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bd)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde1a433847) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844f89d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0x15226444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c456831) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da344668c5)) (.fork (leaf 0xe618c29833) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x10f1ab) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x16e27c4c897) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45b839) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c53867)) (.fork (leaf 0x1171a5) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be3646b897)) (.fork (leaf 0x11318f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023f470881)) (.fork (leaf 0x16a2944a835) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba15426845)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39452865)) (.fork (leaf 0x16629451883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1111d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59833) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1cc32835) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1da2f45682d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22644a889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2ec5583b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a62cc49883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e2344678c9)) (.fork (leaf 0x102a03) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x202384688a1)) (.fork (leaf 0x14227c4b88f) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee1cc33863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4781f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x2022043f841) (leaf 0x12589a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622bc56891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22c454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c4c859)) (.fork (leaf 0x16a2644a893) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c62ac51883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235469855)) (.fork (leaf 0x19a2b44680d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10f1fb)) (.fork (leaf 0x1e62dc59833) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be3446784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x130830))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xea1941a825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635469853)) (.fork (leaf 0x11e23445883) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c456831) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2c4568ab) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1541a815)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3646b857)) (.fork (leaf 0x14224447889) (leaf 0x12a824))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20238460881)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2bc5582f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x106605262))) (.fork (.fork (leaf 0xce19431843) (leaf 0xee19c2b847)) (.fork (leaf 0x1822f45d89d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e639c71863)) (.fork (leaf 0x17e27c4781f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10ea1b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x19222424809)) (.fork (leaf 0x1822e45b839) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722d452835) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432835) (leaf 0x122814))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x10e1a1) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2744688b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768e9)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422644b889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0x10216d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15229c52889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x340580a012223846010) (leaf 0x12b826))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x72064)) (.fork (leaf 0x17e2dc4b837) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x20238440861)) (.fork (leaf 0x1822f45689d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca19422825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be27c4d897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234466891)) (.fork (leaf 0x18622c41803) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822c457891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762bc568ab) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722d459835) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432835) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227448821) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0x19623c45883) (leaf 0x12789e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d85b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1a224446889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x87)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422744a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bb)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea394718c5)) (.fork (leaf 0x1822844f89d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0x19224444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822c456891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61dc39833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x10d1ab) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1111d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc4c839) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x11218f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2d452895) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x20230440841)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x15629451883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10f1d3)) (.fork (leaf 0x19a2b44888d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1cc32855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1da2b45282d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1722644a889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1622a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a625c49883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xde1ac33863)) (.fork (leaf 0x17a2b44e83d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1b432845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce39471863)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233464851)) (.fork (leaf 0x12622c41803) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622bc56831) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239464869)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744a893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1b435863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2a4528a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3646a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1141fb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d432835) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2744d88b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xde19c17827)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1822844e891) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15623445883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2d4598a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae34c63857)) (.fork (leaf 0x1a224447889) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x85)) (.fork (leaf 0x1722dc53897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc39857) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x17a2744d895) (leaf 0x107607262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb215c2a853)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d2394718c5)) (.fork (leaf 0x14227c4e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b6354698c3)) (.fork (leaf 0x13224444809) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da374668cb)) (.fork (leaf 0xee1cc31833) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3945686d)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x10e195) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722dc54839) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b435865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d44a835) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2fc588af) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1762744d81b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x1141a1) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x15a2744888d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762dc598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d439855) (leaf 0x120810))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1da2f4588ad) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235c6a899)) (.fork (leaf 0x16625449883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x79072)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a859) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846f8d9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xda1ac32863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c457891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1322240c809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722d452895) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xea1942a835) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1622bc5582f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239462865)) (.fork (leaf 0x1c22844e821) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2444688b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2b45582d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b634c6585b)) (.fork (leaf 0x111197) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a228448889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee19c2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe619431843) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2ec5683d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bf)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x14227c4e821) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19226444809) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1181ed)) (.fork (leaf 0x1131ab) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3646b857)) (.fork (leaf 0x11518f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x2023e470881)) (.fork (leaf 0x1ea2d44a835) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45d8b5) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a432849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ca31452865)) (.fork (leaf 0x15629c51883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1141d3)) (.fork (leaf 0x15a2744680d) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d439865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1722844c889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xda19416825)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d22a452889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17e2844f897) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x2023c440871)) (.fork (leaf 0x1822fc5d8af) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1e457830706450d465b887fb038609221a6ca9316e50bbe5b6832305de2dca19fc12b0292073219cc8f311ea2e0a19acb71049603d43fd83318be230642f7432d93ae27141c9432396da1b0461486be833304b416b81cd033222aa18ec9d706060e42188c19903990c364728c4511c50c263f582e0860f052416b430195262dca17acb6d0d7e22bc0a682d685e7092c5b842f1983e0bbe32681bf110a212c4564247848e2dc2175c1f509f50ba632c8b7285cf0b8407a83930b92275c2f842e1938a17542f842df839a0b5c42f88ea85bb0ddc1b981ca85b72aa4555818383062dba16cc8e7188223aa16bc8f711e2073216ac3f309c61292168c97505a10b4e18d831d03710b464bb81cc859f139425242cd90aa29c452242cb922224540df42c7862e0c540dc42c186160c240dc42b5a022408210ac2151ce90ace10a8e728563085473842ad842a39ba0fec1fd1b190aa60fe8d8a854707f46c442a183fa361a14fc1fd1b0908261048d7e853b08246be429b841235ea14cc2091af10a5e1048d768417082c6b042958416357a149c20b1ab90a361058d5a8517082c6ac42818016354213ac22919f909c61148cfa84db08a467c4269845233da12fc21119b5086e10d8cca84b7086c664421d843a32f2115c21d19750836656822b041a327a129c22b1935093e5b5855684872da4163413d96d204f211dc3a3072108de5b786fb181e1be2119cb7310a629c4523422390a629c444142199d0e21b474442159cd20004735418183022dba107ccd300f23352105cd5503be355a104cd730ce235d20ffcd63178235920fecd8103ca360a05dc5d701762dc206ccd411a7e2ee468b40cb81b234aa005c00b1a7634ac06e800b044a08a469d80cb19da33f4687800b0452084469d80cb1a7a348c6928d171a1633ec1198cea81bb34045db8d02819734ac6718ba919c9002e11b80cb045233fc1128cf10446338410d8cd101ba07fc104820b041e07f4005901f203a3182005c00b18dd07f60fe8c7c841f0854643420b841e3252104c20b194907fe0ff8cb481bb086466140cb84520894108821b043a344c68a8d011a0633f46768cef19c633746658cbd01ba08341048c9d193e326464680cb1915037665680dd194d08de11482250422349c6948d170462343c67e8cef0467336c6698ba119a908c668b8d011762340a115c22b19120754645422b84123232114ccf303c233d2112c2110446337a108c225045208441068209195e32c46548c9d193e326464680c9191508a610e8cbe844b086c66642238446087410c8cc08447086c667421d996e000c65c421b998a075c663421983fe084465941ff841607fc651420b841e082c649420f842a083c6424215842a086480e901b18bd08660058c6c842b07f463d421183fe083465041ff841607fc648420b841e082c641420f841e084480d901918b908460058c6a841f07f463c420d83fe082464741ff841607fc640420b8416083480c901718b508360058c68841707f463b420983fe31fc104820b202a404c62b420b80163192104c1fd18e507fe0ff8209202e405462c42098016319a0ffcc7503fb2da4638400b96ca318a004c009180a002a0fcc0091806002a0fac0091802002a0f9c00917fe002a0f5c00917e6002a003c00917b6002a002c0051726001a0f2c0051722001a0f0c005171e001a001c005171a001a000c0011716000a0efc0011712000a0ebc001170e000a0eac001170a000a0e6cb6b16ce2dfa0e5cb6916ca2df20dfcb6716d62dea0dccb6516d22de20dbc00b16b600220d8cb55001506b65a7800a83532d2400541a793f6002a0d2c9f7001506864408006833f21fc003419d90fa001a0ccc879000d065e43b800682f321d4003417590e6001a0b9c871000d058e437800682c320e4001415f906e000a0adc8350005055e419800282ab20a40054153904a002a0a8c685000d053e3418006829b1a04003414b8cfe001a0a4c67d000d051e33d8006828b19e400341438cee001a09fc675000d04ee33980068273190c00141378c82000a099c63f000504be2e18006825b1704003412b8b7e001a093c5bd000d04962dd8006824716e4003411f8b6e001a08ec5b5000d04662d98006822b16c400341138afa000a088c57b000504262bb8002820315d400140ff8ade001a07bc56d000d03ae2b5800681cf15a400340e38ace001a070c565000d036e2b1800681af158400340d38a56000a068c5290005033e29380028197149400140c98a46000a061c0070a420012055c0070a3e0012054c0070a3a001204ec0070a36001204dc0070a32001204cc0070a2e001204bc0030a22000204ac0030a1e0002049c0030a1a0002048c0030a160002047c0030a120002046c0030a0e0002045c4f7001102161ed800880f70f64004406d85a60012034c2cf0009019e166800480cb0b2c002406385420002030c2990011017e14b800880bb0a54004405b828a001202cc1430009015e08a8000808f024c0024045811a001201fc08b000900e602e80048053016c002402780520002012c0270001008e0028025000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x393c1128e4c8503387c7088bd71c2509c676b88f91db1097e1c78baf073108c617b83a3069508a605c8250830f061c5b74225844a0a444078b6e844b0a1c5b8421187962dda0eccb6f0cde0762105c1d50a5904a609482e916d908261b08f0e83ff199c3c3877a83fb246c48b81be81f703d45d380fa81970dd41b88b80801707fc20f81fd0412086c6b8820b04e2097c0058211044a08a46a88d3f1aa6340411880cb1a0635042f18cd48197336c67780cb1a0234fc06a8ce2819733f46758cfb1a22348c0658d3684bf097c685828101b2347a138c28101b209c46918d390016354a20fcd8f1b3107fe6d68dab083e366c0ff8d9c883f086c6b6829d05520a566c78d9684370a5420f826d1a72086c1388d24883f353c1368d331a5635346a08bbb1a7d09b610d8d211a3e08c410ec20d1a0d086e106825f1a190836136841f0846086c10e841d0419108e1078cd8883f1034674441d994e0154654441b9cb6001c72e44199d2a001474b44179eb20f547ab441596e63edc54a8fb488273f841968fde882340040fc900284eb4024004900a84e3097c6888275081a0894676425f84e21044107825e88231034675440f8cde20143bf404996de06440248182847f384411f8e12881b338c0448ce4881734fc6a0862b0c4a0732200c07100d50fe644689c50a6622b21f8c9c50a7a222c45643ef857e0a921f0c5370d910f663c4878705ad01fe03f81ca872f12a45bb406786c6019c1b4436f96da11a40b3434d8d862db2196c4c316ed0c4630c81cc837706ec03540558aaa01545b7430187fe0ff40dc42ed88b6119c5c042e594862dca164c6270c522e0a141ca7314de29b453881cd0c42188c5c142439f3629d47ce41d98de22dba0a0c44b16e904f64ed89e7170504de272836e824b18b43178b82821316242f840ed80b6072a019c7390e6e00c644581be805f11f4176402d8fd61f4a014c98312fe0732012cbc5030900763cc8b82803300bc5b68031005a00a40198025004e03b41e280f916ee0d34092801906462db4188865316e500665bb8b6f07da2dbc013802d006600c40178b6d004a00a407683c501f22ddc092834d065a00e400f801d03aa004400783110276052c0848aab05b631040c2835116ea2f1409e84010282298c187801916422c7c1c782c906c6221c12188c7115d04265b68b77069a04941cb831102760cb41af83f9075a05241f28b6f02122ddc18184e5060104261f783f1061e0e3c2e585f302120a0c60a860103060764590836305ca21b41864109829204ec08483ad026e04e41f083d9164221b41b14109837e0424080878086230cb418882ee822b185c08a85f688130b5c45744079b92377a117ce11045e384a176c2c505d910165b8868b0fb5100e5ba83f308fa0d421fdc86b15520c321f6c3ed16e90fe64258b7287e3169c58f81d887df2db41a6835f100e1a3c1f785a1037e212c5b943ef96ee0bec3c087790e7a139c1c041d996e21de43bd828303b2091a1f6c3f307d711fc1a84311910e172c45785f30c2e0b5a0ccc311033217ba124c24916e10fa65b78189178e060a1f3ca631882299a0a4c14916d90f865b6813b02921dfa1c2c64d0c890d462248b7483e73f240f98fca822b04540918614839f2dc413c81ce86030e2c5bb415b9e460de479241258fd60d42076c15b005e009c016803301da2e9c5b68031010e0c04044832d16da0e145b8824b10320bbc4438b7706a204940e184c116ee19bc3bc8b21060f0bec2544125824a0c1a1edcba501e90e161968b6d0fd61a2c1d6838505df0e4c5f4838e82b700bc5b68301005e009c0ad8b6d05de0d445bb42ef804e00b40198031005e2e9c19680ed03aa2ddc177830f071d0f5e77c8f0a85df17c42e782ee87673d8c0f58f6485cf3fac1eb421f90ae2dca0adc027005a00cc0178ba716da0c241c78be9072503b65ba8025174e2dbc5bb802f16da00c40168029007200cc013800303aa0d3417383e707c22db45bb834d065a1fac1d9812307b6221c45782f505ae181c5b6834d0fd60eb4347813b029616a41af80ed16ee2dbc0c48183178e121c0ad81bf02121304181878116ee06f410f84a887c303b41f043e7865a0d7c5bb8b6d01ea022413f8291174a2dc43f583db0baa221c2f988af024623c40e683ad02761a3c17a8781021206fc4258b7287cb27a41f1c30f071d0f86013824a87bf0fcc25243dd97d612aa17ac8af11e20cfc17a415b90ce056c53243db86060e3a173cb6d05ce09fc5b8830906060e3a1ecc14b027629920fac1f51fe90f5e0fa8ff2879b29bc5368b828507204c1418b70879712b45e884a484972dc41258bcf048d0ece3f585c90be50ec63c38780875f21645b943ad96da1b0c0a386c08297052c5b64311824e0c420a4c14d02921afa188c311039904ee09d8b6c874317142bf414b829e052c35f4397863a0d5c1a88330871713041c3c1bd09510c46188819d11550e162ea88870be622bc09182d687071cb43224381898212a21aecb1f06b90c46093831086ff073416b8885108622c21becb6f090a060a1bdc8ed181e23aa1b7c1bd095d0d7e4568c45115507d67f781f51fe104ee09d813f0d7d0d76337877686af1fac2e485f086a72fb41c843358b9e17c20e7cb71039e091a18ec9c506390b9e19683350fd60b9a0c4c18916dd)) (q (ReplayFast.packedGroup 6 0x169c58f87768a5b1fac296455981fe03ac2f945578c2e16342fa450d96e6140c28642178426085c0c045558fca10122a3caab0899150e4de89c9079914fe0df851d041514ee333877e8a5b1a2c3ee452b95561132294c48d0895149e5bb84e5042113ae16b879509d514965bb84e50715148e2ce86170c2914865b78aa903b1147e299820a8a3b1a5434981be8a370f14052839a8a331a4434781be8a2f14d4105451583ca0b72289c5df0fce185c2c689c50be913c621a84f08a232dcc582885708c90b2634782c88763199c1d8450f839a0b5c43088ec8a1b2dcc220844f10a619540e6450b940628140df4509909611aa283c59d0f1214163c08c270ef9140650185008a0729c453981cc87df212c1f7403b96da064401d8166804b2dbc01281828a03213c1f744ff85560a92056c035015a115a27ec2c3054913ee5bb84c103920e5a27cc4c100e20d0a1c5c38b16ed07460e981d1037113de0c6819105b913d60c68191039513ce05c84f1878a0e6a276c5d9085113ae19c878f05ad13a60ad8f3089cf2dc434587e50879136e77f8f1889b33b7477844d39d663b1a143ceb31d99096e12d828689a3385c71644cf9c2e38ca265c40d1c0113266f68e00898f37b470343b38766377a145c28b1b7513166d08dba89870a2c6da44179b4236d220ac411082e3862208c40d082a380a206c40d082237ba206c3b3081a37821d9c29f0766372a14fc28b053e36da145c2970516368a015c1d5009e00aa148c70903560a421c1c693140a077c335864f0705104e4fa855e856b2ac434f42b3968a2662154cb450ab1083610682a884570834697822b056a351a14bc20d052e0acc69841f383e6104a20cc419082512fe7cb8fa6897b3de47c544bb9ef23e22258cf47054512b67908f3689573c7c79b44a99e423cd2253cf1f1e69129677c8f0c89473b4c77344a19daa3b9a24fced51dd1126e10c8ebe842b38e410a44999c76085224ace0f1c45124e7068e228923383c712448f9bce37e2005c00b1bad10ae0058dd4855334bc14b420d8552083468442a99a0a347213acff904e90a767fb8274852b3fdc7fe40a7814e36fa129c0a71b79002e053800b1b81086e1298da4814f10ac14a82a9053a029c10d8d6e8857094c6d4441d84a6369a13acffb04e907d67f681f488273f6c209441b9fae10aa0f9cfb303e510667d881f2855b3ebc15642a39eaa0a8a150cf5305410866742821885373a0c14d42999d020a62143ce7d050d08567258214851b392414642699c8e09a212dce4304b5105e6ff84159bd610466ee840d9b8e0ece6d9829f8516367a14bcd4504550a2e15a83b3053e0a5c6b38d4305150ece6c78d90856b34b4159cd051a31083e64c820e8563325c1074275856209d4208900684eb09d480742b1856a0ac42089004856309d480641f383e63f1c20a8fbc83e707cc7e842ad855a3f1420a8fba855b07cc7e742a38546105c7b042a387663db2150c2a1082e3d7a150c3b31ed5086615082a304323a4a151c4191d410a867518eac85370a6c15082191d210a8620c8e9e85373a8c755429985320a6c10c8e8e8537106474e42999d463aa2143c28705320864746429988323a6a143cea31d4d085610a8299050e396214cc41b1ccd0a36159828d050e395a146c41b1cc909a61588269050e3952134c41b1cc5096e156825b050e394a12dc41b1cc1094e12982a3014e35ac14d42539b1e3652115c22b05420a641468d688457363c6c9420f84d21034107825b0456094c20e448d940e2dca17acfbf15563f02095c12b05e906ee0eb808103750fbe000888f10ce2102037c1d70b0a15fa035c1d700de01aa1f0c00107dd0e165b6870307c10b260ef8384850729b453782c9050504262e6810887cb27cc1f243a183ae0e82111c00504450b5616a8b76889311245ba440186d22f8c1b542fd8162075c04182fd03821002245c36d174e0d9a0b4c5f3182617e20b3cb6d02ce2ef40b443db895a2dda07cc3db01f1122637d8b6e890f12ac5bb447b894a2dda23ac4ad16ed11ce37b8b6e88e31be45b7446d8d922db2235c001108111965228b7283f307e427f44638fae2dc2230c7d316e10a9600082a488bf000c2b941eb83d627fa08bc1df022d11760f2868688b3075c035445783aa00aa0c2c18516dd05b60b68b6c82d705ac5b6445188a22dd2225c44b16e911362268b7488ab077c3224453948e2dca227ca4916e5111635f8b6c88871b045b6444194962dca21fc1f9169500260048b56887b1f645b8443b94822dca21cc4a716ed09361268b708853075c2bf42938fb62dc2136c7d516e108763e88b7081bb002428040a78526029c6a480d91a7e35046a5861f1a5634bc68d821d1a0202ec68140a7885209b469580dd0852029c10e8d1d1a0a09a4206820f04b608ac20e8253192e2e5c64c40dd9a2e346c06e821c814f34040538d0280533c8c0148f24886f2dc43e98c2d0fad05960b28b6c886b02dc05981b888671f9c2c985f4826b2dbc09a81808863370c3838dc4885f0024280442d930e263c5c1441d883a32aa136c26d1a65104e2098fe48857104c7f1442984da34d2107c20f19ad10362068ce6884f06543898b6e884b1bcc5b7442383ae0c14200441f9c221e3470943cb9c221e4c70942e98a8222ca148c7110366073400281ca850f) (ReplayFast.packedGroup 6 0x12ee0e182508547141c16c82d709d6199c3bf8a5b14b20c32119c50d16e6140c1968c21160a114c1198859039a14541a5429b85460a6a14cc2a3097509a6134829884a7094c6e844bd814e374a14dc6370979086614d85af04323b02360c29b1d790a8614d8eba817f3d1415040bd817a02fa133c2670ff62db2355c09b0d551a1642e86848d73274c35c46038142180a1f5c3eb16e90fbe50183ee859b0b345b946a3809a1a8a2c1c7290b0616642144501922e1402262c32d072d0fde20a84c487eb0fd41fb81b88d7f0a940dc46bd96ee0c0421c46bb84aa0bb235cc5930d651ade29c88b28d6b0c0415246b390ae2c144a946b19e860a82355c6ab16e501460288456817f02fc0dc46ab8a06195423246a78c9e11520f5c9cd03d5122607b80db091102d61e4839a816302c405a81b88d4b215c2b0441d883a12ea351c0a10bfd1a7e14f83b3080e170c6d746878fd61a1a34dc68d04391a5e2fa8c070bed176638185d88d1b1ce439b81be820b35040828d3e8d130c4430a468784da30cc23046858a16211c23546839dae2f9476c4031911a00c2243cb7708722fbc243468193d2154c473467f8cb62dba33ecb710ffa1f8c231467b96e2087460d843c8cd7173c2c387290cd519e66fe841f0cef381470d462f96da14f4317457b855a18dc2bd4675860612be26084ae88e72dbc3328aa9084a30b42394673924a24a40df466b9252169421443cb9c22384c1e5879d17050a0671082811bfa3812331c50314cd14c605a845689fb0fd427e420b8aa21a34298820a8cc3175c2db81cc8cbf271429e85f288b3020c22c465d8c6e3e1232dc485030119663f48a8f087d19465ee83468c9b04a421d436790da122a076c36917c20d9a01cc16b007203b2323c34b173e0d12016cb710a3200b2322c8070eed186e30d8b728c8729a46128a628c83021c1b446218fce164c2f8403d96da11a401e461b88ca307c220403d807a059230bc86908d50fee4f183fa830b2dbc0c28b9b030d176e445850889cf139c5b843098a7a0c22273c80509cd011607a804501e1067645a80eb033a07320d9c9d705ee0e620d5cdc31b8a06ac0d981ca89f70f4404383628623185c18842c196ee0b041ff84fb06010b065bb84c1090e11d40e382c089f70b0427d457d8bb61a442a7851686830d045f383428aef0bec260834285eb02e405d829285630bd430d86211dca3bdc770857c84370ac46d88b6f16da36742e1821b1b723732258c2f50aed107630d84b0882b0ac420e425b8b5e096a14cc5af0531083e158820f082a38ca14dc5af0535126e2d7849a84a70ac4129463f8562086a145c20f05620a2a053c2b1014d132e158820f09951046158820f0821130e10782b1098518f610782b1082a38b21d9c2b1041e0eca14fc2b1041e0a7a14bc2b1041e0a5a06cc2b1041e0362206c2b1041e1034703448f8016123a20cc2f5083107ce17a81f2855b0bd415644bd8c4212f225dc62109750a8630d82a08547186c7a482a28c6f18847bb45378b9a17440df42c385860d8a01cc165007205aa1c2cb6d070a14dc38186368c770734281886114c918e6555835088db2db42368637983e0d3231acb75090a0d42319c5531552238a318ce11047a384a1c3cb7709ca0e1a30fcd410c3e34fa2e3cefb02b6171a317c7f5088518b610782b1053e101c1d984311b61189e4f189ba84eb07d420d82e704e918463bc8c2f0eed08364038739041910ae1f3886b079a2a9452f4393910a22240df435386a60e4a005c2b10856189c6d786230c22002a313c2530015188e2e18d9a8c433dbc2468f708563358c0948d64841f083c2a082b08c373d344eb8f4a84eb3ffc13a46118436029a305c4311b39181e057858480f7021403d8368857b0af41b9848a82f305e45334605874e0e6a301c04f0bff00d422b45698c3214e42b485fd982217ca2f7c8b3116a15042f48164874316841d045ed96e2092e13f824a8bd32a545b945e796da2a4c32b8322832f22bc0cb88ac8bcb150422b45e3806e115a0a1c143084905e60bc8a5e8aff0b5c2bf81cc846f2dbc37f8663046d15f677a8f091e3615f22f0c2d7039a214c45a45ab8b5622d22eecb7104f2091a2ecc6ff0399068e6e181a31b89175e70887971c25171e781822b9e2e3cb2106c5a10eed036610680d9045517166e187191b89170e6e181951b89170604380f08b5b2dbc0ec866f0b5916fe6e187111b8916f66f48df08b772dbc331877f029a11c22dcc11d039916de708879b1c2516d63be81430eed16ce5b786630f02053421242f38a92239a12ecb7104ba0bca2d8cdc30e1237122d7ce77075e39e22d6c0e108e115f625684e909623d0c25d82a10af9165e3c285968b57302c45945a98caa29cc21d453b8f0e14ea2d1c455037d167613f80f08b2f1e2c5c145959e363cc22c5cb7104fe091a2c2c3a7072115fe42988b08afb12fc7bb85770af73e142bccf931f4515de20c82ad03ea106c14a82e7053915d63c481cc8ae737c470245718b1610a22b7c55307f515b63c4859f0ef915ae00081be81ff14e4457855901fe30442fb452f8b0e10a20a8c52f041505160a881450efd03ae45680eb116915a629c86190bed159e5bb81c30acb130421c45638aba2dd22b0c53d152622b22afc9d30a7a164c3fa85f08abb12141a8455b8cde))) (q (q (ReplayFast.packedGroup 6 0x942268c7e109a1151639385448d3f345c6ce87ff080e001434f40cf819e17c2073c0e70be11fe66ce8b6d16de36c42e187f890333b2c3d24817857608bc70d47d59d8609c43ea479596ee13843ca481385ee032c1b64811886a09d2407ce35051920366f987d68df71c943f3846287530ea437d42c389c206e416382c2900737343d048018b7e19823ffcd171b3a2db420383130b62102a3fdc2911b891e9677087a480df166403747f9882e101a3fbc1c7039206e23f9c73907411fbe09689528fdb0f1421a838e8cef199c53986550f0e1172102cde90ced07760ee81ef072d080e1018bbd04091fa62038df28fc3101c264407f85ba01fa3efc2bb1c36101c31881aa8fb7140c53247d98472001433047d79e1e38242de8e35051a0a847028e1b09423b3c7188ee304d21e7c75b84a50fab3b2c15842bb9be60aea3e9c005081507ce32e8fd503e516e62dc8b6e8ec709a46f98e31057737f433c8e050ec501fe1b68369057601fa3e8ce3104d107ce7c98fa3055a07ca3e7c10f17011cd63f38734896b135425a83968df7099437d40838166020c0784579897e19742bc84b08453095c0e1822884972dc405c824a8f9721b41b147c98a7222ba24ccb7104ae126211bcb6f100a08da27ec31509f91a9e7828f1702b63cb22a2c66d0d4d05462a281508f8b134c26c43ab861e0eac28d47b5817209d22c5cb710172162a167c30f059d1ece5b8861f0e351ec639c87b08f53309c3d440e781ce17d23d8c5a50d9108a613f82288f5f099c12b82928f0b17543c247ad8a82274c42b88ac8f57071c08b45b98b76103c0bc85b90eed1ea604e80ab02351c2604d80a902350e862c483a088d7213c433846a88e72dbc38484728f4f1c2438881cc8473384411c8e128237140c53483e710c2199c0e641178236045a3cac30f04211996281866514c91d6e33383e68acb2ddc1818564828705340a140438f2a073200cc0190085174e2e985330be11d4629c81cc8e8b1ca41d0441b8b5a0732173c41b05cd1cd62c9855f0f36059234fc7510e890c4e3a887350d3d0ac6189875b056118b63a887350c5912c63ad84b089b30c4c26c420f8e6a1d4410744a5862612921ebc31307ad0a2e39a828a89971cd43a884ca88231cd43a8841089871cd4261463d8e6a1d4431e43b38e6a1d441d9429f8e6a0a7a06cc73501b1101e3a88406881b1d4439a840c891f1d44247400b8ea2002c6f38dfa83eb1d6c0fa42e78eb60b9a3d2c3131de91e8e3a88de48f431d446f1479f86263bda3cec261031e05aa3cdc9d30f3315042f8479590c2143c60688e88087010c22b479396ee11d45ea84388f1f17c417080bb071d1e362e483110bf51e161e4838e8f070e445da83988ee70f2405c838e8edf275c2f845758f0e15d23b6c0370e2d1dae21a838e84eb0f141f141f38eb607cc13a4769845e37f23b3cb770422071c16347639c3a37a4264464d8c9a05b23aec2351701133e26782688d071a0c761475b9fce2c847f447579c160a022fcc5f5181217e211ec0bb07920bba11cc23d0472072a3a8cdd9038a376a39ecb7508d2112a0e2c1c50e7a2dc23a7c48d02811c864e987208e9b19747c9474b911e22440df474789a2096a105c5d31122082a321c86111d1067e1b58bab06d905ce0b9819f0c851d1639a843116da06ac082869e8cef37c433b427b96e209ec05c8246834305d40d086428e87275c1ca47418bd2113239fc73501be03546958d3f053d1cee4e289d707310a5e14b87359a0202ec68147019be63814380430789ca0c1a399c9e911dd1cc61508ece8e5b0e9c395c0a507290e2e27282fb07151c8e195836c8c3f1cb439781be852f0a5c06c861f1a551c8629988b28e3f11a4226469794ca310c533455b902a156a124cb7104ae2dc40e18248808317dc2fa86970082099c0b2471d8aa2174c28f440186ee01f4200471b96e21f9c21b42f9810e0be225ec2691c3638c224ccb710386125217cc36317ce0d92134c4bd04d1096e25e825a851b12f414642b7897a126210ac4bd0429016e17c82b70549016602d805902d51c5e05b804d08ad1c5625984b70da11c4e25b81f880672234019470f87460bdc1cd470b93a614f42f8406b83920c5c041806a8b7b387c140841f0b791c1e02980fa8e0b153437744e39646138c5304669900a1a340df86690f011c0e6e187211b891c061178e1a845b2dd4345822d089510ee2f4843a8df712e40fc455594be314453044e78e4a2dc440284e7183a155237cc0050399081e103820304ce01e42f8422d88d22db2113c22d044e2e0237bc66d08a91bd604383c506c51bce586878b0ef512f671f82671c79029e25e80a70de236e2053c0a71ba11bc66e18dc51b622f2c6d743139dda0c4c77546ef8ba2147a36fcb730cae215c36dc43b0db331441724465900a02e45b840f781ee0732100caab06a10176100805d04050ae615c82a482a322340a8444f96e6119461d844e8daf0224436896f07a20d8a368c193031e2e02364c58908511b1e6ce83f716da37346e785c31b5e105a004cb1b00111b1659084e114bd17b65b785530bd91b0e03c85f68c6f212c2b045ed96de20540ec45af96e202e42f6434986922e8c1a54515899a07e224acb7104922ecc1264491892a12447088e131c122f5c6fe41238be6048c2f8425984b2) (ReplayFast.packedGroup 6 0x204233ac8231a8115be4f7856e89fb107c267411f826e047a235c5510ddd0926436886b0de9057e1e28640823f057c555811f049211ac44d4249849a2db20afcaab023e2dbc187852702be226c1268b6c823f2dd401384e109fa20440e38674804f2dd408f80270492134c5b644d993d2201c283849889a701ac351830089330b5c287854905b10ac67878fab0e7a3abc75b82b0817f3cb405f424996da2dd4013811f08fe2aac187806b0aca26fc443824904222c842ea83ef10ae07140e3844b0e3a1afc447886d0e6905fe17d8566804f009c35c8b0516ea047c23f89bf10ae2aac0bf848d0d561ea424c85d5086618840968750893312645b641cf96e202f40e74027804e0c3c29240279a2e0a5c5ba811f08fe3eac2428b6d155637f424c817f091a009c2ea888713c621ac41e8b1f11da29a459d8b3511e623dc44940279e1e121423f815b06063dec1ff83fd1faa2db42e18d9d07ee200c6f48df11c0a18fc0538df71c160a04005849107de09c4761848308f208a41e284f1086a389c38783a5073a203c757875d04320a8470d84a31d9e1f447718eb7094a3b2c25387a510823c6c7988299106a02fc35384d909a61d1c26487f902ee009c3f9845491231a9c05f417f96ea047c23f8b6d155612642ea83ef110e26fc42b83030aca08440e281c9038e2c84225871d111e087c2a0817f0aaa21b4152871703711cd62aa817f8cce19b416b806f037d05f60f381e30e69009e22385d507de05dc0be817f08aa059c0eb87390d920c04044802701e11ebe2eb840a8e3b112c39e889088ab201433785d5137e2db428e871d0a1606fc34684550f5e04a40b5816d0a82087a389c6c11d9d09ae135871288b30ffc18082c708b121f643e8b6e85633b2c7bd82b08b4714742d14881967627ac0044879982e1e02124cb71015e0922412c50b0bb606fa08fc11f07150cbe5918800864b10d405a412f8532209208fc8810baa2dbc5ba8aab100a227440d83ef0cde0c3c260889b091a0ff41ff87a9023e163c2c48878823f04bc40d830f0cde0fbc40285d5137e215c08f83c509e2254c192832f0e3a1a340378883037e0d9c44f8454825f21e439c86c901120f14097489f9452299244dcb6f10360c3c4028527053a21b439c82a5078a226a43ccb6f0cde201428e871d0b5a1a340df887903990a765b7851d053922765ba8bfb0f290c9634a83030cde201428e868d0d920224097c4f1064a0cbc441411f825e047c3bc8781164207141cb489b89820c3c337852708ea121c4368b21038e1ddc2788089065e0daa44bc09503992256290806f0a39224e41d87ec821737f46f48daf1b3a345c14b841702162dba092cd41024a34fa448c5e91169223e2f4846907f104de26082fb026d220e59088830d89042e34f84c9021520de1eb87a3106d220e436877701120daa440c24d16d91906272864085cb06fc285864f05c909365b882491766093243fc1c3070121f628e81bf0aa220140ec484f909e185a43dc7250aea1d8243cc64908a90c96192832f06d1149e1088b210cde155214ecb6f0422149c590880503b219bc2d685510a161a342dc41f583ea0a7240dc66f10991ea63d4881a90ef2dc439288050525209605f88348163070c12b80b110490e0617d838090eb3adc33cc6790fa121ce4e985330c4121c62b28bfd1001210e5fe843882171d1c2eb86311086350469f840b0216001411c486f81b2105a432cecf10bb3b8c3d1485b860621661d18782902f0c3c42c480186060e023efc8170fbe386c203800510012166270847a90ab3abc422484d963e21ac2aa44c79bd237c42638816908f3c7479846bf8d461afa0d7cdc3035e3712422c28704e21e9212dcde908221d1c3b4825a8f6317343d8475d9c22384c11f875c908736745b6874704b616dc3fdc7fb1b851e7e6e187a71b891a161e083e2856f195422e41b3938a06ca04ac091012a1a1210cc2b70431085610a821889370adc24d4295842a126a0fac1f5052912963cf84a490831e7c78447a38f3e3c1a129c2530f45029e05387a2851b38dc14647a19b9e1e823ffc5d5061e1ffa3c2c0bb0f091bee37d8b70896b12d45bb446b940611aa11ec5d504791e763ce8b6c87170e2c5bb471d911a1c72183c30716ed20ae38f8b748e0b1a54382421f88d217a410f835e8e8b123422846ab81521aaa2a2c82b16e111be5028544875311bc1d447018b0e1d12035c09f00d5016e153805a89cf139c5b8457d911215f2164c737140a19b416442bb8e020aea41fc3030e5920f64df862686bb1ce42d2880506b919162d386448fdb0a0c281858f0bf106ee03881ba8c7b0c3c3f645718b4a15c212dc63d04b520ee3f887e3079920b658f880510591cae187872a84d3386c267420f841e09a2393c66d0e4e1dea41cc0d1037d09365b882570386093241bc4a71e36107479886b1106b3e345b98f7b048615e2168c2d10d7120ce20384c69063040c07d482f963e169c40a882d8cde1842115c22b017d086e10d87a08d8f1b1c3d0482b8b92201c37d467b900a19ea414c41f1c351a0616b8680904f35040858d3e904b09fc12848239a7e1f3e08687ce9043141c29d81cc903f09c43eb44d189a2096a08dc5390235207614480f09037030c04e80ab0c751cae1e2872a8fff02ec1e2838e849f0154127425584aa)) (q (ReplayFast.packedGroup 6 0x137c2174281844a0a0221cc0a108ad0f8e0de8dfc83bb0ffc0ee43a98c0606e21cfc59110f504d61448134867f280c427431f8ce21552171c9d30d490ac658282b085771a3432242b196e62a4c36f42a593a614f41af419b8336072a151c6d908750a0633886e703010976311880284b31de4619877a843f2dcc3298a7308a50876018856083df07140e1829283db13745c041df8fca187c230417d814605f20eec48506a1076e1e4876a82fb09fc12c417b8fce175423041779c360a32090c1210395046e5348c2714c9009e0138b74810b0a84432407b810a220c03d40eb9d9e03aa089c09b0caa21ea088c5390c3217ca075cf0f022500f62e88872804f2ddc5558b6d007a170c6fe8d9d0c7e029c005847f090a009c761831f0236111c2f4846916e63abc138885702f600f4555821d16ee009c08d8b6d16e611a442b848504e23eac75785e9088e0c7c761847f090611e42e18dfd1b3a18fc053800b121e245c48d8c49135e3f541088f0f043e22d407584d511e219842498111007a2db408d8b77004e2aac18f84470422246c5b98857063e223c0fe850b03be19b4362886d00d61afa088cd17111e05dc2a0829703fa142c6d887f907ee077c33688030d8a37dc15d8df310da382414082a509360a3425182a11d9e3b8c25282290e2e389c0dc87d103923adc21c81ed022105ee0bd831f078a097a0bdcd170e220a5c1fb88031bee382424885bd0936128c1148e27101e0a847678ee3094a05f47ea8b6d0b8636741fb88031e7211fc12184851d863e346fe8aab0ea20ac443687d1054a0aec40887f902f61eaa0bec84d0cda0b2a08dcb77004e00f410e844b07fa0ffc08d890f1021046e22583ff07fa20447878b6d0b8636740f78d17052e0fdc4018dfd0c7e029c6fb8e090b7a002c24889d316e62aac23f8485089612343d48fd51f5609c418f8ec3090611e448b891b135e26cc0bb8db10ff20aec14682190946046c1ff83fd063e2db41d4817d16da07243b6830082fb12d427882e3073e0a8a08dceaf05423b3c77184a5023609c47618b6d0b86367468b829707ee200c31f80a71bee38242de800b09220aec146821909463abc1508ecf1dc6129478789d31faa2dcc42b81c3092e05f47138de90fa2132475b81110e8e38442eb85b703ba076c16b85ee823712d41148e270fa23adc08881ed072e2c84384811b081609720f6c9d31a2e2dcc42b8dfd1b3a12e40f6867504bb1d1c26484cb1bd2097469542a38da2059a0f7c44b09a62db20f6ce110bae16dc0f781ed07c509764f4888716e6215c582825c82ef05dc22a411b90ae175c2db82d70e4222cc285811a853b28143368a6680132024004426393a61f7a12ecb730e4a201c4408507093216a43558a8f0a16153c151425b910e1c9426c424b8a7217ca10ec24b007905e677184a482c334ac14f41558e8e107c12d414784b6132c20f8746815f2dc4057825c82273abc1388eb71dc612943ea41119ef63abc42287c510821a9c78d84ad09d204ba067cc49019e07f2020cec31bfa3abc40f403d96e6044439a804102f200f45bb831f0e6e2dd40898b7716de2ab443e800102c2051c293411196de2ab4020803d02f21cdc089891710f9010601e81c516da2dc412b8494807b2dcc5b78179104620145bb831f007a19bc02081110eee2c845bb815516e901060bc8735104601045bb831f007a2dbc556880516ee07645ba85510a162034590815584220ff40a3c3ff1021010601e882302f21cd45b98b7516de2ddc18f88050cde01040888777164208441fe83ff102101065ba8b6f16ee0c7c556851d0002058429383ff102100f65ba815516de1cd43378aad104620140bc891b122e147423885ad03b2312448e887d0aa2098c5b684690a3a2ab4337848d0dee2dcc09481470f5218ec01e85d50b1e010419f821c84c70a745b9421d823219a201ecb6d04c600f20aac73516de05e448d8823122e1474402821d16de2ab448d89170a3a221c40281d90aa219bc23885ad18922db412b81550a162dca0aac5b90b462c3458d8129136626c45b987dd10ae05542f787f1067108764d989b10439208e5bb824d16d920365b7866f0b5a05163bb81450efd1fce44388bd11691f7e2e981fc8f8b3b0c13887c48117022c1b44145823a05123ebc5b70c621fea39ac17916ee0c7c270821117f62dd2388c9d30a660d7a2b9cde91bfa1e842b987de8ad714dc38d4179804e2dda0a2ca6702f205140e643e385ae17ba085cd2b021504de5b887e70baa21da013c02716e5047e3888424804f2dd401383e3026e047a1f1c3ff07fa20420afc30f02bd047e5ba811f08fe2db40138aab13a6112c10f853307c6213433887ab0b5e213433687b10ad620421f1c735090a11fc761848308f22aac2d7830f16da274c225821f0a723dec23385e90e7a3abc6ce863f014e002c2e18d17052e0fdc4018df7092237f470485bd09363eac12182711f1a3ce43eb830f1ef6367431f80a7001637dc2488dfd1c1216f424d8d17052e274c12182711f1a3ce442b8b05083e1ae41e285a907c602ec219812d039a05d42938fd50ace1fe4713880c8faf37a46f882290f06389c1ce875d0fae3f523a8cb6d0b8636741fb880304863e347ea852705621fe43b14735861e0f1412f471d910a2224172411f804e2dd408f83ff07fa) (q (ReplayFast.packedGroup 6 0x20723cccd2b1b3a2db406c86c704fa345c1898d411a7e1894315889d104e1f641c1848d093a22a434f84171b5e2dd41f987e703aa22b40df85370b0e1e6469580d90d8e36745b6827d1a2e0c4c4138d3f1a8218ac3ec88a903aa22741c1848d00ae18945ba83f3115a06fc2c387e701b2367434f84171b5e004400682e10a82133a456c5031552219c08d47998f061c5c4eb879891531fdc1fe8b748fb337a40e181bd1be2389c6fe8e050fa21f6470d48a383c6079c0b2489f938a17545b9871b08822cd459d85f5850617d244ec1c316e1226e6dc88028ec7203c0e18e26888311045b9427d838606f4713876284932aac1a8414f861e092209fc13f029e0f9a137c26f04fa2e0236dc6db16e50b0e5bb81d1059d039606f80e50585224e7048e1e9107209c3ec48199d8609c440c48818caa18ea41bceaf054220da43fc9c110f7164c2fd4879966a10fa439cb21104121964328b748b033bec7878eaf04e23adc7718ecb0f461602097cf1b025d21c61888644906f3dec76182711d9e128c41b4865890a0ed2210c48d1556108453448518a06046a257c4e1095d0f7e1ef8b7682ff05fc5bb43a192360e82427c2cf16ed1afe2a486be906b1f9c4e2868b0cae14f4184858f0246161c2ec88530439068643181a102e6088a322c7e71069088633882210c89110e2218b6c88372aac2428a6116de218c28e841a90872dd423e83508b6b201c2d385b4907b2db429e84448e33065438c8b6c8f5706fc01887aa9073194c2c742bb963e0aea220c4411842114a41bcee3106d0d5e29e8356906b16342fc482996da1464317ca930cae18ba411c5870be1192e1e081b28afb2db4347864a86ff15f429e87eb0aae0d5c088858706fe06fa221c53d0885207e55583508e1706fc1c9846a815f089440380ae80e701cc385481d987622ba40dc6570e4109ae26e84d503da0bb413548179316073234dc8050d350f7e27083de90031fdc1fe8210823b1dfc08e877685471b6415145e796da14f42f34517811a00c428b43c784fa12041e343fb80aa013c02683fb16dd1fbe2cf897712e51f7e58f886b14c1061e5b78187173a06223eecb7507fe112a0f5c98503d51f5622085e9089911462f48aab08a11f16590866f0c211ec62b682d68f5f17a40a047ab8ce6185a15ec4e105f60af2217c3d3085d1e7661d88b28f2702ec1e282ee8d7f23dc16c42f391ee0bca32ec86d061912c618186be895b3c0c78e84ad083a12fc32e84b0824f04b409385f705ee181228bc6910a2d1e465bb8843072d1e3659084e10cda0f9a07bcb6d0a7a03da084cb2109c2155207bc8870baa2db43f581090a32274c09183ad069a0b5c07b8851116d1c865b6851908851c76008800f00aa10d42f144bb84ae12ea0b4c805080903de0b4812301ed10fe4e98b01151e1fc421f463f96ee0fcc3ca462d8e4222d22f7c0bb078a0e520f6c4d503d916ae316831316d9147e444851e8b2314f43f585fa8a7f0b5c16c44d9837e153429f425384a6370c053863f1b3a366c5e48dc486f30de44cb42ff85fe24e2269c71d16e5083e269820e807700ec5b642e585ca2dca206c5ab0bdd0ece1d9840c822716445b8409b81361362061c0c3022515ae2b58b708e3f2ddc181847a8997221c1c741b7836e132a0d1ca030345185e501861683bb07745ba4471921e11c20bdc17b16e111ae34a846a876b1c7c5ba426b876a09aa2b8c9150ae11dee4008b768ed721c45bb460f90fe2dda1c0c38116ed12e640b8b7687bb2ddc1ee847a87c321e43bf4315862a0f8203ac2250971008e48a87b0803f01d4307401b803e006c0cd4021804600840cd4373855e0dcc1a446338f9618ca2e3c339027a0b622c0cf1b0f4a04ba0d5c581035504be7bd8f0f09d2171c09741df96e214640ef451588ce14523b4c13310711d461d2839d0da11cd645282d71146048a391c2ab0685192e5b6864b0c5d0ae615382b88e43302445845f58fce17cc2fa85390b1a140a388c0750e170ddc1a3438596da1fac34583848e132dd41ff84488d6b1ad40dc46f7891a1122373c807154a22022cbc5970e4a141232ecfa31f261974358815b1e611b7e00b8011058e13941b146d9952e2dca365c5e908951afe19687928d03221c34046a785922dca30bc84b0c2d1a960a387af0e8d19ee4e285688cd32aa42aa465180f201dc184461982461762098c3af068101265b7847f057a012409843a980d60ea2098cb6f09ea072c098818482430154471405980b20b7201dc03b02421e720b5c1290cae05aa025cb6f090a012a09acb6f090a014c09a44fb89ca13ea1f0c3fd07c1183e32883448b7b37c470585bc8b73008400d807d05ba0da22d4caa910350c8619087228b3702ec1c7440d852e10546dc88031be61034414820e8b23147433d458f8a7a2a4c36544298e5e10a22c4cb7508f2116e22d844c81d73b0c36080ea8a1323dc35b44fd8b1e1fbc2fa41198232141226cc09d0a721e32269c41109f90206040881c899f1c5c0dc410993a60422265c79109d5131e75787c48357166c21441a390ce14220cdcdc31b8a06ac5b6843116de068c0cd44b98112183c078449985ee13c2025c19100960092107c297082a36e44018417080e131c6f48411041e1da426742b185622dca238c887107911562c4870a8877275c3c143c7878e) (ReplayFast.packedGroup 6 0x61200bc0bb0baa091a009c66f0cd1003e00b800f00262ddc18082c286c715745ba425796da095c1b7434d93a6142218dca930afd0c6642581be86270b5c16c8aa90a96143a0fcc4cd04ca0e940fc42c787e60b1a186c58d06110c2e029837c822f0ffc08b42f396e2175434342d38baa1882163c1c304f90af62fe85f685732dcc327851085230f2405c8303073509f617d84ae84e72dbc029867e84d70ffc1fe8434847f0ff40ed42218ce210aa102c47708b507be281850b0f190786446870483a320540e841d986d6122c0448b210eed07462a989e90a4506de5b78daf0862226a0dac5bd101d058e3d68456829b18641a6407f93ae0e4203dc27304a9007e16e801f039500d627282fb00fd005604381d080230c2c27c400d893e12843418ece80032db4006801516e600340008d2b01b21b1c03d827d00221fe417d88870d9606f401a40e59c3e0f8c704401180222dca04dcb0d081d00460008d2b01b21b1c13e87f9002222746d788051b3a105c34f8b75080e16fc00d87d916da06bc0108dc51b8600340e285a9155206d416e82fb01360f4c1df826b08ea12cc25b8b80813719bc320809b01120da4045836a813714143e287890b720a42045c86d021101ee0008d2b01b21b1c13e87f91b3a01ec6d784170d3e029413a407b80f6345c052827480f72dd45b6800d000234ac06c86c708962dcc233835108f2120c6ce827d0b86101c3fc80110626350469f8675021a043c2d483c5061e09d40f6873f011611d2000c07b0002086c13e87f9052e345c5b78b6d01361a8c21382c716da003444e81c31c4e1f444e28b75037a37f440381c50d961cf4443880116422dcc07282f30409039629d825b15560d4204dc001043609f43fc82971a2e029413a407b80022dbc00680ee8003071c00681bd0002227404d88150b921f9c0f7400183862dc471387d100022aa440a81c50cde01ec07281c5029901ee3bf8b21061e0842000c1b7038a039440a8de90ab637f43378d9d16da0c3c1e2800116ea097c40f82750f060d4468b80df052e1b1c1fb8df10ae6381420b8e1b1b5e3844709823f0896120c11a8b7305da281403d400183862dc42e48811000206fc2a6851e829b2054337830f04222c843bb811d0c1a076437e80ef029a1a02072c1c316e236745b681631a2e0a5c1fb8573082e36bc07781b70a3a000443380e513d220420dbc66f041a2c84187821082c7070c5b881c50cde058c1d48603000214741068b210ecd058e2e488150cde154c0b180e510ce14742d0820d0c2a2c842f58211063213b20a0caa90bd9026e3f381c5037a2054337800d16da06dc0a083d10bd22dcc0d981c3044216842c3878101361d4c3ac81e10ae908865b986950a3a142c000884b0752227c40841b78fce17240db89e90c12058c2fc85871022000428e41e190a61b6a0dbc5530b922054072886710c214742d083b10d11058e1ea89e9061e097a077cb75090a0d42043c3d1010e0afc36f40e58aa62aa418640af852e105a008c011052e345c06c8d2b16da02bc00882971a2e029406c8d2b01de07141f68b6f0aa6039405283e481cb22742e48523078a058c5b785530b4e1854072885f08060c32072c1c501ca0c420b1c4e1061e132c201830d11ce21b416b822106c602242d940e5837a16ca061c7e70b262c1406140a1910e154c47887330282058c2f4862c802300346ce8b6d0d8e09f444e87f907f636bc20b8407003616fc3ec80111a561a7c07281c3100a16c46e281c5014204dc36580150d9a2dcc44389c500ae07843c4819b037a0f8415e40a1814209d2072c6c70fee09f43fc8d9d07f636bc20b8407002234ac34f8b6d084e00342d88b75014a0b4c365844b08d22dcc18e85850572221c0cd81e100ad033606680fa802b2dd4234844a80231b1c13e87f91b3a0fec6d78417080e03bc00886c7113a09f43fc8d9d07f636bc20b840701de100c4f485530bbe20142d885230d0100462df801b0fb2109c44e8439002a0044072831b0f06275c13a80bb014a1f9c2a989ef0aae100c0db879e81cb039413a4439884e20420dbc85f0619007647a88f3036e00742754427801e005c3fb43fb801a2dd423f83508663271444382f2806b2714179889d100a37f40e281c31c4e1f4470d8e051be237a409b86dd04222c843bf811d0f0e0f6401a42f38bae16dc02b4221861e1bd208ac5d50df503be0068aab06a103a6590822080af0b5c01ac7c90bc100365b688a9001a2dbc10d827d0ff20a5c3518d1680572dcc4298a7108810036454800d0022015c21a400d913a127424b88a9001a00d4074848d16da202c2ef8b7507e62dcc00c802b08ae17fc68b8541052e1b1c0778541138a2aa42a989e9110e045417488f7117a199416b42e9903a0ba2077c9c50bbe2aa42a989e9110e0bcc18687d910ce0e0c3f384d90b0e0cc2074c05501de03a41f2804f07f60d8c554865c805700dc2f1802b01de03a41f283fb099618ca01ac8a90022015c21a8274801b2dcc5ba8d9d1a560364363827d0f3222a40508b6d006a227424683f30c062aa40068daf082e101c6e18dc5003616c42df870d084e1f6421c80550cde09d431d85d5100a0e0c0e280ab0aea070c0de840f0a0a2c3458d85990e96171c59a871a801b2db43cc88a9006a00440068057099d22b628488f70a72))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc086810700be111c32f805881832ddc03b822500aa1704300854f0be617e40608541065a12c422b81d3060101de06d824a808f0e8c003401f891a1cf2003cb770982015411286ed000e1f0c713801f1d5e011c5b984f716ea3f547d587bb02b63bec2e18db100161f9c1a3834b00220ebc06485410a7a367410d825309220a542928dfd0822201c4078d2b054221bc1eb87e90cf23adc27685b3095201cc23780771f56221c46288e10c5a3b0c228848d018e160203bc0f31a5613dc1a381930b8619c403b40f3830207a40fb81fb090e111c0b2407780e63f545bb884d062e07a403b8397096a345c26e812f0cea051a063c66b06d501ce5bb84e107e611d2023cb770982015411286ed000e2dd41be888704e23b0c0c4867103062aac1f4801f1d5e27147ea87c31c4e3eac0ad8efb0b8636c40058b730a4a37f420f8807109a124c6958f0f052a10e42518db907ae200c25382530822203c39885810cf21fa44378d9d0ca204c42b0401f96ee13040238191031a13dc1a582af003d011e5ba84690fce011c00885410a7a059a023cb7508d22ddc391844b07fe13c201fc48d14c9001e5bb84c10fce1754039804702e213dc0038541007e0d1c1a584f5054e2dd403881e9022e133a039c4c100e62dd2060cb730b1a161c281850b1102113a039c6ed044a01540c4867107d2011c5558007018214f44e280d70a820324241888716e6127c3fe8809007601cc57f8339018e17a40b340c78c5a0ebc50d8a2706860f9c59081e9072d01ce3f3807300f21d8409481f702d901ce3f38341068e0ebc1ba837100e6059c3b082ed0252105a039c58d0b0e142c355863a807f0ddc01f8346808f130406086ed044a01540c18b7309ee10c44e2834706960ebc44381f703d207ec20688c5117604241cb403f80f2089402a8073007e011c2fc8601078a03ca060cb770982030406382af0322063400f40c7818213dc1a440c196ea2ddc23480070a8203043568166818305ec25d85668147093c20986a080db27142ea822500aa0b842fd86010206028c07d403b8eca15d44308554807306241f481830ce22aac22d886b12d21552003cb77000e2dd2008c9c50baa089402a807905c217ec06080c70c0203ea003c7e7000e13dc2608011068d001e5b980070dda08943f380550312060c555848308f200442608711062e221c33889c50aee0d1c1d7806d01960d7c2b088b304c217a445d80390212079c1cb401180f201dc170400796ea123c376822500aa11a45b98b770e7a12341b984c1062e1c4427a8183090611e400883af02d6001c065834700e205ba003c5d50fce001c01d86af0b4a1b6c220875f1012150c14185fa82d70dcc38884f502d609940fb8346802311a42bb801102df07ec0fb816f0601099627a86a902d600ec13280ca82df00dc0b744bb87fe0ff4058448f96ee05ec11280b9097510ae2158fd287ef36bc5b7848f09860fda2efc3f30fb62dca2edc10310fd175e6f484ea8b970d2c323834500f2275c3f385f087b7135425983da8b8f10446f485bc8b732dd424283508a131f9c43d436b837e19cc43485da86cb0d945f7836a846f1a2c11b4409877e102222dc9c508b5091e1128807048d0a1e1d18498825f3bec7878287108a142409744ef882a1f8408287fa880b10145b844a596e22dbc1fd873702250be60bc85ab094906de14b81b71b390b1616284ef07a20be2247cdaf091d16ce42e85090b571a0c76543f78fd2182c1fb45a596e6195c5818a910db50a063be828104b1110e5b68a930885166646a88c711690a5e14b88030f421bc4057457f96e202e413f82468a470cb41cb44eb906612f4275822f845e148a2b9c8030c4603622b8c5a50a15157628e813684e72dbc13f8272880b1fac20242f385e62dc221ecb6d152610f229ac7f50bcd0bce28c82f2887b14d421e455790ae26fc45a454d8b9e1b22291cdfd0fc1145e40287768a2b14f44e288ae8a2338140bb40d981b2200c3d086f110dd123e21c8db90f4206dc6ce886e836b123c0da441b88fa106a0f7c09303dd058e2f18162851710e414545099dca1e8a283cee51081129677284a489f33b8c420400d8d820032276c6c11da10a86150800c851b387414644eb9c3a1f42129c2531bed002e129800a814f029c6fa44d9814e37da264c0a7001510562d584c887ef16ac6f94297852e0fda0ecc2970829036606c83f6833f067c0ec42a385462dca0a7c4e5029d133639c873710f912be34d8b70894317542f743b390022dda107c3b3041d0f4e1808b7681bb0f4c06e41d18b960742102c20516e910be32d8b6e86170c2c5b742cf859e2dda08ac11516e10a16142842e893f2c0c32c431784ca1452047c08f0a2d06ee05981ba83a72ddc27281d3062e0e5a00cc0b70031068e44281a2867f244419f446b911211aa245c7290ae111de44589250c2d116e4438626887b2db43f2881a842b123422541b5892206d410a443981b21052208cdfd083e224a113c4df044d0c16554880c83d718740f54155882205520ddc305037502061e4808088630a045b7408180a6020206ec28f09ba0372215c0bb0baa09d220bc26102d9101e24180dc87f72dbc554887c87cb0ce409e88ec828305045b743e3887a307414943bf8a7a048a1d4c725100e141a1b7cb77061e11d2161cb6f0da2) (ReplayFast.packedGroup 6 0x271403f403b8fce2db429e8a930cae00340e6831b0056123401d412d8d461c5c05b8541063a17c2094c5b903ba08fa083c1dd020e076a08bcb1f0a75041e1fe85b8820702ac43840f380aa19c4374818881df2aac24288ec81c71d041da805681c3038c35b40db81c61f2206bcb35167627142ea85f481a7108422640cd8e2a1b4426b83968193168428240c184f202e4128409f863e0622003c725000d020621a8081037101b64e788f3115d00ee5b6853d0fce221c22587830bd2275c1d3857d01b500463f4867880173adc005400d81c2035c22240078c26001a005c4ed0b65001e5bb800d01a61bb43f380070192033402a8b7301de03cc05283c5036601dc1128083016e01b41218f8d1d5e36c40058d2b087236e42b98253092202e471382951ef6170c7d58f3911ae234c46582711d86128c008800d16ea033400380c901a601543768b7301de03cc05b8225078a020c18086cb110a232c46988d700da090c7c68eaf1b62002c69584391b7215cc12984910172389c14a8f7b0b863eac79c8b050076215c6ce82e510de3f5424587e9083e0302008cefb07ae004429e83bf0be2040c42840119b3a21bc3f48757101e1cc442e8fd500221e94765809f10e9040e2c3850a81f714f441181de81e7001c1e282ee81df02ec13a8b76819b003400380cc81b7208c1c940cd96da14f41e287e703662dcc02f868f05ee1cb43c78587072500360068b7680db2dd41fa83ea807714f44e9855f0a120294418400d81923abc3768db1001634ac21c8db90ae6094c248800d0f86389c14a800700aa08941e280831f562dd479c806d16da36742e1886f07da1fa47c68757101e0a845b98f7b048600ec77d83d704e23f5406680b7060203bc761873110ba00443d28ecb1d6e19e400082ce819b3bec1e28fab1e72170434286791d86033201dc055044a001c006803b1ef62dcc376806d16da0fb42e18d2b1b6210e46dc85731b3a21bc3f480c91d5e002c12984910f86389c14a81ad0f761efc7d58f3913a600e442b8fd5083e11bc0618433007a093c1548b43167e06a431680970d720b2c1218f8d1176232446280c1813e010204bc12d033900ee01d872a80db032475786ed1b62002c69584391b7215cc1298491001a1f0c71382950f76001c02a82251f562dd479c87e716e6195c171805f0b1e3bec0ca815b07da060c0c4837d155619c4426806d1e1e104440788371fa900365bb86ed1b62002c69584391b7215cc129849101923abc0608b6d0b86367443787e90eae126c00380db0172389c4078055044a0f140418b75001a0fb43f38461016e0c040498efb02b603440528b731f563ce40d9824906c601dc12782a90d3a1a640998fd5106e2134787409381a22dcc4e9803910ae2c1412782a90d3a1a6404980970d960b9206dc00704e900365b685c31a5636c421c8db90ae6367443787e9044a0f1405d87c10f721704713827116e63dec5bb8db10016094c2488eaf0eae126c4078679001a3adc27682f9083e02ec7d58f3907da1a147c68ec30856090c23780411d9614dc19f87a509f20042066c7311d6e217476587a5002103065bb80c90a7a001c02a8225078a1f9c187825f0b361ed40d9855f0be201e40608b728193001c1e282f707460e62062c2f710b1001e443800680233bec256400796ee201c00387e700221eec02f8b7280cb0eb4204405f80ca2db2016cb7511c2237424286f70235004602f800716da1f9c02a8b730cae14f45498443002211143de81530baa27145b9849f152614f432b82250fce202401686db116e2bfc19c40c18ac200b629e83af109600b42c385f1007615da056c3a309e5027e3ba87710aa901b63ba8771029e1552034c67308b5017e4e08593000e2db42ea805f0c02164202fc5d5000e2db411280550abe14f402f80a501f5019632b8442800f221c403800680931384024400780ca2dd45bb87bb0baa001c4e080390b2608943f3805516e601a403687bb08de07f2036c3c501060164061846f00da0ff41ff8301099e02b43cd406d8a0206fc2c186cb0bc101a65b9885716ea0754299803d111e017c07d809f0602112a032c80716ee2dd403285d5000e270401c859300d22dcc42b843f00da2dcc58285930fce246c0fe864f0ec2142c166857480db26ec35981b10ffa030c460862d151604f4216881680d31f9c068853300da05ea032c22500aa016202fc9c10baa1f9c2ed82d28073036c01c4059878a1db404183010e7900e606b8508800f0bdc3f385d5000e275c1d38077071a0e2401c805500be201c02c405f800e00e402a861309ee0e240c78193074a0e745bb81ed06da0e34112804509ea0194034805f16e9016611280450b8203ec03a84f5000a2c7c02c405f96ee0e7420387510e2a0bac0f8834480b307fc0e680478c4a191201cc03916e900ee06280cc8073011c02a82250dda0df444383e9030611e42418aab031219c400389d70baa1f9c1c483a7071a01dc01c8b3b166a26ac06088070ffa03ec03a86f316e60ce401d884d11da0964590805880731f9c2ea89d7074e01dc1c6838900aa0894376837d110e0fa40c1847909062aac0c486710182201c3fe880901f601d43798b730072127c01d833904b22c8402c88ed07ca26a45458a6d0a5e22bc08d80c90a1501661d283a7071221b41b383211026)) (q (ReplayFast.packedGroup 6 0x945b980d7026e1b8c3378b7705f6011416284fb0c6a21b401f404596ea2ddc5b986cf0cee1b8c402866f10ca271424285d5023200ac1a884030e82073424680ff119a2992012c0030baa1c9438d400396ee000c5b982c9001a00645ba84850e1211241fe82868033175418489c5011e161c18c821c80072ddc443872516da2dd43f3804505f6000c29280188007014c5ba8b6d090a389c02a87bb0006085c012400382b634ac7ea8d1703b236c46dc80a309b22db42e18d9d015e1fa43ab84c90922203c10c88651d5e0a844e28b75090a17547878dfd0cf2046475b84ed05f2129c041828f04ee032c0018827028e0382065cb6d02321c945ba82fb10ca12142dc8741040a1134015848d01fe119c2ba8233019614141ce808901d5020e5b68b7501060c2a02acb6d16ea04541128083061501161f18225100e020c18540198a26175433d82fb16ea12142dc80550e8212341fe80190fee011202ac80705f61c945ba84850b721d04015848d008a15d40e684970a0a079402a40e196e63eac201802b025e030c0e6408387a2014c24280830b72077422683fd01c1024e2e287030125040e2e480a9020504c678784e901da3c6a079cf0f02b6129a076c4f90b56141a075c1ed01d9038e6a0862b1a7d00b64e9802d01cd036e000805901d5034e16b8643039903460ba88e8819b18ac15e40c99c261e5c70840a384ba0a5a015c3510e82123401540938df2066a03ac7e90cf2070c713406b822e01d40ff405f9386127a02ac08900a9016626c80e50ec5015617d82dd01d9012e3588fd50af100d6069844a804b0c1c25b848505f60094025818d006a0ef41e780cc808b0ea43928807019100e648782d0805b0d344248536801b0fb4002cb77000a175405d8274800b2ddc1c58b75001a274c01c8005181a0ea45b982b101862db40e682d710c200b4006838b000a2dcc4e980390752140c01d80c3039a218416b82230726250c380402d81de038a002c00707162dd400689d30072164c3f38b7305622c145b6812d000a1b84016811900d60c040494005878a0c3c39280070fce0bd414984cb001a0ac45b6838b16e6030c1e28b7513a600e402a827f0172167402c8004805b034437080a3005900ee5b98a05057100b65b986e1005a281434c400d801a2dda002c04501120012016cb7301a2093c28182a9089e1a743278698801b00342ea8792801b0e2c39280070fce2dcc016854f181a154c2a483a900760b5c0e6885310c2088c00680db001a04c4016854916e60e2c1d4803b05ae07344308853000e153c2a98c0d16ea02e402f888701de1d04316405f8752073443082d70446214c28187e705f6181c079831d05de0d4c2468a0502a60edc1e183a507b61b2c1b7871f00be1b440a78199065a09042a0864c81b70a4c06d8b75110e03bc3a0862c81b703cc5028152801b0e2c01683a90a9200ec0e6886105ae2dcc11180070a9e154c3f38b750e4a0bec00680f308c60a4c50280db02a504c61c5802d0752152401d81cd10c20b5c5b98223000e153c2a987e70e4a07bc0988b73005a30341c583a90a9200ec0e68861026604e405c83c505dd04c6231829301b6054c3d4802b154a2a4c54781310d31054e1d487251406142c2c387010b42256417f8505127624fc3c582b3056a0de434c89cf034e1642079c0f30f5104e616b8b75138a221c02b80ef0e8103ce01585e90a8d036e4d880778e022092006cc0d0e4a001c05c823b110e03bc415800c8077001c1c5802d0e4a18341d8402d8fce2dcc1e2802d02d600b43f3838b0e4a001c07982930dc203442318b7316ea036c0a983c5049e0aa434e8b4300ee1f9c1c58725000e03cc016846316e62dd406d815305f626c44d5803b0272163409682c08273221c4e282d7039a218407780e28077068c4148583007501de41f811905ae07344298077078a2dd417d84cb016e0b0203bc62d15262a3c34c81390f522a9459f402d8fce0e2c392800701e6118c5b98b7501b6054c1e2885b07561c3c0d988871356035c08c80b3016e01dc01683010c72143a079c00707161c945b98b7501b6054c02a83c505f602e413f80ad0996167402280890a0a1e2401d800502ca1d0c4564005800e1c9428283d90f1201542ba800510a6218411184f50c5a03cc16d8a8b151e1ddc3d48b1b091a165c2b181a50a1d054e1e282fb03ca045c1d8808906d20b7400c82c081b70e2c1e28b730e4a0bec00387e71642137426a813302a61c94003853b00aa02e413f84cb0b3a011404485050c221e24079803b0ea213d41ca8005138a036c2ba415388c60a4c370816b01a21c94590853b078a1f9c12782a90d3a05bc0688b210a76271444389b1034605c40a9811c82e307bc02b8a930d3105be41f811905ae07bc0e6869910c2088c29e8a93036606620b5c165107e06cc03b4165938a221c06d41198e4a0462099c00707162dcc5ba8725164214ec1e287e705f6216c05683ab0e1e06cc44384630526035c05980b700ee26c44d580d1005a0c0409981a30a1e0a742c181be82a7160c3b4414f863a16141bf413d823a073208cc78902321912099caab089104c615a8b47167d03860ac84ce8193143401588730a4500365b983a90fce2db45498657001a140c07084530056212c2ba80c910510386246835081b7036c61d80e080ff) (q (ReplayFast.packedGroup 6 0xa3204ec6a5013a055208bc85715260a92009cb7500262ddc0bd8b6f022e216c2ea811f038a071c402840516da11a45bb844b07fa0a1a08fcb6f02de2aa40bd8b77022e216c2ea801309822dcc1c582fb090e0e042468b21100a19bc3628867099a05144068405070a047c28e846902ce075c01b86bc82df2ddc26082fb00e5045e77d8d1703b237a405381610026389c0da85bd101e045c1eb817b16e62dbc01f815b0716060c2ea89c5110e02a45b6816f004a18fc7c685a91f562dcc1218efb1a2e07646f480a702c216f40098e27101e00fc7818847036a045c1eb84a91e1e3c5c05f829b097e036c0fa80d7055a3e8c3a68f7a830718fc7c685a904863c3c79c815b1ef605fa084cb6f0cde2aa44028b77072e2c8408488670d1a0514246848682ff3eac025401396ee070c0bd8b6f00261f1c3e687c3071605fc1c082c7091a2c84182401396ee070c260817b16e62dbc0c1885b0baa0e2c0bf838105fa0bec163848d16421af4402801303aa2aa433788670d1a14b40a28b6d023e00dc12b418396ee070c260846b05f6159c1cb8791091a2c84554838b0f6a271444388050cde004c45688670d1a05120becd1702fa1f820c0c1770c620602054c7eb0d1614f454983bf0812065c2ec8838808b37a468b81611be238140c180a9015616dc02241839bd205846f88e051b5e02bc5b787fb09de060a022c40b0089060e107888304d106060bb828d0b6e1fec3f0417d8b62105427780ab081505ee5b98b6f02f62ddc126818104ce05f40b8418196e22ddc0e1849482fb02b45b8417b96e21ed45bb417196da082c29e8a93110e2714191865305e2173c204416f9bd2345c0b08df11bfa38146d78b6f02ca12f40578331152636720b5c4eb097a130c0b4c8270471047e5b7854b023d05566f48747110605520b2cdfd1c0a12f43eb84ea82c307640db415793c207aa0a7cb1f029d054e38c8182825f04bc14b412d8e9a090c09641218e263adc0798ecb083a1e9425f81310241053e43589e30fdd051e13884f8827309c40bc412d897e04b2097c6231135041e07d8f17083a041c09740d981b2188c0474133894e217420e8595025f12fc35881f280d31754034404b894e165420e804a825b036c7d1812d03e9048606d86b1024207d2096c2ad01ad04862bd80d6822f3b0c13884a2820f3c7479940fb9e3612aa075c4c909250386264849081b73f5420c40d79faa0b9a024c1870091034624685de8107026404140ad85ee02b2066c16916e10236046843c819708dc5b740b192361532052c46703f1028e187835b072901ae58f806a811f0a2c40140259d5e0092042cb1f022e1ec2041c0ab073d017e4e2805680ab278c443853e809306140c48aab024100666fe841f0a21003629c80cc8007000c5bb87b516ee0bec00680ad000500365bb804916e6000c00686a702fa0062024cb7716ea000c02483ff07fa02c45b6404982fe000a022c41504d1010643088f1044500fe7578ec304e20212001c2f700060f140528604804b3adc40c401f966a017a003c9d70746221431b400396ea18fc392800316ee216c00183c516ee0c3c2cd801f00062dd45bb830f1e72345c0ec84c90fce389c2af8efb02d236c46dc80a309b2041c003401f80060f145bb830f0b36107c7138eaf1a2e07642648d9d052e1364248829516ea2db47c6800316ee3f5479c8fab04ea162405b80b316e63dec18082430b720d442258ec30906119c13884a3003e036c427401f8486107c7138eaf1a2e07642648d9d052e1364248829516da170c7c6800316ee0c3c7ea8f390fce010400f82110fd2221459084d5015e19d46d8829f10ee19bc28e820d1a55007e121841f1c4e3abc68b81d90992367414b84d909220a545b685c3000a3e340018fd51e721f9c02087e9015e36c4554880510ee1b3c08c867701a60b5c18980e30a72117c3048160800f056c7d58eaf09220a547ea8f0f106e203c1c5841080072ddc0038b730706000c55485d50fce1c9409b84370d2a1b843678677003e2dcc36786770dc2201455485d50fce271444380e701a60e2c08c401f8b1a161c0df874b10ce238c47489a7133a156444b40078006001c00f85d5001a2dcc16480190fce26ac4da89a307460b642ac83090b261634281807916e6195c3af8577075e186c1518214803f001c00183090b0e2dcc5498887138a0c342ea87e7001a023c07d850b07de219c0ab89a911d6087c16b400780063b0c68b81d91b6236e405184d916da170c6ce80af0fd21d5c26484911c4e203c10c82710946221c0038fab001a2dcc06b803f008a26ac00f400796ea2db400384690049011617d815b04e23b0c7878eaf0e6205e42538fd51d862dd4022872516e6221c4e288ad0baa00343f3803d0b26030c280803b037e098c03786b905ae07342f081750bd2151c47440458b0213841f98210807f0e2c33c401f803e0b6445388a1088100963ee873d07fa0a1a003c38b16ea2db44e28003110e17541e28115044a009440480070e4a3f540ad8f0f04e23b0c68b81d91b6236e405184d90b86367405787e90eae13242488e27101e08642518eaf0e6205e425387e70cf22dcc02f88ad1f56160401e859301861fb4280812d007606fc13181d700de1ae418085e1039a0b5c22880d0804b0bec20080488007000c2738b6d0006) (ReplayFast.packedGroup 6 0x3c3c1028b8101461214029875104ee11340c580710ce2018411a80fd01121de2051cd1703b237a40b98eaf1c4e0a546fe80a70eba224c40782a107ae129c5b98b6f1b5e00cc6ce80ad015e3adc00580f10b2a028a078cde917021d740d784d081b3063c5b740a38532215405140b587160c0c5ba856507fe0ff421a8145002e03e42c480b51d86345c0ec8de902e63abc1148e27052a09c42518f7b0ef602946958fab16e637f40b4880f0e6205e406c801701f22dd42c480a50aca0ffc1fe84350ef60c0c26083c506c213c40ab839d0d7a07b4026827701e10366787815b096a137425386750eba03646f88e05097a3adc01281310532011405f88911e2e131c78187471df605dc20a40b596ea005c07c856507fe0ff421a877b014a0c0c2608093047a121403f80b5040a11341ce807103da09dc0308706831f1214029842f051e0b0a038c20300e2133c2a0815d040d03e65ba856507fe0ff421a877b002e029418184c10126004c1e4823d00fe02d41ce818f0376135c26f86bd009e081407c8457044e1f3c2a086c30405063e5ba80130aca0ffc1fe84350606050403f809316de13045b9888708d622b4084418380f608140f64177822e3672094c12916e905c61ff83fd1021055e059842281530a5c0978d9d015236c2071c857138a038a0a6ca8b02ad04ee23b82ba81c71fac16480e30439047e6958de91a2e05ac2758183097900ce40285d5138a101434580330c6e20142ea89c50a7a2a4c20287eb077e047c019868d032e05440e6411f8dfe20e206dcb6f08ee0d7428e866f163e17544e287b70f8e047406d8503039a106c42981a10e8a223c28540db8a7212242f940a39e0608ac0224093849a005a03ccf7b0089005e5ba801707e612e200bcb6d16e6045c5b982431f1a2db400b87eb1f562dd47578d1703b237a40b980a71b360a5c2de849b1be214f477d84c1060615943bd8f7b091a0ff41ff8b2101b636c4057814d1d8609c425183d702563ce404980790ba2173409d89d7094101e65b980170aca12343bd8b2102562dd4260830307fa0ffc5b687eb086a01e44eb80a280f32dcc5b68a930a7a17c41af835500f1024e787830702b637f40258e05007e05dc049811e82772db4549835f05e2212c39040938c62024a095cb6d0fd62a4c29e89c50baa197c44383bf115a015c09585030ca604ec09f845c829b2dd400b84c1060615941fe83ff0ef62c84183814116e62db411e8a9309e2001c03240db8ef62c842b2848d16da1fac5b98a930a7a1a2c191846d029a2db434587eb047a192c06d414d806e1b4c1f38a2d06be275c24c40db96da2a4c29e814d10a6036a0a9c11716d9005e00b85af0025052e14c8044802f2dd45b8801702dd05261988746802f005c5b78b7316da063c0b84065938a221c032401796e227145b98b6d152614f4242805304fe063c00b83bf110e14540cb8559039a194c0a5813b029211741918152831f099c3f58494831b0bdc1e2838e82af384c1e58661003a055a0c1c1830985062619b8498830f0c0c19b8782828b0eec0a241018fd614f41e281b306aa1e3c03c835e80cb2db43f5853d0be2019420485190cce0524080825880cb2db429e806482d334ac68b81d91bd2029c2de889302d203640c1c0c90fa50606787815b009505f625e86311bd213ac25e80938b6e024a0b4c1d91bd2029c2de889302d20362099cefb02b604ca08fcde91066047a0bdc36106b20e5a0b9c0a701c101e61d78079129e0d120b7c0b902cf0f241774165877205161ce839a82830f2421a82ee827b0cdc1938324825b136c05f40e38b9e115206dc1731155035e46c88cd137502b66f481611be236bc5b78b6d1b3a02bc0b2409d9bd2345c05787e10139004e009803716e62dc40568037049a2dda056cb6d015a045a022cf8d025900de5b98b6f006e16a431f8b74806f2dd431f8b6f15522dcc00980450a02133401b89d3110e22b42ea866f100a11ac5bb830f078a0e2c06d848d0f5205147bd86611642035c349851d03fa02c403780890f96214206dcb77061e2dbc5548501099a274c44388ad0cde201410885271642218408e877f039a050c45d86cb0aad035e01b82711a2e07646f480a702c216f40708eaf09363b0c2518b6f00262dcc08b8b6d1b5e36740578df11bfa38140c0873102f2090c7c68fab1e1e0504695815b02fa129c13480251d6e04c414c84bf01b607d406b82ad1f461d3444884c702de042a022cb7716ea01141fe83ff1021011601b82711a2e07646f480a702c216f40708eaf09363b0c2518b6f00262dcc08b8b6d1b5e36740578df1071637f470281810e6205e45bb830f1e7219bc1218aa91f1a3eac4028211027a149c590869310c2219c1fd84cd1ef6083408e81211a561e7c071804482ab3dec09040e3820a083a022cde91b5e345c10780e3008900de5ba863f16de19bc5548b7700262dd40aa86930d2a1ffc3458b6d08d230b45b9822d0a521ea40bd81fd0a02147434681d700de0c0438e8037084a1e9c0b3417b96de05545ba8b77045a0ffc1fe863c82ab2dd431f8b77061e0e2c5b98b7516ee04f41fe83ff050d04f65b788050a42154455485ad0cde149c0aa886110ce296c34685bb027905565b788050a42154455481550a4d05be3078e2682ab08444338b210d1a203208fc177045e)))) (q (q (ReplayFast.packedGroup 6 0x774029835100560ff421a8141001a26d411280ff02320732024cb1f0e4a1f9c403882f16de12141e4802b0e760122030c5030cc6299459086d680a3022c0cf404982222082023c06b006100b61268017005a2dca020c0b905f60514102830300f6060c38f83970a461234078403d80ba0142016c0fd0afe2dba014cd171e063c1477d84c7022e1d1c6ce841480331754238400f805a2dcc007876b0b51003e5ba8565001e221c0b8400f802e2dbc060800f005a2dd43b5800510d62dcc3f38303003202043bd8565065e137c2468029007a1954539813f0842027c3a0883c807b015416b82d907aa0122014c3fd07fe12345b783030fce027c21a8b6d0256011c1c8831d0d1e0efc00385368033005c5b780c1001e00b45ba8db11f561dac0028d1703b204bc26c80e116e63dec1388ec31d5e37f4208841f163e126c251803b1df60f5c01e809103aa1bbc348808d1b3a170c05787e90032381401f805d0ef61594114848d07a6389c0518157097a08240128f031e2e010c05a80291e722714456403d801e2dbc00b80c1005a2dd4392876b000a2dcc18180410aca0ffc1fe803d013222b447b805513ae0b6421a83d5072900f6016801716e6003c0608b6f16ea1dac00287250082159458f803d0f12167c393806902e1010e7bd806116e5010658f81ff0ae2028a01ec1cd05be257c020403b96e61f9c4e9803d160a0cfc01188ad037e00ec32780830a0500b600b80c100062dbc235802d110e22143c987b50f6500b600b80c1001e0c3c68b800302c2076426c8b6f16e62dd401680431df60f7c7d582431f1a3dec0708f0f04e23b0c757808701820c3c00b800316de2dcc5ba846b0f6a271445684c101d1021e713829509460f5c40787310266045479c40438a4a1042016c0170182000c5b78b73070611ac0168887110a187c3da856a805b005c06080031b5e345c5b9800f022e36740578b6f061e2dd41ef8fab04863e3407e8f7b03b2058426c80e104e23b0c7578043002e1f9c2c9800316de2dcc1c1802d08d603a419d84f28087389c14a84a3010e1f9c2c98b73070600b4582885713a62aa423585c900861ecc50186aa810f34ac03f8757101e1cc40bc808702be0ccc18340878cf2045404340e987be0c1c08440438fce172408180430e6a015a060cb73002e093407e857f16dd02f6787815b0455021e79c812080ff345c0b083f70fd2350469f81050c4a1fea028c41d1e06011404986b0801f03a413d8b73002e014407e80e916ea0c0c040800f078e02e41488145074a01fa007cb7501d2003c00b830300a20f2416a8383047a1f9c39d871b0e5e021c01884770f56147429986ef02a2174c13681230dca140c3a486eb0daa1a5c15b848d039a11ec43184e2810f0f2417780b701660c04167407f840a01fa007c15f010e003c183832b0931020625984d7072d01fe1378255170101465ba8b6f090a03a4181801700a22dd45b980e906062dbc2428017020e077404083c70ac611343a0848d07fa073c05e8103018201fc2b4850d0a06148c22084d7109605240b286ba81032dbc5ba80e9020e0c0c242801716e2040c3a08351091a04ea028c289026a162c0018741061611341a883fd03b610d404081d500a201a40ac857c82932db4414858706ad04ee32584e50ad2148c2864107817617242ee40ff8a7203fc2ac879c81d32dd4181801716e603a407e8107022a02e4148820500f605141d281ed072e12cc5c08481050904565b888050229041e1e086850ee6166c23286fa81fb14d45b640f98a56034207ac48d0a1611ec590820c81e312cc2868b8109021d02074cb75002e2dbc2c5800306062dbc24285b903ba00ac1fe80e9163e15142d380bd048e1844338827281d304a41e4858b00a610d44e287e7047a1c94006822504fe118a035c5870669011e3178b6c801b1c9407a806b008e00340e640b59f1a090c083409382b6211a02ec15b0951005e00b8b7507e609f2026c43b00ad01262b2826b05dd005e05a805d110e2dcc02480170126045c026803681b3142c06c40e3829a0cc206cc9e9110e1afc28081e10cde154c55481d10d1a034c1d085a30c921c2a026c30f16ea13042b2830707fe0ff421a84f1067a0cdc22c8027009a1d040b140b596ea05c42b240ad90ae2bf453787d480bb2dd4181856507fe0ff40ed8017012601243bd84c1060e15945b980e316ea0ff41ff80a50982126421a813d073a0cf422c8027040a013c22681ed08ae057402e404989820c0c0248386813f0ff41ff80a5060606ec21a82890602051402686d105b6027a030c595017e052a024c15b16ea005c0498061006e09c47618dfd0aca3dec1fe83ff014a0c0c77d80b51f563abc5b98d1703b237a40b980a702e210d41148589028a389c14a84a307ae1dec25a84dd03da1b443ae82771126203c01f84a9015a05c44f48887098215bc435817b0092055c338830103aa04ea056cf0f0b2a0a6402280bf1e2e3c0c01284bd1c0a37c414b812f1b3a00cc6d840a394e61d6a038c4a704863e3475785d71d6e002c02585951e720a6402280bf1e2e3c0c0a4884480c31dec26e8b21060612d45ba864b0782056c05a8093100e15947bd83fd07fe005c05284c11df617247d58b73028210d4192814503060184052836108ee055c18081d50d1a03a42ad80d880c3) (ReplayFast.packedGroup 6 0x1c68b81d91bd205cc053800d1d5e09c401a81171b3a0a5c2de849b16ee00043b18eb7054213b417c8055001a2ddc0de8019006e2014017866f15522dcc5ba830f038e00d44e981c50d0a04a440880b707fa0ecc2938b2110c2233446e840f023a22b401e40559d863eac0aa403d8286073201bc0071a2e07646f480a716e600d408b8d9d052e16f40068b770ec60004757817309360a8475b84ed05f203cc0178f39006e009409886b105363eac03c403796de2ddc1878128806b2dcc0178b75000e00340e282f7078a2ddc0e381c904ea20443c180b707fa00d46d88aa908ca19bc293886d00aa1ad201ac0071df609c468b81d91bd205cc757800d00322dcc0178b75006a389c14a8f8d04862ddc01e8ec309460f5c01b8f39014e04bc2de8763007e3eac0c08f7a80ab0ca40cf403d96ee0bdc13a80b707662c840e3881107fa016c3c1838b1bfa00d471383c502b63ce478781d9014e071415f83151ef60ca41b2808900fa037c06a819b1a5634fc0478df10b7a1d8c702803d0cde145a01ec1d902e63abc14a82a107ae36c40b5800b02fd00d6122818c805f2dd402a8019006e0f1423f807e803300642d7801280332dc417b8772800f001c5b9802f16ee16a420183ed006d003e77d803c800f2dd45b78b73005e001c041800d16ee2c7c2ea89e310d6271444388ad0392071c00785e90e821b2c2a3803501de0ff4180884d0a06229421a81d50cda167c1e281270ce625ca007c2711d5e345c0ec8de902e6029c5b78db1025e16f424d800d16e6001c017808316ee1d8c15081bd0386071c0e4808d1d861cc40bc8477163e01947bd85c31be237f47028e271f560cc425e8025028e00644d88b35167601744438b1f0baa271429e87eb0cbe102414180a30cce003c3ef405d9b3a02bc3f08747098e3c1402e8887163e008c2ab814f10ae0b5c1fc850b0145017677d805d01260a6402284db010d00667578d1703b237a40538b6f1b6204bc2de800d16e6001c017808316ee1d8c0de81c3038e07240468ec30e62389c6f88dfd1c0a12f4012814704e205cc24d82a102f2175423b8b1f00ca3dec2e18fab08b600644948efb05e601747818d9d012602bc14c87e1008a1d1c263815b025902365ba8b6f08ee2c7c0328b770baa221c4e284850b7211343a0848d07fa028c267805f0a820564091806d030a1f8c3f8822080cb17545b68a9300c9020e5b783ed16ed0206094849d0b71001e0038b730b522ddc5ba83f3005e01541f5803680ab02045ba400796ea0234048800d16ee06f45b98eaf16de345c0ec8db1025e37a405385bd0ec63b0c39881730106389c14a82a104e205e46fe8f3906063eac3c1839d074a01542e185891ef602545bb800d005e3ce40418e27011a02440de8b1f1f560c0c3c1805516de3dec2e189d71d5e345c0ec8db1025e37a405385bd0ec63b0c3988173052a0a8413881791bfa37c47028b73038a14f43f58a93022e0b24003835f1df614dc429803f0be6017420e80450d62024c7818025023e16d418840959b3a000405780250fc2051c02e841d008a1ac40498f031e0a3bec26381870e8e009c06e875c80ab3abc5b78d1703b236c4097800d1bd2029c2de87631d861cc40b98295054209c40bc81bd1bfa37c47028b7316da366c08b80af1df605f402a802500ba3c0c04986b1053601147bd409196de0fb45bb408d801a2ddc0e3808b96de05041fe85b8810700340178245031900be01785af002500be0068b7316e2022c0e080830b522dd444383c916e202e44e2884307ea013c29885e505d223e4017408b811605bc5b8408b8b5e004a043c15b017d020e2d78b6e81030f2423e807f85de0d4405980b707e901ee549884b07e10156138885c801b00345bb405196de1c9458f86770a761c64112830a802f21ac531400d8aca2dcc00b8303001a19542468b7507e629cc22784c51642028a023c477138a1f9c2c685d30c3e19cc0d587aa8083271429c804701fd00b639287890b3e014c14040118cd61c944e28b73183a2cec59a85f50fce03fc07380310c9e11bc336844f0f761d541f0400f891a18e2006c00d061e1492006c041002e0144016801116e616a45b78005001a147c2378b750aca12340638170801b003400b801116e601442d48b6f005a003c0028725163e1eec2b6805516ea05c42b2405196ea0fcc13e4011801e003400b802d00062dbc0288041100a04640348f3906063eac39287e700221ed4149401196e6090c7c682711d863abc6fe8d1703b2005c20f80eb005a000c0b084d90822126c2518b6f08d603f46d78f7b001e1f343458e271b3a203c057873102f201ec0018b6f155219bc5b982431f1a09c47618f7b1d5e03d412d863b1e7216fc008812080f70484695807f0cf101a64da89ab062501465ba83f304f9010601685d50f25003601680170e4a2dcc5ba87e7001e100c0208b1f079200345b7835d01fa2014337804905de11dc06d855c80832dcc00b802d16ea003c11e840300062dbc40281190cde03f432583030fce01444da89b101fe010411e81cd00560254555851d0b0e10a4030848d0ac9010609b84f3074a0102028c00316de19bc40283c106061c943428399016602dc35e83010656080402883dc80930bd405980b70a3a0c0443482010aa90036181823d00920f2439d87e7090a)) (q (ReplayFast.packedGroup 6 0x13642e3849b001a2ddc02c82a11d861cc40bc801305f6000c4438f39001e22144438b77000e004c3f3800d000214f416483930a6e1e0c2c3876e801f3adc01280ed001e274c42b8b050046134c44c87930c410016009800716de00145b98f7b0006345c0ec8db1025e00ec0018b1f0022028c333848d04922132008c009000621ac0088009001a345c0ec8b77000e107c02c8efb007e000c58f82711d5e37f407584d90b8e126c1508ec30e6205e400980ab02061e242cf840b1a561c9c2618075004a003c79c85d5008d004616b88e915561d04008401596ee0fb45b7401180220132001c0071d5e0034004801316ee345c0ec800302c20054064805904e2136407080e509360a84761873102f2032c000802501e63adc0768b731e1e030c77d8f031e2e056c78780171f56010a00bcb7507e61e5200ac015001a06f45bb401596e6005c7c6800904e23b0c7578d1703b2001c009800302c2136407085c70936128c0068b770ec61cc40bc8b6f0486005400681c316ed005600a8f3900062dbc3f381c50f2603347d5800102a9005600988050012001c2ea81190029005e31f8b74802b01a408a4013801a2dc40e18b768023221c02f400996ee004c004800700221f9c2c989d3001a2dcc5ba823d01ce06f40e38403018600e400a808a802700345bb81bd16ee0024003801100260c3c3c2855f0b26274c3f380e707820e640018b6f100a04645b980c3039a00ac19b8026802700245b98857000e2c1400685930022004c0018b6f16ee1f9c0e285d5086e274c0738433026e19bc0618693019e1ae427e81cd02ea2dd44da80970bd203e43d74013801a070c5bb401196e200340e18b7680132dd4004400b96da14f400387e7138a01ec0358828801300245b88b7700220034009840300162dcc0de8015800e1f9c00681c506ba201458f866f0092059a009cb77002200340408b6e80230024005801116e2001c09b866b0d2a1a4c28e86730062185c5b9401196de014c003848516ee100c015800d06a212340048b7116e6007c2ea89c500161f9c0e28b1f042e00b402881cd0a72010400882bd0cda118c33e862910120f3400b400b9f56001c0048b710fce389c5bb8efb001a07147578d1703b23c3c001815b16de058426c80e1052a002c5bb800905f6001c5b8800316de1f9c00681c50baa10dc4d889b516e60e0c1e881370d2a004c00a84fb042602dc027886d00ee1702009c00d16e62dbc2ea800708060e0c41a866f100a1f9c02089c5038a046455481a30a3a078c0f3806b0a5e150403088a302da12342f4852700ae2374239400b9e721a1420180bb016e3e3400a8b731ef6171c12180cd101e0004150800b07ae012a004cb7703860032003cb7500122dcc08b800d16ee070c00c8887138a22b45b885d5037a071c0e2830f0c7e004c003863f001200345bb81c316e200645b981530b8600bc08b8001004a3c3c68b81d91bd2029c6ce82970b7a1d8c7578eb709da04c401a8fab038e3dec0b98e27052a0a8409c80f30532011444884c7006636c459d81bd017a00743a086cb004e0ff40c4401d801a07145b9801916ee06f40e18b71001211ac01b8d2b022e0004012888710f2389c6fe8de90aae0cc447a801d0052026c0924013802600f44d8805516de2aa45bb866f100a140444388570aae1fcc4648527112a034202ac7af0e820ff409e8026807b2dbc5548b770cde14045b885d5094a246c03780d701a2149a01bc3a101b100d668b81d91bd2029c0048b73022e367414b85bd001a2ddc3b180011d5e3adc2768007005e009409881c316e200640a985c30c7e14040b98e27052a0a8409c80f3110e271445685d51e1e07147d585891ef60a640228891098e00cc6d8846b1552044c25783a10162246c03786e1078a34ac04480d303ca03245bb8007061e002400681c316e6054c71381bd1bfa37a405280bd0052350469f8105104e043c08681cb03da019a019c00916e6045c6ce8019110e2714456800d16ee070c5b888791c4e06f46fe8de91a2e02bc3f0809d0e8e34ac37380e2805f00240068b77038600645b9863f110e271442b81c5090a1d042ab83f90b321fcc4618035110e2dc443c85d5138a19f44dd891b03fa142c33680ad14be2c6c19c400996ea00245b7863f155200345bb81bd03862dc400c8b73110e27144568efb1a2e07646f481731d5e389c14a80a702c216f43b182a107ae001c78780330002002c07d8eb71b5e36740578fab1be219bc0ad8dfd1ef6010c78b8f0310aa042c0e8802f0b621e7c31d848d014100be5548de90fc201c43a385e901921d3c31d400996ee0bec6f4800d17a200240398fab005e0064443800d16ee070c5b885d5138a2dcc68b81d9015100be6f8800702b63c3c77d8d1703b237a40b98eaf001a2ddc0e18e27052a09c476184a307ae129c5b881bd1bfa029c3ab8e05101e00fc0218f171e06009400084bd019200ba004c63f001200d600c800d16ee070c5b88b3b090a2dcc44389c5115a17540e481c70b721d0424683fd099e150403688af117a231c428811b1076048a004c019001a2dcc31f848516ee221c4e288ad03862dc42ea81c9038e1d041a8848d07fa133c2a0806d115e230c45e88c710a2046c0918009107500be00c85d5110e27145b9853d0fd62a4c204401996e600bc1218f8d1e72) (q (ReplayFast.packedGroup 3 0x2dd400081c700060ff41434003800e070c5b8800316e60024280800508961b6407b4009800e2dd400081c700120ff4143400996da1cf4000400796ea001c1fe83ff050e0002003c4c1090d001639e800080070314000c00d000206f45bb40018026000c5bb8001100a001c3f3800d038a0014443888506ba147417a8274800b004c004800300022014003800d038a20b4435808512da0dea000c003000e2dbc0068b7700260bec5b98001003600842e18b6d001614f41588a930982109c3c982dd0b962044080806308e9000600a8b771f560bec0028b731ef600241388eaf000e107c68b81d91bfa03ac5b78db1025e) (ReplayFast.packedGroup 1 0x2f700020e9c28d400196ee001c5ba8001038e000c1fe82868007001c00081c7050e000c0038bd105f611d400082ab09fe0d3c1184003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404800000a00000800000200000000400001008a004000020040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404800000a00000800000200000000400001008a004000020040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404800000a00000800000200000000400001008a004000020040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 74, 85, 87, 91, 100, 122, 157, 183, 205, 207, 231, 234, 242] 0x404800000a00000800000200000000400001008a004000020040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j15.mp hpred)
