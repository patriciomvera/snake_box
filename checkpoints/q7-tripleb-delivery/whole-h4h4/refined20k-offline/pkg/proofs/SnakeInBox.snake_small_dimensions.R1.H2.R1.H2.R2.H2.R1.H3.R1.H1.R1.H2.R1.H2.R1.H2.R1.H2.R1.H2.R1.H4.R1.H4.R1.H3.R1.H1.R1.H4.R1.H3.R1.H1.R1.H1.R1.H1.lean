import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe214426811) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b21642b819) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13625449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d44c839)) (.fork (leaf 0xb215c29847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x133836))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d232462889)) (.fork (leaf 0xbe16c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x85)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1a61cc2b853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc5582b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1a2334658c5)) (.fork (leaf 0xe619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4d897) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e43a859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe615429843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021f43d85d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf616c1d81b)) (.fork (leaf 0x16629c51883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc558a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ae15c29847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x73066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d88a)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1642a845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61ac2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b21642b855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e27c4780f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c434831) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2c45688d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc658523e)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xae15429813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239454869)) (.fork (leaf 0x10117b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x340380600a113826048020) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3946686d)) (.fork (leaf 0x19226444809) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x5602c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbcd722e2)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea15429845) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f841) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ca354628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11a804)) (leaf 0x15e29c4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c437831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x19a3144684d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0xb615c29813) (leaf 0x122814))) (.fork (.fork (leaf 0x107131) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc588af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee15c23817) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x114a27)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xd619c31843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4d88f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1aa1d42a845) (leaf 0x124818))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18622c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a453889) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1131c7)) (.fork (leaf 0xc217c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e470881)) (.fork (leaf 0x1b22644b889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642b849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16224446889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1181d9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2e45a835)) (.fork (leaf 0xae15429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a472869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xe21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f821) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61742d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16625c49883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ae1642b853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19224444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe15c2781f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe616c29813) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043f879) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0x10613f) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c437869) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e42c839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc59837)) (.fork (leaf 0xb615c29843) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62ac51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee17c2b817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbfd782ee)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xba15426845)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61dc3a873) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2c45682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1bc33847) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc758723e)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2d44a835)) (.fork (leaf 0xe616c2a853) (leaf 0x121892))) (.fork (.fork (leaf 0x820c416811) (leaf 0x10e1e9)) (.fork (leaf 0x104a07) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15629451883) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2644a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be36c678cb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c63857)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x103145) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f821) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbdd742e6)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1aa1d42a853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb4d62234)) (leaf 0x1de2fc5782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21642b855) (leaf 0x12781e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0x1021c436831) (leaf 0x13583a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1a433863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe615c29843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021fc3783f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x10d1f7)) (.fork (leaf 0x13e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc31833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb0d5a2b2)) (leaf 0x1de2c45788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2344580d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f81f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac71863)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45a839)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18624c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20238460881)) (.fork (leaf 0x1b22644a889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21642b819) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61d439853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2b44682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x120810)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2d459835)) (.fork (leaf 0xb615c2a853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c234448851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16625449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xb215c29817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe616c29843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d638c6586b)) (.fork (leaf 0x2022043f87d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10113f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb255d2b8)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc69873)) (.fork (leaf 0x10e18d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1c61cc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12620c09803)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e434839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe615429813) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x1662ac51883) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045e8b1)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa25449815) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc5588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ae15c29817) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbf57723a)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220430841) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc7b8df)) (.fork (leaf 0x117197) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x10f1bd)) (.fork (leaf 0xc21642b849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b23544c859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2f4588ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xde19c31827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xda1341680d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d452835)) (.fork (leaf 0xb615429843) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x102a03) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1101a1) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xbe15c29817) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x102145) (leaf 0xf61cc2d853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x5b036)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc33857) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa15429845) (leaf 0x123896))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105139) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb4561234)) (leaf 0x1de2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e634c59873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3746684d)) (.fork (leaf 0x101163) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1322240c809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1a616c2b853) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0x1b616c2581b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ea3cc728e3)) (leaf 0x17e2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c658c3)) (.fork (leaf 0xd619c31823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f89b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1aa15422815) (leaf 0x124898))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14624c41803) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b232463889)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c470881)) (.fork (leaf 0x1422644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b21642b849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45282d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc8589310)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2d452895)) (.fork (leaf 0xe615c2a853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239464869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x10e1d1)) (.fork (leaf 0xe21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b61742d84b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16626c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ae17c2c857) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0x15226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbc5712e0)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043f861) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10813f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb355f2bc)) (leaf 0x1de2bc5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c437851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4781f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2dc59897)) (.fork (leaf 0xe616c2b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x104169) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15a29416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202304588a1)) (.fork (leaf 0x1b616c2981b) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2c4578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x134838))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe61ac33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc05792f0)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1742a845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14622c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xc217c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023fc70881)) (.fork (leaf 0x1422644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21842c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1141d9)) (.fork (leaf 0xee1d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622b44682d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758730c)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea2f45a835)) (.fork (leaf 0xb615429813) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1131e9)) (.fork (leaf 0x1021f43d86d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16629451883) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf617c2d81b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xae14c23817) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23bc758af)) (.fork (leaf 0x19623445883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10c145) (leaf 0xde1ac33863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x11d80a)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa15429815) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac3182b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca35462845)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b817) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb5563234)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xb215c2a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b45288d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3344684d)) (.fork (leaf 0xde1a433827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f88e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xe615c29813) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2644b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61cc29833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb155b2b4)) (leaf 0x1622bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xe619c31843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e88c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722d454839)) (.fork (leaf 0xbe1642b853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5)) (.fork (leaf 0x1b22844c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb956b236)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21e42c857) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12e25449883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb63fc87f704610dae3a98a2e86d31d24519436784520b421a9c7b116e61eca1a8c1e704690b4e1698acc859f0b3c566434f910221521a6c92504610d2e1ef8b3907b50d263f98ad286871cac56742d985b22b3219ec5a515a50cee1c1837d04450ce65658a9710410cde11d87eb0e3e1c6219aca8314dd0cc656682e504520b52197c23b0e3e1d3c38c432d85b22cbc169432b88de11ac1194329935e26dc56f431d92ba0c72191c9a713422b7a18fc423084a088a18ec96104690c6e08f812104650c4e2d08311883e10741114083958e12bc04180f2861f0f941f58232861b3df47c64287850e36f2185c2871b750c261438db886070a1c6db426984d2333a17fc26919990bde1348cca85e709a466442f184d2331a139c27319810ba61398cbe85cf09cc65e42c784e632ea162c273197109de13b8ca2858309dc65042bf84ee327a15dc27719390ae613b8c9a856f0a0c62142b585063102159c283187d0ac61418c3c855b09d4610427b84f63042155c27b181d09f613e8c02850b09f4600427197e60a141388be485530a145f04297958a1ac2052cac3014901665618058852b22bc56742938f762d843dc42918d9a2172147c41904450a362a6828b86c60f5a144c6ff0e022b7a02ac05500a2221c375409f813e088a143cdb1000236ca13fc9d913b608c213cc6af159509de64b823b193109ce65a8cb704df1cd4565426d994a2c5c653426b99a2334c0cbc1970e962b22134ccc30496331207fc0ff18d9002e0058c7d18da09ac0058281050631f41348c33188631540058c7f18ba319a135cc47161e3122134cc6d18522c0c615400b850e09b41418c45050230dc13f8c2704f6305c13c826b04de09cc13b826900163e2c7c48ba68017002c5da426984d22f0a13bc277179909ce1398bda84df09bc5f5426b84d62fea13cc279181109b6141828104ea09ec13e8c5918b631246218c33186a30ac6118c1118060a24138826d17c62f945ef8bd303062f42144cbf30dbe2fba143cc5d18d50a161428bcf046e2f42142c26d17a50a0e61c824118750a0613a827f184909d6140828304ea09c41368bf517ee2fbc5f18be517be2f4c0c08bd0850709f4602428184f6304a13fc27f04fa09e4603427f84f6305213ecbfd00062ffa13dcc0b0472303213cc26b04ea2fe2135c26f04d62fa2137c27304de2f62139c27704e62f2a13bc27704f23e247c38ba484f3002c5d9427784d22f0213ac26b04e22f9a135c26f04d62f5a137c27304de2f22139c27304ea3e1c7c28ba284eb002c5d8427384d22efa138c26b04da2f52135c26f04d62f1a137c26f04e23e147c18ba084e3002c5d7426f84d22ef2136c26b178a09b41378f811efe2e72137c00b175509b61348bb884d709ac1368f831f022e7a136c00b175909ae5dd826995862eda005cabf175100260048b5b0015099e0048b590015096e0048b570015093e0048b55001509360048b4d0015001e0048b33001500160028aef000d092e0028aed000d09060028aeb000d000e0028ae9000d00060008ae7000508ee0008ae5000508e60008ae3000508de0008ae1000508d65628ac115b508ce5618abf15b108c65608ac515ad088e55f8ac315a90886559800a843f2ab4005421d954a002a10dcaa30015081652d800a83f3272400541f7938e002a0f4c9c50015079e461800683c3230400341cd917a001a0e5c8bb000d072644d8002838f225c00541c3912a002a0e0c73b000d06fe39c8006837b1c5400141bb8d7e001a0dcc6bd000d06de35d8006836b1ae400341b38d6e001a0d7c6b5000d06b6344800283571a0c00141a38d02000a0cec679000d066633b8006832319cc00341838c9a000a0c0c64b000505fe0038649000905f60038647000905ee0038645000905e60038641000905de001863f000105d6001863d000105ce001863b000105c60018639000105be0018637000105b60018635000105ae0048629001505a600486270015059600486250015058e00486230015057e30e800882af184c004414d8bca00220a5c5e1001105262ef8008828f15bc00441458ad200220a1c4d1001105061bc8004827f0ddc002413d86ea0012094c373000904761b8800482230dbc002410f86da0012086c3690009042e1b3800482130cf400040ef86760002071c3390001038619b800081bf0cd400040d98662002206ac32f001102f6196800881770cac00440b98302001205bc17f000902d60be8004816705ec00240b182f20012057c177000902b60ba8004815705cc00240a382e20012050c16f0009027e0a68000813705240004099828e000204ac145000102460a18000811702f4002408981760012042c0b9000901fe05b800480f302d400240778166001203ac0b1000901ce057800480e302b4002406d81560012035c079000101a6039800080cf01c4000406580da0012031c06b00090186034800480bf019c002405d80ca0012027c063000900ce03080048063017c002402f80ba0012016c033000100ae0188000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x128c6eb42f389723792173cdef1be50a1e14382e70abe3682173c4bd1b5d0b1e18582c70abe367a163c4bd1b590aee18482bb0abe367215dc4bd1b550ac618182b10abe366a158c4bd1b510aae15582f7019232b417342ab84d63362154c2a905e60b1c15d8caa855309ac66b42858562125425282ab050a0aa425f4621808e2b1a26ec4dd15a1187e74e89a91d3510264af895b08120c72189cad30b960c4a2a9ce711ce6121c2a9461d84721a3c345461b84721a4c345461992ca124a03dc239010201ea30bcacd110214ca291cad10b96148a280cad114ae0d8c28043c984760f220a7c23b0336059c0a7432189a60c8230ac4611676118a309c07f00da117a308c0710112117a2d5c4651602117a16ac99516d626720eacacd07a62c8416a41d39592074c58a81d48b4b2b4c2d58b2f0b4902fe12080be8b5316a456945a18b422b4a27bc4f715a1183e4138aca8c1b001c44c460b8f1a2b22304c0011141181e4f98ace8c0b096c553426784ce18522fdc0f7158d17de42b8acc8beb214c56645f184821b0a052c27901490cfe000833e852f09e414b44d58476053a126c24d09a917be11c807a81e303c456340fb81f62b1a079c0f3158d03d607a8ac681f303e456345eb846e00d21bdc00506f5179e27c8ad08bcb140456844ff89fe2b4227ec4fd15a107660ec8ac88bc7074c564406f800601ba0e7c1cf1591075e0eb8ac88bc308ec38c4333800e0cca2efc9f7159d176e3c48ac88bb31e2c56445d58f0a2b222e9c9f9159d17461338aae8b9f29cc569400980122ad22e6ca6d15a5172642c8acc8b8727bc56745bd94ea2b4a2ddca7115a516e65378ad28b47168c56945a785aa2b3216bc2d715990cb61968acc8b3308e4345459190aa2b322bac85115990afe004862084fb14142858adc81930afc0648c8b191a320c6408c5d158e049c6368c7118c209f4159cc470da23122064c2b318da15d45638c5d18c209f462380c9189107460e88ac88b1734143e28d068b132b1c063812501e915fe4b3896f15bd12fe25f8bf085670acc63a442f885e3d422bbc42f1e9d15d61598c76894b129460e4495892a30b22b9c04300ca0eda2b8ca3514760dba2b7cf2b1e5a156c568456d8aae152456e43ed9c460fb4712456b84821a544b986c28ad3355c4198d588acf39c44b18e728acb355c41a8d5882230ed408883b68ac71f4c1098235000a08ca2afcd9709a636522a9c96915bd15464108aca8a77220442845338d9a2142296c55115a1148e1b185008a3f0ef457883b88a2f21f456545158646266227dca55144d13ce4af895b15bd13c634b84ed958e03ec57880f689d715540c5853489d31d3c3ab823089a7222c56544d1959a0bac1e942d1959a0bac16884cf847e08f411144cd8d5a1baa1c6c38d15a5132e0ca83d287f32b240ad82f503a10d0e337867107b90ad63b3876904610ab627d8ad0850715642294281846e195213bc7630eb608c20adc15b06862b2213ac915122208c2139ca3d13a611c2136ce2307f23892134c9971722264a07fc9a513520cec209400b84da132c134827304f632cc13b82b5055a002c13a82810506324c6408c95188e317407f8c47190230640728ac681ff308461a80ff1892320c36b8c2a81ff310c6188c4118ae319c07f8c78855b0ab46288c5d18c90ad662e82b518ce31ec0058c94899709ac66e426d99e233bc2658cdf04da3382265c27b195e0ba417f82c184d6336a13dc2c109960acc63d827b056a31a2265cc91056631d46368c8f19062c4c64042b384f63174632427d84e2313213dc271055a314a138c2b30996133413d827d097e09c2266c4a5183d132e24a8c2e897f2fbc3388bec897b368c0038da48973377c0028de0896f3aac2638eac896712cc5678f2114963c8a259cac91e421514791442f959e3d342178f4a894f3db41338f6e856f3dd40048f76856b0ab462b82b7092a0a0461942ad856a129c25282ac894f125461844a598322b1c0478c1a84d733441358acd0ed6334a251cdd315a20d946e844a1810e2b1a153cd57054e356224acc2904f230aa249c8ab1285124651f8a2c891f3c042848f0289172b3c4fa8b8713ed06ee0da81bb0dd9121e73889711ce510565698a6d172629ca147c415051d097e036807304bd1216045807f04bd11c65148b7b146111662178ace88ab169c569445386c613da227cac9032a14f40e94439939e274411844378f0e2b22218c4c500a20f5a0cbc1970eaa2b32217ca810b722b4a17cc86b05f22b22216c5370a722b7210fc86310ce2b1c564804501e907e6564818b159205640fd81d6838707e40e1821f15bd10a606580cf0445109e26383e0884329f449d4419927e2e1c4a041b38dde06cc3754413861e0eda207c9f1159d103604680f2881725b44b9823488131f3456f440384be2be41314401959a0c541ffc18706590ff61ad847b08b90d36493834c87f72b3443f87f310ad0f566858d2086df2a3c1b743d385a22b321e4c7210e31093e79a824f1e6d0d460da8350878b39c42388e728787101c2d243bf9c8e39621d6ceb9049a3aea1c8cf5707210e9626b85a087472d1c2d4439990522b2a1b8c3711ec10e461b88f5e871b16ac59585a086f31bc45af86f286ef15341ee43758b6e169a1b9c7bf0f862b7a1b8cf5b04b63d721b7ca9515bd)) (q (ReplayFast.packedGroup 6 0xaac005478f8406337a310cec70d6a3b22186cca502b6329a142c2850c420c323c6cf6b056d1e2e13d80c88b331b1c353859885a72b34062831505a50146062819300a11e260ca87878a9a14d235bc6cb0cda1ada3c2c58b19c11e0e56883630f03153427b477b83261d323bcc69512e624e201bc049006e17aa141c28315a115765048a070469153e2ae854f1455100656680c508011dd6309861101f51dce11882770ed91dbe26389b908c91db6365866d05011dae2ae854f14611d5e1ad846b0b551d56641812719011d4636386cb04610146028874c8e9f273453b474d807217aa0c1c18303021baa0c8c6f103221baa38dca970bae119237dca49159d024e1af833e80fb024c03e46f98df61be456f41af835e1c6a3a5c7bd0e621eea3a0c4f709fe0d6c05b82328c8f390c72b8e690c8d0fce1f98232836f1ef411a41af836e06bc376473f9aae20dc6ac45518d4e1542138cc5d04e11cf6186804705091cee7018e168e7334143eb8d068bf73c045048f0280bb17ec02e80f2840734141018d06890339c42408e728e6f2b441568b3909fd1cd676f8ef48e5b34143e98d068e5734b469a472586c6172c232471f9aae20e46ac440b9ce2102c739470b826608ca0dcc943037224ea1c7c36109ed089e1ca838f04450896112822704450b4e56682eb030e0b4a177cd050f96341a170c2ef05c22b7233ec31b01e9191e323867d0c923a4c325830b0e151c4e41587128e3706ec49f46978d2e03ca38ccc8319021c5e098813704651c562f082308e2720c456f47119caa17be7348e7e80fb01f42f745d59b7e0a546e0419d8baa06742ec470f9472290456f470d89d228a2385c64f1da61bfc384cee30e033be478546ff8cb212dc1b8862505820e4417f4401959a0bac20046f3905e08d2374c31715b91b9e69a8d4a8dbf2704356866f0dd5070620781c10ba51b6e5658731105a183a36ccacd05c20c1419640d1819a034411146d7808a0ed235dc2310d760a02361c5cb0bae1732360c8630e8a217209dcac902221a342f14139827604e456e46bf8ec206542ba46bd8aea2dd42fb46bb8eba1d6411846b9914622c430446b78cb60a0235ac9dd15a6138e2718ad08d6727341c685cb15a11ac60aa816709a91abe3af8a55144d1aa63488a8b0cf722b433d41e18bbe078420746a590c61d4c42e461d8d3a187226ec4dd09ae2b3c53f85b88713010c0e941a5871203440d2440d958e0bd420646a1868a0cfa34fc361067d025604c80950b411a6e43f8aca8d332b1c17a808101e506360c3818d0ae90c0617583010bed1a4e27084df04451a3e0e78b1d03a11a360fd81ff04651a2e43c886105211a2656482f502aa0742343cad314fa27342dc41a5807606942f546858d8a1662341c9d513ae08c2340c8b50c1119fe4d489a5158e14f402283b68cfb39fc74083c51cca3924728467b934a24ea33ccac701f62bec07a46779db63bc2184cecd1d420c2233ace771d1519ce7268e668ccf393473046639c5238fa330cdff1c250b9e6ff8e1885630ac4173465d9aba35ca313cd5d1af112e625c8d468c4734c46a345dd9a623532178c2f11a4109ae1358cfc8ac7339467e455f84d633da25fcce519ed12f625e855f1abd12f625c84bf1a9112e625c84bd1a6512e617884b91a450bc616282f11a190b1613582c519f109ae15c826b19cd00d6007800d046e014419d80348ac31f2c105856289672b343ae88810d922142253c8910d650aa652c8a0e8433158410c405b8ac2016a053c5dd014d09c61388c71055212cc64442b984e20ae42538c72885f188c217424f849e189a32cc6230c4d195677f8f108ca73bf478846519dfe3c3a327cefd1e1d193676a8ee88c973b5477346499d2e1252323ce6f1d0919167368e848c8739bc74146419cda3a0a31fce471cb518f670f8e348c77388471a46399c4238da31bc3031c150a1e6bf82868c6b360414346339aa635a2318cd551ad518be6948d3c8c5b34ac69f400b80163462315c00b1a2d09c63158271189d18ae6258c62856f3d9415b42ff9ec60ada174cf651ed10b067b18f688193032468042ab819233fa005c0c90016340a13dc2ab19d1032631582c105fe0ba4064827b196118ae1558cec8c530aac67542b79ece0ada1b8cf5906e110be7a4842e8c4f3d1c21745779e8a15da312cf430aed093e78f824e8c473c7412744a59e36129225bcf190949128e78a84a2892b3aa424a430b9d4e0c2a1d6cea5075a12dc75943ad875a3b02181cdcf06050bde6e682f685e7372417942e79b8a0b9a143cd93050d0b1e6c882c68577363415d42b19b120ac22afcd45097f34bc25ecd1f09733424178ccf5058b09ac67142b9990e0aa2135c4b304d60bc41628ca9190a0ae2135c26b19a912ce63784a79896317a142cbdf05090c365ee8284856f0c3415b84a71ee50ade15b8f7a861b0c3425984a71ee112ce15b8f78849f093c79984b31e51093e1278f3c894b129479884b31e4d12961278f3a8947128c79784b31e49128e1278f38892b125425b8eb6892b0eb4762430b861612dc75a430b875a3b0a184c309096e3ac2184c3ad1d7d0c0e181830909463772184c4b91bd50c0e6f78df885ef0bdc18184a31bb50c0e25c8de885ef37bc6fb42f385e60bdc2518dd885ef12e46f342f39bde37d2173c2e705e6) (q (ReplayFast.packedGroup 6 0x1f4617b8e068f9b102c3e887cd0aa5229e2ad8ad085fb0bf456347418e822b4244ec439114d024e00a80928f1705d444e460993b20a5430447478f162b3a359c6b50d651ade3a386b690db2b441b1855b09ed1f963f286910d091ac60c286b0824b137c0924361870e13641b0477b9e023c0c247886c859f0b3c56646bd819e1dea2a8c551159513e635e8acc821b2b44086813f09f1158e3148562917f134c43f832c917b2b3c53e81e091772a0c2dd48b989b2136c11148b789ae2b42185ce93061522ce33787b09163014c2f548af8a86099a453c23104ee1ccc3ee872281271a4c04948a5939a29f42de4637921a18da391c7230bc1223654485d08c6f09fc54186368c970b9413046378fc2118207cc0f9161203c22cac88d159d161e260849e894310e423842f98c6e192a12fcb4b122e128417c8ac904be16544cc84c70afa2c5403f806d0b0e26e422e836315a1208e162882307aa080c67944a18b2a15f412f82f915922c5403b89a909421aaa17cc2f91696245c2c385950afa264c26389b9158e0b94036807f08ba0d8c568406d80da01cc1304897958e021c27648219cf60eb64108e8f07590be65a585950afa161c44b8acb122e2284563808705f209840398993098e26e422e836315a1227e3d18574912f1d4c56647d793fe3c0a03fc07f0116098203bc077010a09820dbc7c1036d1e8e3f887ef04610be6566808b04c20be444b46559dae383c3d183ed1c2e39147168e551c8639a47288e7f1cca3a4c73d830b1d1e207c1d68ee3104219523c6c021003e1c6456346559dae3b7c77d86550cb20dc43c683910c4a1f5c25b4485937a264a12fc595113e131c2be848504be161c4dc845d06c62b42451ca870ba1228656682f91141227e44f8b4b04d122862c88b810be9227e2be8595113e15f42ca807904ba22841728ac691431b34566489f88062b1a44ec439113722a430446759c462d0c71243098cea0c2244ccacd0e8a21f42e44897959a16442fa8b811595225656985a3169216a2449c9bd0dd5075e56481d915e6075a448c18f0326088a447c277144d22363948a3f081d222e09e82329077097403c826285732b1c62e82b88e130aac6bd863d058e0efc17b86411c0e18dc70d864b1c62193c72286591caa0dc4734878d1cfe0e447498625061612dc40f87088d572b1c02282f501e113fe2db85ac821f13dc08784fe8acb293c52984f286732b2c35587f9067110466ab8d590aca20ec56f412588220d141be80928247048c092827d063522166b38d411a95220e1c0828c859f0b5c58482ce90f70f7459b83da90ef244c3d24873844610a42f548718e7e1c7c11a486d8a1e2b721a7c2fd05ca0d3c566486b95920bac2f1486780be018c0784211841a084456e485b8182030c111485989562b7242bc1110ae608ca42ac81f1dc516ae1b185aa90a7144456848518daa1b4c118484f82b6170a230ca9714ed117e2308b3708bd21164228ace811f023c563484b959214f442048478aba000c11948458c0e2dbc2e94843800611ec1194841808a0742209c3810825059e0b384f6907f0104332483d95a2057426a80b3055920e60aa82f504b90fde1fb8adc906b0104119483382460cca418c0f300ee03d2105cd051a0e082c1098232815f074405785e2816309740588260905309bc15648278246049456e415382a6057426a4361880a0d84350473d828208ca37fc8810d81191e30085b88c4300f40c981d0857309c415c875518d9187e1d98b3f0775157e4de86cd1325120e4d484c7090626721a7c6cd069d0c36125823485e30c346798ac70e7a31742af83d50f0a0bc22b7c56f0c3e18847198e451c5a191a324c56f0dfd10be2b7842e8c6f187c32443098c42187c18444a38ade128a1d6c61f075918a618686288563175415842f38baa0bca17bc5d505ed0aae2ea8636850b0c34155427b861a09ea135c285061a09aa064c30d019112e6186828509712096142830d0abd12f6142830d097a35ca411c30d050a0bc2162c30d050a0b1215cc30d050a0ae2138c30d050a09c2317c00b0c5d18b6005862c8cb315bc32c424f8ade093a252c56f094912de2b784b68c9b1884326464b8c42192a185c61f0615125630f8e99092920863108ed0903f1884769481d8d8e249c4c9419f86c2116a0cdc19b033e088a29dc53b1599182e118860b114a24ea40dc1a70352088a27dc76509f5206651a8a3b15bd205e26389b9102b0d8c22d424d8f52093456e481191021d7c42e436586ca2b42407c93d170a24fa305c919123608c223ec47d023a08ca21bcac90c162dbc21b4809807603ca403cd57054a356223ec47508fa2b72401c3eb00820eea1c2c3850716088a400c7f315951ffe56682e503a91fee566818f09a11fb60ad872904c91fae097812d08591fa656687f3159a0fec43f8b7510a11f8e44087ba8f171a0c3c582308faf3c347768ef48f7f3c042ae8f028f6f0a1418682c50b160f523d6c9a90952266a3d4c3e707d22b723d3c30f06b20f823d2c9a51329199656380f515f203e232bc6650cae0a02206cac7008a12bc20647a387da38c22a8c87f0fe215423cfc51315a11e6e2dc88170b79015602a85ea8f2b131c4de83d68f2728f4518479182aa09923c5cacf14fa18ae454840e80170c34315879119e61e3c3c5800a8f23) (ReplayFast.packedGroup 6 0x131c4de836309b6099432584590df60d8c4e6831301221e0237dca330bbe140449c88670c11187e36780d304d1182601883d889b7113c37f44d9934a21dc16a89170b41113e3ed8aca882b175c2e587f515a6244c20a85bb17362b3a099c1330bae172c3fa88008267022407480e7019e032c16182bd059a0abc1648acf0266136c35a869308d6136422744db85920abc16682bd0586032c06780e701d204cc5678ac9011204741b18443088a08ca26ccac901d2039c47c8a3d03a202bc2f1885701320424214446b89b61364214444f92261a1c4268a28827b02bc059875f11f604f42f3444581662b24222815903b1111605182ac88872b2403085e3089e15144e6847087fb27343c940b3816e02cc0ec413d814602840ec411d88d6047409e847b14fa244c1fe861f076615144e6847087fb22b43044133959202240a18ad30d2616842d48313088a10fc5a289170882110c22c814b02a204cc56788ad134a250c0dc83fd046601842f181d90df602444278847055904ce4428ac9026601842f181570a822b742ab82be910b08cc0a0811d027a187c1d985450ebe1404515415182ba054426a480195a6244c20a85bb17362b3a3fac5cb10022b4a33ac6751c1d1e6e5688f530bae3d52316c22b1a4e18b2152cd5111090a8615282a1046508ae68d8d1d035b08ac56687f5159506ae0d681ab12791c1e42a8ef88cbb1974143454787021ea456e854707c110f6195840708791c166418c810e0e1c1456f46e185660ae2357c9a50cfb09d416a464d8fa2386a31acacf147a174a14dc30f05361ea2304c9a51285178641381390ddd132e047808d1279129e30188d282cf2b44349836302cd126e349814e89331d9c2f0438b959a0b8c566822909950c3623d896d06190aee14b8d611aed06d60da89550d5e223c56682bb124e0e2c56342bb836a223c36382ba8717034c15442c78b3e165c1e942bb94aa289c3b181b51596223c47586af06da249c5668ac9158e0bac49b804501e6023c2cc42b1959a08a430188c885531d4424242978c9a0aea143c64d0561091632682c6843b193431a41e58c9a0a1a0dfcac7015e19f20dac17702e227643578acd137a11c452a88eb09f6091456381bf15920bac47c849903a2056c057886b036a27642388a3d159d06fe06988de836b2b3456382eb11f200040da84a910620e2c42b41b5959a2b1c175866f11f224944ec817514aa0b5424289510dc203d4079883100c2023c119800512ae256414a811d0252182456788b5134229f451a893d0c0e06d410e856112ea25dc4bc82a9094e282c14b81bf0f361ecc0f2832c89332b1c0228ac887170e2c24c849b11c1091612289bd124a26a44ce84a9158d091633789bd13b211c447c8a5511d62b243578acd02ee13ec4928171158e0bac4918ac713b229544758ac9008a27642388ac70d5e2b340698a5511d62b2417588f909f621ac079883103a202bc12283d30932215c51e8ace9247248c46f804510d603cc41881d1015e03d40308233000a25644ab829502b6023c1228acf05b229f426981e5020a24f430386ed037623c42b0895a92af2b1c022895692b706fc3d945bd8bae172c2de4959868e255e1f283b2861b0c34119495582e6276c447495394aa09dc51949519352244c16a494f95a20d8c29180ad09ed16ce566822905ca2322133c5b304cd223e52a888e9297131c3b7807511151d6656687590c2d1c263268d3b0c62353c143872b0e11118648f8460929301a4035845a928f26e4134407588ca01d422d49458b96175c2e7433595a6244c19a472393a21c8a4a0c22f083e027403d493f8ace3972395cd65110a15a4395425d88b229fc12e493990a61e7c1194937935212a448989948fb334143ec8d06908f1e7c42346df910e1b7a1f9c5b504cd09b67118e2504da0fca296c7bb0f7219c429683d690d321844348ade8cd719ac3e087b4926b001411a49318fce1bfa423c853108d02a603b889680b7021c07e405980b2016c054492f95a21e042a6892d815a17923c0c78115a11d0e0b781730e861c84399868292570b8c41d4923934a0b5248ec3e115ea0f72487c55900ae0f5a483cac705ca2416563811f112d2166258885892071b2c46748fb914e146451748f98a8a2b3c51f8ac891eb2b4c4e688d08c9b361417e8d828193193406488f319f503260648d1291e734146838b2719e51c5671d89171c711a0e341871491e31bf4381823491df00cc01781d891db273456746c9958e0b94418435586aa0cfa362c6c50d9208c20fec20103fa2b72475ca3116ee289a474cd0f0b162392473ce691df239fc185885491cb33842b18ac91a1e34441018cf3097d238e4d4893e91c32b34171822507a5237e368834d1325237613b87b091b70eb473d8e7d0ace397433348d9959a0b9421483d28e4f2b243de87270bb1235e131883b016a0c3a46ac08d04b9234e56682e501a60f4a468c913118d233e48f89b9132523366ab82a11ab1232e263888291932b341e98b0d05ad231e53e85d4918b21fc2ba44e395a2172c27182828e1b28fc38646318c62353c6a048c3934a244c4cf481f84520b6a2eacad30b722e0c2de449598da0acc13842f3892a175215dc2bb05e50a161428d128c9b032468a45d5903e1932181c81f1dc90bde17b85d506063832460c2f71c11)))) (q (q (ReplayFast.packedGroup 6 0x198a199c7150c7d0bc638a83be84d70acc13542cd856608ac25c42c985662092162c2b3045612f2161c2b3058909c61598270857b08ac1ea42af845618ba005c22b001634a469f425d8f360dc2129c79b0721093638a8e42843708ac6934213845634920aec7151c8904ce41686f2823b00f401a40ed959205640eb80b504c503ae161869b0ae903a649c82410ab902e6569838d045a0c4204cc04501e101e60ad86071732213a02cc09906c6016406980cf01960b0c15e82cd055e0b2436780b90a9a01e405c854d01320d8c06986cf01d603b41c0808704d226f4213892f061d01e65698313112a10542e585a104d2245c26389950702220c4d48787023a109c338853d0a7214dc1f383a707ca2b240788753110203a430f886d0a0220f40b3826f029208cc2968add00f204ca074c78302ce03a2099c7c5066503b607686cf126d04762638427009e0a32076c0b90a9a02641b1805901a60b3415782c90d9e0e043c38269137a03c41d3842681d72b3c2e587f50859039601783e2817302645678059018a125463680cf01a60b0c15e82cd055e0b2436780e50626273405c87f514fa251205ccacf0586033c16680990d9e0b2415782bd01a6032c0628c6d092a01640728313139a053c467842906c602e456782c3019e0b3404c86cf05920abc15e80d301960314636849500b2039418989cd029e2b244678363062216b413484c7137a1dbc19d8045126e01d408e80f102660c3c119825302b902e610980ed01d629f410d8a29109a1da43b380b884372b2447c8a3d015e21ac19d83b510ae038c3094213939a053c5648045126e03c20aec8ef07bd053e51f8753145103be47c85e281cb0394077875302aa2b22077c09101de28a451f81551591039611582b30f361c5411d8f13190218a40648d270c5a3a1c0a784d519e609bc28b815d159635043af8cfb11d2349469d86311a9e1cac10e844308e228ac4e689cf0ab629545278a531dda2b4c7a088951c1e172c29181490b42187c48b8b4704d23b5c4ca8e4905e2131c4d989b9135226944d38d371cba37ec2088d4b07da0aac6b0863d1afa0efc12287d11c3638c47228e551cd2191417c80e50ebe2b2c02380450eda1dcc56487a30aa21a9c4088399043621a2072c0f1011e03943ed87a31a5a19b431187e30c4e0a5c7018e170caa15bc2fd87cc81cb273c3af88110b3210e43b9866d0fc61dc456481d103b2150c2a08213041e2b74126847501c903be1b189cd17322b4c2e584f70ab61d7c51540e588e608ca04ccacf019e032c16182af05921ad4349846b15a6026406780cb0d262b4c56780e5124e1ff434340e581de042400080cf01961a4c569846b0d6a2b3c36782b50e1a03545148ac911f224dc36b4099885208ec04c80e515a60abc16480eb14fa09744938925056a1c3421f8a2884bb16e44268a2911f228fc0e840e584ba110c0728a28888723e451f8841159110fe47c81d0885b2b4c4898686882b2b4c2e585a1122e1212156c9bd132d055e14e8adc829b19bc52a87b4827b189c14b40e984de1ec2073c8f914510396426876901730d342dc40ab967a0eca02cc0ab01ce031406980cf01960b0c16682af05921b3c05c80590592034c07380b90d9e03a45678acb01ca244c53e87f30e9e1d7c345813c80b32b4c2e586930b420c4c567869302ae112c0388917090a0d8c2e5875f029a2e6441e830f00b2156c515405980e2059c1ec80a50ce200c402c414d8b961d7c513847110da23e451f814c82af0d8c2e5814b04d1053604881d08297131c4dc845c827b27344c98471136615c2074c0d312262b3c53e80b9139a16f4367836310ee02ac07480e7019e032c15782c908520cec09e89cd0ebe28fc514413d8886052c0a380af11f204f20a5ca7d139a01c456587f311ea1184188845e828f08cc1878341077504ce4898acf14fa27342de844481cb27343af8a2911f21a2206aca3d139a28a205ccacb017215342358881019e0b0c15e82cd05921b3c09980b906c6153423580c511021b3c3f980d504f201c41c08acf12260394343894f061e0d0c21386ea82672b4c18988950b960e0429a861f02ae0d8c0a985b10a6e1fac18783e10686109c26185e081cb175c2e58a7d0b7503563f983630156034c3678269098e26e430a845d122e16342eb86c30b762e6c56740b981a61b3c4de8268815704cc3a980ab0d6a11ac5678a3f145102ae56786cf05920b3416180d3019e105415681330a9a10fc0a38a3f0156157c492892712a502ae156854d01ca10541b180d5029602ac05c850281ab0b2415682cd0a9a0e0429a836301ca03540a6814307c2130c216444190fe1f6c352443f8b420c4c21f89170882054c242814b07020f82156c14702661d4c5678a3f1451051e07280d5029a105406980cf05860af416682c9159e27340a385a1122e157a0a3c3630112050c4e68ad30b4216a418985b5087e054c2b68523057e050456e8233028e18220a5c08900c6222a072c415026602240a180e5019e0b0c16682af05921b3c5678753147e136c440814b0266136c5678a3f0d6a11c20a5c44f04ca192c514814b139a2b4c2d083130b6a11040a9809109ee0ab40a0870b0ad9187e26182be889f113c35244db8d9e04cc3a9854d08d62b3c51f82af059a0b0c06780e5082a1fb404480e90c3e) (q (ReplayFast.packedGroup 6 0x3c0a3a1ca970e9d129e4538415078209a43b186c70871126e33487b48783229c51882d50a8a26a41e041678026003c0b340eb8d9e06b4075423d847a004c24d4333959a08a425342f782ee1fdc3a1421d843a0bda0f2c1e505ed0aae10e82aa85d30794155425d84ba0ba2160c25d058105760ae8332850b057472a421b850a086a064c0c9043509166be82448427344410945d78bae2b4207fc24101fe06e2296c2930a591bfe4dc894a8d8b1b1456646f38dfe2b322aec7530ab903de17e80f68a6714cc56643c387862b4a29dc53b159912f648584bc8c5b1b344984599937a232a26dc1710f1510964688ad2884724542cc40c38fba136a01ac0c3006901e603c8ace818303044a040db959a08a417185a101b61094211862c81af064c06b42c58ebe1eda0c4cc8319021bcc38c4185831206141114287858a0a1a3f1c87d0fbf1f6c42e47cb82b6075a3dbc87d0fb615d209ecd6102791e6e5678a3d115a103a340c9a51372266216bcacd05c608a416b4551937215421dfc37f0d020efa1c8c64f07211e4e15e85dc883326a425784188f0322441684771934a26723a6c9b90ea2266239ec30f077516f64f185bc8bd70df42f5471182ba1c4418545f191ca084a2bfc57f0be10936717824c8adf180c2b745178ebe145a2f0c3630bc11c8e566871589be1384448847e8e17022c22e411d898a029a06bc0d702391c264d089b113391c0615a86fe862b0c5416d46ff8fb61b1212dc25b104d1b1636288c48df71a9c3f246f3800a23c236bc1d902b6103a316c89107a514ce43f853286070c0c77c456f89760dfc2b745259bf6383c1f6837089df000416844958b820cf223fcacd08521342052c0a51595057e20a8ace814b0294453875f02bd06f64d28994814b06f456488a7159a125405287650326063c5678a3d08fe2734517447f947a2b4c18886b3145d11de7388e7308ee11fc56e40a5959a125456482e3014a0f4c11488f5159d029656788f515a212540de80a509dd111656985cb088913be4d286d113290e561ca8050892b125447a8ace892f0c1c16c4495837a2694566860305a9057e20a8ace81bb35ec12240a595922b34171822905ae057c05240db95a6125c06d80dd0d260e321c4cac90d0e0e2425c40a58ab212ec05243cd9e0224e478143bf808a14920cfc5cb04460c440cf41bd959e06f4453875f082906f61df81bd079a2b1a154c9cd036906f645388f9159e125447c88a7037a1d9451541bd959a08a456788f9077e2b1c45384a7146210540de89cf0551125656989cd14610efe1df8acb0c4a2b3a1e5cd0f04250f061e083b4877f229c1df8765159e10521dfcacd04522b1c56884a707960efa20aca2b1732289a1e5c229159201141718689015e0f2c1888325019601f418786d707650f2e0678414877f2b4456386f31a822b2c5668229094e3a1c2e58ce104f60fb42ab8e0f15920b8c6b78dfb0192229c78988f90a862b3c76b83cb092a03144a0832502aa112c0a881d709de1a1c7768f010566239410983bf139a28c224ac3cb15923b5c567854311f22b4456386f31a822b2c5668229094e3a1c2e583ed0aae383c02282e31ade37ec670827b0192229c789849511ca084c37d832502aa112c0a881d709de1a1c7768f01077e273451843bf9cba086c3168f4107860efa37dc0cb0d3226a416a43cb95922b1c5668229094e033c1c1874d07960ef44d482d48de72b3411484a71592011417184e109be2364214858f0de623e405784150d2601f418783b30dad1bce35a88a714611b5e4d482d48d0323e44768a2e8c4b2b4c4e688c6864b0cec04942b188d62082053c41f0d01029656682290b960d8c56482e3082e180c1bf82b108b601d41e9894901ba029404980a702aa0c9431243c38b6e0f0a348c5611a0d1666348859881270c4404982228d8738b412643d1808a21aa1e0c3c107650f361e683d10a3d1a6e25f82bc8d1701cc045845e882b0e0c20a45998fbe1662343ce711ce612e423f847704210dee1f2837a8d03027422d4577857a34da251c2bd0c450c367388e7309020c32129c4a30aee094a331ce051c2d0c364b9830c8cab385c325ce650c9338b41268e508c6b22b431a463f95920b8c0c381d68c5f0a8400288708c4f3414683820b0482113a312c8c905ae075c05d83208c43188456443bf9c920efa14bcd77052d185615e8d371a95184e23280750e7918261ae845a8bd70d7419f45e180ea0c3a1dec3bd15e60eea1c8c701072116f64f2894285632b3417182b08b531534568458d9e0203a47814571825a1c2a01ac03b006915be20b84a901a6127a1f9c2fb09620fca2aec1ad045215d22a8c9a5133d14ee440853b16fa1642295c5b10b510dc633083708a53034c36884848a4b12a41da4519959a1fcc44c42dd860a0b7416b451790fa2172281c52b0a4e149429485190f0e2b4223accf308e913d64de899a89b71d6c399872289ab133c2d04475859211d225ec8a90d0112e6240823308f739c423d8e7288eb0af43c2822a88d739c473984811086102a230c8a91275113e3e587d304690a866ab82a11ab1112e0aa84d4888b105c1c6443f89ea0cfa20ac03d0bd60f2c1dc43d58c4a094a15cc9b913350ace15982b8877f1c543cd8708845708ac1598822874f08ac15987b687231e6c32443718e2a) (ReplayFast.packedGroup 6 0x13420c1c6ad030512f656984bd08a9207e171881e8d0726f4461447595a6135c2ff8444872705dc0b9815b0d062b3a146c39305190e9e370847484570e9c1158ac890b72b1c42d890491c7238c14a83b491072b2401e80ae90971c7c565421b84363414064827b19c2337c5928d0685470dfc151419b8022066a391c72315a51d0e48f87428b9317245664495892a2b4a2e7c88315a513ae4258ac6863f0e0427542fb85f60c7a0afc15f158d0dd61ba8ad28a5714ac56942c5858a2b321d1cad3074616822dccad30b9e2e5c2dc460f883e08fc065807c8b532b2c2d4860e847b003c11e484f909e17c24a9c01d0032082a4a7c023003e082a248c7490921252e022868891371da415a876704ea226a4a0cad106b6179c0a08466808f011c079409f939a23b2016c109005a027a027c3e1009e0f5a347c68f1591108614a8345084124c62f0836307c11a6e5428a8715bd11d623a869a925b0c3c1ef8af707c115464848550924f1b34492c9bd04d1248e51f8045159124762ac80571196243a37bc6eb024e1bda485c9cd029d229653e88a4851b12ec14648fb898e109c57b83de91db28f423848eb8796162c2f84761832a1d84566469b99e62b2466f858b0d3523a649684f691cb08a42db80b091c32b441b1892e86ab0d041aa48dd958e010409080f4875b39f41d648db84660c3c1ac891c91ab180456688990fe62b2a44ccacd0ebe185a032c0651131074e0e9823291a72b7c502852291a30bd446a48cf815a184a21ec3470879098e0aa829904c5232e59e83d8918f2b4c2e586930b4902664d4809887ff2b3417583fe918b088c19d819a91631ad44758b7b11462b3a0cdc19b11611f7669a8acb1aa21caa33ccacd05d61f7204ccac705d60262170cac705c219e245dc6710cde0a3204ec3630976243c04e82268e3b05bc38e48b5897622be1b180748c6b18d4567413b95922b1c02288310275229656989130b71228e51f8a2891330f645a083de8feb1ad43cd46a9922a1aa2105c20b0b162b223efc9a711451e2629e87888dd306b411484f88d2b1fd478444378cbe10da2f4c8cd0311059e1c081668bb3020407d43ef82ae0fbc14e4555934a0b52260c3090cba1494333448b90fe1f7a220c6cd08810676567819d0915059e0b38acf11ea2b2a1fbcac705ea057a0b3c167158d0696178864082cf2b2c0b384d715a1059e0b381a50bfe1b3413441a5834a135c56841a58d9a09a43668555034a15bc3f48898854712ec20b82a287e717a41f943f5898e1304134429987ca0fac14c429d9aae356415382a1053a0fd41fb430590c61ca42ec429f860a1ba214cc29f053104ce34a813291332b4c568872f0e45176e3e085da833b0674074410b8252042a449c04d07b5042e08585e691172b4c3f388ba8c970eb43258e7a91132294569449f937a09a2151c0d10952127a14fc2a3053e08ca442c9a51339220e26b852a90e308b4358486795a2172c4a747d78fae3c0232bc6570461187e56885cb0f051146228844d07ad059e4de84c70aaa2b440b3828c8b8f171c30f47118fa21c420b3cad100a601344de85cb06c6059c4a7842706221bfa275c53d09d50fce29c83f2909f158c2c583ca909b21fc266472f95a2172c0b345f5809a0fac43d41a580a606922e4c7e710c617d45b485c884af3584122424784ae091c19e44958b6212521dfc7d1077d1c4670d87108e3b1cbc38e8682905b1b84416484b808a12a407a484380fe08ca420ce3102b90b3614382cd0ad2197241ec1fb03ad20b62b183ca87a30f4456440a5814a2b42412c60112262b4a411cac905ea212a409c71f100e1a422adc6e1097d140e03380f2814b2b3c0528911122a09dc281855b08292006022818f0d11029656580a5159d00264db8a9911120022052c0a511e91ff656682e3044a23223e4c66f112519567018654873321c400182a0856f1a8c1cc425d84ba0ada2a8c6cd0aa11b7e36880c50dbd1b6e565887d0fb61b6a3e3c66f03651eb61148315818a0c52398c8c11c35074e01f81d28e2338c438846db95961cc441686da8b532d9c1cc42ff88b229f444a40a58b520292099c7db0266204a160c2c105fd0dd620383748e47172c05c83128db70e645b386da8b47320c4788c808b0f1f1c3e48ade897b2d442d144b186fe161a253c0d7024a133a21fc9cf09790c56175818706290f0613884be877f386c1c2ce3105090cce3d680f4863f16d425888ae814b0294453875f0829057e02284a901e502964538ac7014a057c19987650829057e4d282d481b716dc0468260814b229c052875f0829029656388a71592029406d83bf0665036e5648ac7014a273402283c0814b2b341148ac9158e0114568815f014a12a419980d30d32063c0c9872311220e1418f843f01b502965648ac7008a02944dc84a68273320c09c8c80877f1d941df452b8b7e14aa293c9d10fde1c74397849885af061c16b415f8a4e057a3faced70ced19ce33988da86af05041ab845c8fd7012c03747e59cd639fa107cd05041e341a143cd2d1a820a1a14dc9b90d9a26620afc7e50ebe229c0af429985360a643d441579aae356415381568d231a4468247e5959a180c3f289a505a91f965648acd159e180c05289b9158e011425347dd91220cb2371c8870dc61ede36387510e6623723c5cf01108e))) (q (ReplayFast.packedGroup 6 0x350439586e10be105ae3af897482bf055c670827b0192152c37085f082af055c06486e10c51055e0b5800b02ae2b2c696820905d20af46b741579a7218c417482ab1ada1f7424586e10c52213c475898719be034c254804505d6057c0c38c5d0dc218a45658d411a9e35946ab873f054e23341248243031209ac63683150b1217cc2fe815703fa15040ed448b924e35ba202c2710c510af6431868682d70af46b682e9080a002c2a58acb0c6234e469686e102d617c2202c0c90dc218a215ec40504f603242458acb080a09ec064800b097e12ac15e8441159112fe6968d390c620aac3ee86e1109d122e6368271109e152c69d82ab0fba34b41facacb1a8215a44b842bd89560af43ed842d159d0af62b782e50956258c202827b01921b84427854b1a760aac1528d370ebe24143668441091619844028865101a0af402b863f159e0c3c1fa83df06c62b4215eccf3097e0af46828d070d221f543518269137e1b742bf44ab880a09ec0648d6f05d2152c370884e880b10142558ce10c36338430b8ad315963504370862911d603244c3898b041234b41558d391a9e359439f88cd18ba06241358c6d01821cbc19d461b9596186c69d854b05561f742208d2c895735bc17486c30411101667086e10c52032400584050efe1014255816719c11dfe4c38d3b0c620aac56587dd1a5a1f6c67088630d9a145a361c0c9043618a46798271131a31b230dc0c90dc218a230bc38112162b3a2a5c00b1a7618c2255c40512c61b8431480c919be0bac670875309562b2c6a082090fe60aac39588eb131621f46968d391a9e1b3414889131aca1dfc3be854b100e233430b8057061e2b44353861b0696131c361454b919a1cfc636818918ba09aa255c4050dc218a40648acb1a820824155872b15a618a40648ce111d6262c6968d391a9e359439f88cd100e0c3c153896319be011462e818904d631b402b87ad0bf217b44138057119a201c18784ab02ae152c43d48278cca041c4d888268e5734ec6a7872a9363152c1ed49af85aa26a434c498b90c61a1e3ed86cd0a2d10163708629019235bc174820886bb10141ae42099a822b2c00586330c6215a46968d38840f1a1c103820908ed0436086810b07651a7e349869e86cf2b34171836691a30e741a5485d811a16dc11688388637234417a815904660c6c4c5432986460ca44ce47d394fa2b3a361cac7008a057c35080f28d071b3434144538b96114a26ac4d515a519863ed885f10b916b66828d0712a61f4c2c6445588aa235426b85ac849b1b0c12686750cc1132604680b0857f13242ab82be935b254c3ec862e935705d40b68173159a1d7c428889e93472b24171818f02aa23ba015c9b900550fde56383f7008a03cc48989a905a9267e37085f093370324370862891732b343d1853290132b1c04684af05ca202227fc4d70c0213fa45bc26f0c3f22dc30f44ff845213fa3c1cad111721e0a480c8a70ce2240414549698d9e258c2ba43378e660cda41bc8371595243673889691ce513fe20384fe91172b4c486888a9323135c514498f9c1e0fb431e46178c2e09fc514498d898a2b441b1891c851712ec145498b807e03f203dc22500f526264e68ace88431084567405b823e016a30bc7630ed910f630b8acc803b007421e498799e6162c4bc49858fba037222ac45516a60cf24c1c9bd103912663f78498805f00bc01985e2874f0e9c3114981802e004456984df0625148647c852108e121c6027823285db184c2f2426785da17b42a182668c77138443846398c7218ec33a8e1a8c13088c188860892ff1b8425f46178ebe185a4bec229159925e667d83ca92ef03741148d6c92871ad451484d715a1230e4a189a91185138e2718a288f8b245c20b82d4842b08543e28ac88e5f2b442ac872e830705c444387731372060a4baca55082925c66a78d6492df013c309496d95a6172c20385a492d710e4451402786c6172c4a48026899b2b445638acd019e032c56985b715a6101c46340ab947a02aa015c8870999009e27086930056009c1eb43df87be0f64453851a92cf341468387cf0faa2b7a4b2ca551165217643a885c92c72b4402c8ac692bf269c4d083728d4326a4489899886d728fc1b5462589862b7228dc381082913fe2e584fe874b0e9456943a395a6172c1d1450790be141a1dac417083618921aec35d0d4102ae49188f901560ed2073c6b50a36039a449c30f0ab2224c3d3495b861e0d641ee463f8046007c56481590d1a18fa4acc63f03fe2b22496c8a7144d220e1f28882876b23e449183b491f7293c51a8a2e90f3265c5ca89948b7316e4569410986fe24b2015c1090056088a286c35d11f5141e43c82908247048c283850d104d1f2644086cd0f91255e119868d007e21aa1c7c38f15a1122624489a905a9220e1a383ba807b2b2401e888310ae178a0dcc1b9128625ac11a495595a2153426b8522913f21f444f494b92962b221d2c5cb074906ee33781ba8337033c01d819a82d72b343ed816a890b12140de8e0f1bf619322e3c6ad137221fc36686f082d72b343a9853282d305ac0b4856d0b8d16e64e685b88cd7295433548e5811a23923abc5cb080e1d5a2dcca7f0b711d060ee8740923f14f4022811085271f14149490f898a0d8c48748c3927a023c07947a78f4e08ca268cacd1122) (q (ReplayFast.packedGroup 6 0x7ee09280830bb1077e565850d15921b3443f87db15a2019c569872f158e0c040c68acf0b960d8c2ac853307f61d9c134841b04ea131c0ff81fb0e4e014c0ef83110c2613f2286cacb0fb6019c56986030879106e5648423151608c421c88a9008a03ba1fdc16f02e21da43794205890e243410243b58fae17f456f439f89c20542169c75f14aa1052113c2eb088508162c387cc83931c3c2e8413b861e17041194109959e2b24423868d0f96177a033c06708822b2a04ec75f0fc5019e5638ac915961f9c568855906c61d0c03384bb013a061c1758acf14fe27341da8945116a2b445648045021202cc0b085e6813b019c25d874315a20d8c56587e715061b5c380841b128a116c13c809d0fce2a0c36b87010c8e2a54547887f0dc214cc1fd86cd159e226c15a885f10ca1bac0e489b3103208141b7409d95a2089c169809d123208ec15a86c480cf1d0c5658759159e27343f38ad114fe2514366896310ee23d4397815f00a60c445638ac9008a0bac0c38269126e205c0798067118a0cec192850d073e04ea3acc7e7087908162e9820514611d0e56789cd03691c064ed89d90e011bee6a582e90d8215da20dc4170836175236bc91b0df503be07786d68a0f1f9c283473f9ab220dc6ab426d80460084136472b8032006c13647278abe1b3436189928b732b4c3f385b88df324d4105422795a20474113445f9e023c0c3eb87bf140a1be2195c4070656117a15bc82f056d1c764328a3b0fbd1b863378ad10ce2057e2ac815f0d9a0d8c13486c3898e232c3ca46c1929e0622306c4d7063d08f642f88751056183204ac095047909361268e5088f333ec23c46bf947a10e451446a194fe1d0a34fc7310c710a1670182848d0f15dc3c9422795a2243c3978226850b0ea414243bf87da0efa342c363098a2472341cd6f12c635b233acad10b961a4c2f2421795922b1c3448699044505160a282168c2f229c2a686168c8f244c53b463987da0e12314cd2d096510de5648a470e4e06dc21b82348c47159c72e8e648a772b34366853a8c371d9c514448d898e12344c946178ebe289a2e0c1ff009a01ba2d7c5c10b5e1692231c3f51a5a1f7202bc67100ad117622e8b4908c516fe11f881a85cf381417344fd95a2179c5a884fc88ab16fc2d884548c172b3416c8b230b4d065e0cb8761159117f67808a051e0517de2e588ae8be709644c38ce08be3162c1e084a2884333cc2104285870a0a1433a8e168bbb228c56745d98336088a1dcc7a90771039617e886307a500de0d4803680bf017c07245c9898e12ec4ce43e787ce12d41f0458991521d422bfc913122e0e922b1c9a909520b522a5cac705ca1762169c5d51595096616983cb042623cc4bf425184a2096407944dd8dfa1bc225fc65d0416128a259c793052e122a23cc3cb0f1e09c2239c4a30f1e0c520fec68d08e611e40fe405780ae1ec208ec5cb06c60472258c5cb10290f0e56985cb07850c161828ac8895b25fc25144ab936a24844c9448b9a82128a1fdcacd0d9a0fea229c9130ee109c613883cb042623cc1e04421880a33ec109898719c20f021fbcac919be162c41642af85d215dc2c58ce084930abc124428f866e0d3431883f5051d038e00882950842038c49d8459118d09ae202826a850b38cc142415d9c6605721d8c8c10c710ea64608e1c872b1f4431c42459ac6091214bcd63052d086e10d8d388727086c69d400b8436002a064c0c91a710d360648d3a866f0324005422b8456177218ac22b0c450ba61158d3685a71b842b142cb8dc218a2138c2710ac50b160c3895682d3005434f416382c605a215ec16f07250ace44f8acc854f1fdc38e428b88a62b42133c8a515a5091e25486a083370e0c0cd40f981f22b1a121c4ad04cd082635387f10d09076e10489630412090c12386e10c5203242f88d3b0a960bac02280d515a6055c6fd83f5043a25dc56789a5147a1d7c4a187c515a2172c0ed424788822b2a121c2430fb62b2a121cac911021b34360420995961f6c3af853283b7168419e8247059609640e883b101e5057e1bf828a81ab0354566815f0e8a17220afc0d502ae37ec565815f159a1b3c162415f959a21f4564840d12261bec56687e709662a0c3668759134a17dc406860a81ab057c63682710c5203241048d411596076c565815f18da09c431480c9041235040ab8dfb01aa2b2c0af8c6d04e218a406482091a82055c6fd862d0d6e35bc0f280dd0e56261c1598243054e2b3c3f08a7f05ee0d343234243854e090a159c6b715a20acc3a487e1063e262426e833706990ace04f8ace81ab17c4395821d01ba35bc06a88870d9a1f8435f882304aa258c17583f681ab035456741db9592337c316884f1ade076a153c9cd159d0926318824882bf057c4e68ace82bf057c15382bd05d20c541698cdf0566213a18ac9870dc218a2174c99b1ade152c69d81e501ba0fd215ec62d02bd0a9e0ab8dfb02be090c5678a7f122618042ea8aca851f03740f24249930a0792121c749148628a20edc1e50e5603720afc15f0dc217c20afc15f1ade338413d80c90a9634ec0f280dd07e9057e0ab815f1bf503563af80d482bf1a0c0af837f15920e5417580c509d6040c08384a9008a2b441a583a907ca06fc165818f051e12c20afc6cd10ed055e565815702be0aac670827b0192) (ReplayFast.packedGroup 6 0x1cbc2ac886715960c7c08480cb0da20cec0f1410984a2019c5668095047e244c2448acf15960c7c3f08ad10ab20a2c13783630a46273456480451506165c2e582eb030e0ffc41888bf0286043c15b850b0a8a042212ac067159a025411f8251122612245678ac9008a2b442e582eb0a520ffc0798831021e151412a425195a2172c0338acd047e180c04a872f0ab20a2c291886703360c442d28149051a26a45c8825101961b44294833b132602cc4dc893084a30254564804504a10a36566819b06220d8c2ac85cb0c060b54484814301961b4419d82ad03c702cc49841439592011456685ed0bf20bac0c386d907fe07742f18541053e216425a80f502861192087cac9008a0bac0c383d1015e0b140f181dd021d095604a8ac900ce2b3411f8603137a09a436586c708721b441ff8ad10b960bac0c3876b04aa25643a081d685071cbc189423f80ce02545648acd05d62b2c0c3832f008a108c1a089131506158c56885cb0ade066c39783630ab20a0c2f3831111d208fc566819b0ade2b240c3804505d626f4294863107fe0b4413f81dd051a17aa11fc54f062215642e5823f099e0cec49885f501660ebc0a3454f859e07540f786d1066a264a0d0c1a115990ebe36888308683019c04a8ac9159a0d040678ad1075e107418884cf0d610ebe56885cb07190d0604a8ac900ce2b340c38366865f019c566819b065e1cbc188432f865e019c04a8acd0ade1b4432080cb03362b4439785cb06c60c942ac842911d20ebc1a082c5016617da197c067159a066c04a8ac9030e0ffc16885eb075e0f440f181dd05150a3614a80ee834310a416840958e5e025431b8ad100ce2b340d084df0b2610a43ff41a1959602540d0828d139a2b3a146c09500ce2b342118601150616820d0c0950342273456741a19596153c56885cb050609bc04a87e1150618dc0338acd065e195c0d082cf03de0a342cc8acf0b2a162413446579596108c04a8a830b432b3c2ca88a90e19153e0338acd012a244c31b85290ffd13a63328897106902560338acd012a107c20e872f0bb102560338acb084618dc56885cb159a025435a85a10c062b3c35a8ad10b9628fc4e889cf09d21d442a78269098e26e41b188670a46184c0268334812b2b2c56784230c6e2b442e58067159a1ca45458a3f012a1804315870c812b019c5668981012a10a43ff46519222136a322ca6713ae27543a889928c832424340463780ce08a456645b98b72096225bcf13096d18ce27485fe8c631b2c4c9462b959e273c31545a9894a16a2306ced70e6916a612785a8826b0f3409a877a89571b1c25545dd8d6a17722ffc7510cad179e48186368ba3269c437888c8b83317418a406780ce2b3a2dcc78f12f116be1ae825c8b530d74160458780820fac1d9453b9cca0fb432441fb84e21e3c0fd45039dbe140a109ccfb042514ce33b8f088a1b2154328450390aa3bea27cce6b1d0113ae7348644897339a47404337866e18ca22fc3370c61002e005863087ab3cfc32c43cb9e7e0f521cbcf410cb1093e7a0824e86bb3d041ea41e9932607a44ca42ed85da2b42071c01501c504ce0bc8132812b025456942c5858a2b221adc45f159d0cd64de86c2863f1f8435042b7856e2b2a0c1c4070b5d05a620e816882cb05b40b7818282c705940b142a782ee0a9a0afc15f159900de1cb8036845709ac11542e986fa0d720cdc00d033509ae12c82e880fb01f411141fb84d60f2a063c8f9076d019e19a8067159626e40fd80c70dc20c7a0fdcacb06b61b340fd887f00ce1ab44dc833509d61bdc370441b85e2190a1adc35b0835117e4558a070b85106e19a8067083617fc2dc441b80ce2b2c20d816715921834568441b95a62a5c445413382fe04ca1fdc6cd10fe13e219ac33515950d6e3af8ac9147e0c143d08414866b0cd43af8067082a1ebc1ad83350ebe10545298a4f0f562b440b587db10fa030c03389090e3a0fec42884db06ca2474263899d13421c4c2d443fb80ce26e4134435b93720c7a19ac0670b722b2c56883350c1a18043ed8898866b059c564431f8d9a2132033cad100ce0c7c26b8ad30fce1ad419a431f959611041ad8067063e2b221adc06702be180456788f5159504b63bd812d0f150a263eb85fd0512117a0e6c1cd13f50bb6119835b05d90e466fd873a8603123c23b830885b73c0478185fb0a2606220fdc7db10fe0c02033c06708822b2a0efc7390fb21be20c6ccdf12fd057e3af853a8167131c25d826880cf2b243668acb10fe1f6c563830103be063476b806715a62b442e583630ab21cbc7768ce104f63d047898e5d084609641a683f507f63a1c4938e0f0a06258c059804503f502ce72483ed03b601140af863d00a6013417883110eea0f3420d8dfb016612e432082f9072221541858e7f1cd20e14326897703ea0b6a281cacb0fb610f2059cad102c202cc27e441b959e019c5698ad10b960d8c2ac8a3d037a09a448884c7056a28a427186b502c2184c29143fb80ce2b4c563856f00ce2b4c56584230fb62b1c0ef872f0a660ad400082a283bf143456486cd159621fc3ed8ad100ce2b4c3978ac7060206342e58363124e077c4b185f90bda01140af805306221dd4564804512c6249c3668ad106c6156413484c7102e1dbc0fe886b0736224c474875f01cd0e6e19d839b0a05))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c16042a5806e29543a48415159d0a4e06280d70f0101be02083eb0096048403788870525052672e8e491d0e1a7c39d82f10292067617c82a483071ad42488ace8293397472485ef09720b44186403795a600dc27284e70c0214bc11488d881cb01041f587ea806f2b2c1c0803701ca2b442a68ad304520b943008981074a107c228881b0ce216cc1e986d10055039601b8ad30c021b7c56880e504522b4a072c5d10352069c18940378b9a2b4c300838101ca12bc20382e903062b44266861f12aa0d8c1d183610b9602b42df803b006e1e1c441832b0466184c29b8071096a130c17040e595a60524569860101ca06a40d3872315a10526564846d15a10396565809519e62b4c3008ad1097e337c13d898707262554567872907021e1c29f8a8b06b63b5c29c861f015a09bc1b18eed0e92162c72483ed1cba17346fd81571ade3a1c2b480e504522b4a072c895059e26040a484d31a820fd406e839501ca0b3c26980950e92295445940e59c1e19341c282f105f2175450e85df1412144423587190bde0c2c383865306122b3c39480cf006e03940ce43098b4a0aec39d86491cca208419283090cce14942a38c6d18ba0b322eac3810f720d4c0db8671048217522a3c54d07020d8c1f384c5060e04ac2a345d5861e0dda2e8c2e507a5173656985cd159e1ca454588ad148e103c56584230d6e10e22e6cac908da2b422ddc6b50a0114ee72482850e76392429d84b88b730f0415045a98b522b221b4c10f19e60b241b445af8dee03d2135c2af04d6253c2d7413f827e21c22d7c2ef0311141638c850502710da61b487850c2916562ca82ef0c2916ae4de87c68b53197c2ed45a584f625e430a83c105ca08944648c6c8b431b4449245998fca188c27c42b98da20ae22cbc2c90b11165663682710df5162663684a30d820e7a24fc751093d0ab615683ed0c9509b6324826d0cb915de15d89ad0541002e10d800a894f0e4c00544a5899e0e4a245c479072511de18c85f90ffa258c40f42a18d0e122c14b426d84da1cac1504243845224aa021c5cb0486101c253812b00850b9e2f782a58c9e0c2c3838397092e0d7412e424d85ce09320aec2a5127e0572160c2c110420d7439a84b684030eb439a8477096e0c2410084a48adb25cc25645338f520f8a180ceed15a21cd42b68f07060214ca2b6c653096e15b2026c559009915b6129842f04b911de23b84b7085e0b041298ed70a651296217825305810ebe78384a487531a1c12243038f460eba179c3a9070a17bc18582f30cc6192473288210606194c1cb856d058113ae2f7830b09d515b61ae860d096d150617882f90561142e696814303bd013602683348563399415884f90036007c18583cd0e0e143412784970b5d0ac673284f906161c1c329839704ba0d7424b84b70bf60ac439a44eb8e0e125c1ae44ad9cca13e4185870703c60e5c160835d092e12dc3c584ad0e69133e16585b9021d11e6210840508f112de78684b6894b3c34252424f9e16093a24bcf0b096d11de7708ef4875338141d442539e26094a1cbcf13072d0f5678983d4885f3c4c217415d82ba13aa178c2f109d511ce4208642854b0574321426b84d60a92157c5770549011e0238ac682870abc0a143b9855e0ee2237c80f099d06865a981a0825717e409542df85be2b32236c6010a1511a626b85dc87f70fec566439f88e60e9a1c4ca410ba1060e0c18ad282d300440b442a782e60a9a157c1fb055d084656483890a8211da0b1c60304d104ae18c81628087035c0928757023a16ac26283631122088c237846908da0e7c18782330422012c021806f07b204ac2b6400994a600221b0c4d70b96101c1b084d485bf0b7c24b449993a21ccc24c446195161182192ceed1dc23bd478686950b5107f656488a703f9038e11180e3064916165688363098a229c280854f11d22cf4309804b07bd153e56888e912610ebe1d782308a17135c25f44cf91c624f20fdc1fb021d12fe1c08788896707a41b744ad89022082244c86705d90f1672e83c50bdd0f264e688ec877318a410181de875f1ccc1e4439b95a617345cd85ba86f70d8c027436984d6352a1a0c9d10c350b7616e8acc865f0d5411142d786be0df41ee422b92b608ca0efcd2d19be096469a8ac904560b0c15d88071a5a12cc15d884b03bd0b46732872b0c910b1616b8acc84a333cc12842ad9a5a120423d827d097d0a36696810f1a6a33cc5648ce112fe050a13ec73f119a11aa12acd2d0b5a128c09e871f100e1e2a122c48b048909465648cdf0b1612b211fc9cd03f908067838e711ce612044b9878a83ff29544e68a3f06d107f651f8749145d078e776865283bb18bc32e41439a82352c56582bb102612ca087c2cb0be5025604a8ad3122602545698acf14fe27342ea8aca8217273445141098a420eca04ac1090286163c2c28067159a17b42fc819b159e2a2c04a8ac9030e011435a82eb15a21cbc26f855906c61a4c214860f0db20ffc0f1820103fe1a340fe81dd02160dec49c850b04fa18d40878859096a04341cd894083c70254564804500ce2b3417581870212050c30086b50bc6151423841a189ca139c0d0414380ce02545648acd0212066c566818715a21cbc26f81a0821f01143d483b9077a150442c410980ce2b3411f8ad10b9609442cb8acf04aa) (ReplayFast.packedGroup 6 0x40c428866110f207a4279832913521c4c4618a91052a181405589e108e1040e527800912121c7454581451152049c4618565081208f204ec03702d6035c062875f008a0bac43e87db15a604742e5812b0d26041c2c2886d0a02245c20e83110122224422181030d4a02740e885430246087c4d48994820f00dc3af841482071b5436984a081df2b4c2368ad0806f2b2c01b84cd01de2b24206803681df03bc5678a3f0e5226e4545862b08462424318889c81df00dc5678ad106c62b4c2e58407147e1ca43a480c3151618ac3a880b308d2119421a896c81771f0424d4037806e2b2a053c4ab111d00de01b8d6f15a602546798569029a2b24670827b159e029c4bf821318ba040c05d82bb0b2a350205dcacf014e025401b8ad3029a2b240818eed1ade33cc670827b12fe084c253839318ba31b413580dd03ca0bac02280c301de383c48483ed0d5a26e42b380091c920ec434f80bb0da20ae43208379134e37ec1448ed7020d02ee053814d006e2b4c5648acf02060bac022842302ca227454580ba820f1cec0bc410385d6011406180ef1212108c062810d09b60d940a281050206041c1968765082a0f7c4538b3d07ad051627880f513521182086c6ad1372221c061874d0ea21dcc44e89a9030216ba077c6ad1372221c484866f087e1b7c0ce40bb9212136c454894d1185029e04a8037159e05346708ac90ad235bc5698cf3040e029c6368421078202ec15d82e11a8102ee04a8cf315a600dc0a68ac9159e081c0538c6d0916108456885cb1dda17b42fc84231cba030c670827b008a0bac7248d6f1d0e078404a8cf3029a3384569803715922b3c10380a718da0f0424584211dda108c0618a8b1c9235bc74381711222136c4e788a90366128433e8c5d1bf626a4135815701ba0ec414280bb0a52383c1f6873b1dae0a9205dce491bf635bc6798c6d0916338421083c118ba09ac06e828502ae0ec447c8ad315a2172c77685f9165e221c564804505d6230c07a883103960a3c52a89bd0cde13ec0dd82d901de02bc22780bb0642018411987b3064e09bc10c814502190a3e6fd8e491c1e0fb439d86491dae0b020f0c49f0ea21dcc44e82771c1e058c11b841507da0d8c05988a71a820a3c1fa82e70c7a037406580270d3e19d44338ed705820b44324866318ba2b4c0f08dfb134a0b343e289530c250b9e21180c3093e383c3b98c6d1c9233cc24583f501ba1a7c13d8421051e18f46a08ad106c62b4c2e58eed1cba2a2c7438c5d05ce245c4bd87750ede3b5c16082d10c9207843318dfb059a22b43bc869085cf3bb47248e870aaa37ec39d86491dae0b02152c6490581029e56885cb0846030c02282eb018a0a940b880011222136c33e8365135203d40828107014e19e2152c49f0ea2227413b8163046e10541b1811d114e1a4c19a85850232107433c4207812a053467085691ade33cc1528c6d08420f0410382bb1a820b8662e8594855f392417982af1ce50b467248c8319020b6c0cc8137061a060a157c2f91c921a7c33182f30c9215b47384207812a33cc0a68ce1054a31b41e0848b0842081c1f68e0f006e2b3c0618e491ade3a1c157809519e6053467082a518da0f042458421040e0fb47078037159e39246b78e870ec606cc62e8dfb04d6055c39d80dd0c7a192434f8ed71dda0b02157c4151dda229c1688ad106c62b4c2e589a504e61abc3e282370d96135405982ae85a337ec39d864902ae3b5c31e82c1050a037462e826a854b081c01b8acf029a2b245698423018a035c15284c5082a2b4445385cb06c604741498693083a0abe1be854e854b1d942778276840f053401b8acf15922b4c4ba85a10eca0d9a0f0ce5d1c923a1c14282f105820be412682cd1a0a16b410382e6836728f435484a083073a1c31e869f030506763a68751135216ba0c1c2f10bde06720bcc64902f905360bc8423159e2a2c3948a3f029a0594315889c829b00dc04a8acf1dda2b440bc8423147e1ca40618a8b19e631b42458421110e0fb41c487490b1639246b78ad31d0e39742e583631dae18ac3a886330ee622740d988870e9229540a689650b56060c0db835b105106ce35b81811c1e37ec62e874b031a055c205863d034a0be4327839704ba0d7424b8707061617bc1c2864d01ba0abc1e082c919be168c3bb81e106b616ec3da418d8f7e1a8c0d986f5137e0a220bece8708361f940ce4179806e1d240bc8909159e108c4dc863112d5039609080e482f32b4c01b8095159e2b442e58363023a28fc39480c3151605e426283890e923504315817d110e108c3198751113a10540b188b10cda229c5278a530a0226cc36e86e50e960cd4389835b046a04542b5845c82fb025456885691ade0aec062858b15a633cc087897d0c2a2604268818c82f30a9470783ed006e02547248d6f15a63a1c6798ad1025605e45678eed1dae05f46fd81570e7618f432482c1050a037425283f485833974724854082fb28fc3948a8b0bda172c06287490fea28ac28085850246245c17284f10cf505e63a48acf15161ca451f81791bf61aa4315889d0cb61db20bcc037012a2b3c7768ad315a204741528e0f1cba03141f68e491ade3a1c67981570e7618f43248e651dae08a44c084d119be09ec4c3839307ea037434f82f109f20be418584ad0e0e05f40bc86530816)) (q (ReplayFast.packedGroup 6 0x40200dc4c70976114c563806d159200a401f801b0976131c0c08ad105ea00e452e8a6114c611b4187812710f619c44d180310092221c05689a9048e12bc36884ed0a9601fa056c01b061e00fc00184c5098e0bd440183b7052a03542a285d301ea03c436884cb06a21baa03fc08f01c500a625d8ac7026606041148ad100da2b2401c836314c6175c056819d025200a402289510a521a6403f40298072175c5688363158e04cc0368ac9030202b40ce8233098e08a4022830f045606cc01483ff0ffe07bc2c9828a80532b441b18181098e00e42eb8ac7026601b456480ad033a08cc022830f03662b3c00284bb14c613143188887068600a40068015083e01ec2a5869904f226a4376867d11e21d6c153402995a20d8c0c084c70072175c563813300da2b24056819d0466011418781b3098a298c52e82f5068610344438005097618c41148b8300fe26a40d7867d04761d6c39982bd0f76113c0eb81cf00520eac0494129898e114a03fc30f158e0114119814707761344094807e83672b1c36880cb019e091c33a8129077506761148ac705ea2b44474814d0b261c52056c4c50976131c0c08ad100da2b24563803906c629845318a95151e2e0c2eb896310fe1b342af899908da01141238acf0ebe145c47d81c30d321bbc33886bd015a08aa0c0cb83087905361178ac7010223a42c080b080db2e0c03683fa815b1a4c474406d94c22b3c51f84710bae2b441b1806d0b3624bc01c8acf061e0e0420f841d1036153420b8ac705ca02b42eb8ad106c601b42cd892f00722b3c18783810a9a105c0ff84270d9a09a2056c2c703fe1b44213826880db053454b861f12aa02b401c830f0702235456382290bae2b44567826f0a9a1d2403682e506c6298c54a8a8f03fe0ddc4b786710166172436889a71342182c0ea84d306e61eea0bcc427103905363a48a61159e228a03fc5930a4501be065833a80db1d4c530806d0702053c567406d959e242c036803915a22a5c1b18a63152a2a3c5c185d70a9a187c26b886704de0c3c0b3887d00de131c14886cd068621843dd87c30a2901be5688363158e116c49882ed04f201bc3e4406d8ade2b1a01ccad1152e0d8c5318ac70bae04cc0438039029a2b1c17e82e50a3100e656482f50302105c20e859f083e160c41c807700fe01b4111845d007203ec368817883030bd41b18075116a18440bc86d1112d05e62638087133226a4355414d958e04cc5688a9706c62e0c2eb814d158e04cc2eb86d102f210742cf806b0b06166c41d87e908520244567886d047e033c3c141798da22b4454b836314c6175c03a88b5098e264a0a6c3fb0452225c05485830c21019e003806715990476383811c81df33cc077411d849e1cd408e414589d6097208ec3af023904ce003815e820f0f14083412b88361f9417c830b0c9e1c1c1cb8497023b0d7412e410d92ce189c4d08618820f397429d4103860e20ca080c03107c5010e33183ed0c91001e021856f000d0356125830f077a0edc14a88f90381010e5698acb0fc210b45674037811e13b2003c037000e010c06a891315061d7c3f386cd1022141c4328acf139a1d3c47d8acb122612ca06acad10fce11b42168ace812b20c442b4043806e001c3168ac8800f00dc00389130ac5001e5678007021a2b44099811d0256350401b80c515961f842b480d7008a0bac26285cb1cba041c47c83ed02063bb46b780d51d0e025467989cd14fe0f2451d8a3f01560aa46fd8ce1052a383c0218ed70c7a392446e80f51062244c34b8647021e12944bf83cd118624ec54a8a8f07ea07dc06e89670c9a18541c282bb05e21cec17c86490c9e399427c830b0e0e125c217825d04a63c1c39a882108f606fc0c781010c1104ae083812b159104ce5678037063e2b2a095ca3f159d042e46e883111b5041e081803708e227345674007806e244c04a8cf318da042c67083c1159201141758103159e0f246fd8a7f139a3b5c245842107da3bb4568810d1ade0354743856308e20b5451d8a350156268462e826b01ba0e540038037159e0c7c56540079cba0aa42e583631c1e041c3268e49070a0bc417c8acb1a8215a43f082e10c8e0aec54a8a8f06de1cec3828967000e19241668e650a4a13e4333830b075a1c1c0f182010bf217b4180410b820600dc56787490215049e4c189bd036a18c413f410395a200dc567810d08da2b2451f861f04de02543a48acf15922b2c3f08887056e040a086c037159e27342128aca820f10ec215843301e6119436880b282071ca45418423110e0bdc083874702e219b43a58102820f0d6c4aa41038bfe08d204ec6010b66030440d4037813a00dc5688103159201642064103806e110456540ef9592337c2f840c392120a6a04ec03715961f6c43e809d15921d144318acf15161ca409986a5018628fc36a86d310a209d418284391152136c0e681b6813b00dc56587db0ad2350472481db15a63a1c04a8cf301de1d7c62e810f094a25c404e86cd124e110440886611c1e338443283ed12fe18f42ca8257159e2a2c20a8269114e293c5298eed137226cc56f8e5d076a121c0d28ed705f2193c1cb825d10160d7424b8707061617bc1c2864d1bf628f413988ad11a6170a04ec03701de1d7c02282eb159603145678a8b0e3a030c568809d0db624240048415149e) (q (ReplayFast.packedGroup 6 0x1d7c3b18d6f04ea0aec0de869f1bf603f201ac1d508e22b444e8833b006a0cec0ea847115a227440a389a50286004407f82d48287088c11b86ae806b00d40a18275046e03fc111414383aa11c456889d1139e162c56480450346051c47980071a5a086c4a78953099e1f7406e8d6f0d061d7c4288415132a09a445389a9098e1b243d3403583460cec0ea81cb08e23bb456889cd0d6a16b41f6858b1592011470781471d0e001c39682ef08160b8c6828dfb01c6193401a8011024a03fc72483850256192439d8073038a026201ac1a31c1e038c6fd833b03aa11c477689d1139a16b42c58ac9008a051c0038d2d05c63384177872d11e6253c6838d05085222441118873046e00d433884a104ea31b4363818905aa0f0462e840d04d226a44dc86c901ea05242b086fd02861a7430e8d6f10921bd2086c9a90cc902564a78d051ade1a0c04a89a90d9a2652045c58b159234140c781930362224419d8ad10d2601ce1af8229000e162c56482e3041e341c68282150b960c441aa820b010e090c13285b50b6201cc04581cd08cd03fe34982290b162b241078d071a0a0854489891712120d5410588c7092a17dc2da81cc8133162c564894f1a0a0b5414689a90d06025203cc1471d0e3b5c0d183ed1c1e075451e80e30e5a0bbc2058e49070a11cc17c8b990b162b242a285ad008a254c3f2830b0a1a026472481a307da0e1470781d5147a038c5cc8ed70b5a051c7438229000e1cb4177840b0b162b24171894f1a0e341403c8765031e06c44488a270676229c3cb879915a23bb41af812b02f2107418788d7010e15e413283390d1501e60a381a307da383c0ea8a3d01c639241c2858b1592151402282e3044e1a2419d8079052a22ac28f83e50c4d01e648a816d02e63a1c39682ef081639245cc8ed70b5a341c68287cf0faa253c776812b14fa03fc03c82351402079c2de88c303560c8c46f82210c8d02660b48e490346383c0ea8a3d01c628ec5cc85ad028e3a1c11480070e5a0bbc205858b15920b8c6828765031e064c0d88891144e0cec5298ad11dda1a4c1af812b122629f420e833f06aa0a54105810d010e06e404c808504c905a611386890676051c743840b0fca0c2c7248ed715a23bb40958707122629f424b842f04ba094c78387351042399472e8363063a11bc0d9800102d209dc496416995a200440b48675052a03a403c41b3828e0b8c21488c312660b520d1c147034605cc0ba81d683472b3c0a3858b159207540ec8911000205c40d180450b4206cc250843909b6151435c88f70c4e26744d481110706085a0d1c1d503b6051c2d0858b1592341c68287cf0faa24540de870903a210340d189bb159e1a6c33d41db83b205c45678a3d0941076652a8277082a2b3a0eac1d904522b4c48981d5159d07660ec858b159211b456841d9959e076444488251226245c1d28ad083b3162c5648ad108da2b4c00d8aca83ab08a40ea8ad2815b01dc056410991060d1c1f2810883ab06b40ea839a83af26f43a8826883ab006c56541d1934a26720e6c4b50c49072e101858b1591065e0cb874507a5070e14b82bb00ce0c520e0c6d10d9a0f4a0ddc28315a106de1a987bb142622f40db41b58da21b343ff41b38eca25d20d7c7f30e9d06763888d2d080a032423c87dd08be0aac31e81a505f21b9c38381e3072e09741ae8497096e0b6c39a82c91042095432a418198da165a0a6c8f91295051e2b78ac6825f0fb4324412d8ade2b1a094c0450d322242093c6a309b904062698881066103f639d86490255035636886cd0c1502d605a8402803703545c1801b04ce2b3a076c087018e0982071cdfb07da055c31e40e187de0fc414e40d984e233cc2c585b881ab273456740c780e61c2a02dc0c500b501f6112807c815b10a407e407f848204bc096406d98da34b415082bb0592019e39f85e880c334b420280c908421f746798ac919be162c1e083a880bf2b2417a88f912461a3a012c2590dce1854696802512fd012619b845f0ad234b4064403986c6153402f80290cc900960338cf280372b4400d88a70a9a00941fe8ace804b00945308ad1003615342ab8549114e2b1c0368ac905ea00e41b18a63008a185c5138a31159a1d9447c82290ade252c05783d1061e01244d482d480930ecc1db80e107060cec23f8429062202042f680fd0e36018406c847c805b221c3db402595a2006c2a688a7158e01b45648a6114c60f3c1e3802507fa2b3a012c0451462120c063401b80da2984531801b004a123424186d10d9a2b345648ac7008a0e0c1be86991122012411140258bae2b4454b8363158e04cc036801b004a2b2417a8a6114c601fc01f80ad158e00fc17a8ad106c6164c27084df01aa02044a482a30059035656884e1067502b627b80ad010225241bf802c815b0cec04d804880ff006c563806d15920bd401c8ad1152e0d8c5308a630bae01fc270833b008a02044a4856301e501fe56382f515a20d8c27b82ed159e107c1c0833b013602442218470809314844a5402d85aa26a40794025958e2b2417a8ad111d205640a685810b3a100c349802d016a00940ec401b80da00e453085d70302006c0248063958e04cc1148ac905ea2b441b1806315922b4423681b480c71e9c474814d09be160444880ec80932b445648363009e11b40da402980c6) (ReplayFast.packedGroup 6 0x2b34206875f01d506fe13c83790dea131c338844907bd06ee15d813d1ada002c25141b995960d242168ace817b0e0405e41b7836e0d2456541b7885a2b3a0dac71701e10596366859080f726a425480c280471b9c2bb401d8046007200ac0cb002a01ea031c063158d001e172800711c9006e00d816507a906260c48ac6836713a4563406d899e01b20d8c745060506060c08ac68117022c564412982522b1a084c1091599027604e8acc826b04d456341af85462b1a07ec0fd158d034e06985a083570ee40c740758d6601d2081c2e50205057e003815e8093012456541a3820a31b20cecacd000e34b416580c8832f09244c740d999be03620c7ccf30592142a0c5c64f02ca125c00dc01b04b9001e0038ac6826704cc563401b8796006c1ae411d803604720c4c01b0339060e00d81ba8257006c095417d803605f20bcc01b055d05b600d81828293006c0a4416980360c920b2c01b072d056e00d82b0828b006c1e1414380362602097c01b099904b600d84748247006c25e412180360e9204fc09f15a5044600d8494821b006c2e7410b80360dd2080c01b0a5503b600d872281bf006c22240b9803602e206ac01b112902ae00d838c80eb2734569406f80360cf201cce73090e24342a9892910d2072200dc039159e273400d8a3f08e1016e5638a31144e1d94221401b92262b3c53e89cd00b629dc00d8aca80b700e456783c900b62b2a02fc5ed05f5016e01c8acf139a2b24563805b02b6244c02f8acd08e2089c3b28ad1082a229c096807d05ea23e43108045039e03a40d6856300c6224419d8693000210741af83b70ae60db446b86310af2219c37f406385ca020406580f280b700e44898acf1596017c56689cd01aa2b1c23888f9147e248c56480e900b601bc34c833a80b700e44898acf1596017c56689cd14fa11c45638923147e23e400d86470ff203543cd80ed00b60004447405b8072244c5678acb00be2b344e68a7d08e22b1c4918a3f11f203543cd80ed00022b4401c8acf139a29f43cd89131596017c566847111f203545638923076e0fac08880ab052a181c51f8ac905ca006c32387f904ee10544538063018a016c0df810b127204a40ac80df039e028c27e406380722b3c4e68a7d1596006c32387f904ee1054453836d046e1e6c489805f159a11c447c80d5158e248c1db83eb147e03a409681650c62131c2e58363062201d403140ed958e03a456482e5085204a4418803d042d03a64008ac881ab26a44898ac709520b52058c0b1108500e601c8acd15961fcc21e403980722b4205ec30f10f5025643e857480fb04cc563403988da2b242a685cb09ae0a2c470895504de23541148acf147e0e040a38ac7021a040404a86450fa60b944898039052a22b4454807d1352200c05e8acf158e065c4f48511046603a413482410cd206d40db40bd8bbe1c843a8826880fb051c16a403991aa08a40768acf147e051c563810d012a19143e9845507e6244c422840f0a2214243908381158e0b9416a8269135213a406a81c10ea202f40d381a90002073403e8039046504360a380950da209a2076c095028e2b1c172822911aa107420f881b038209a204ac9b9137a131c5638381012a172c1b1854d000e0b9411484d7013223842c180ed0f4d042630582cf034e10a207fc95d092503f6090883e815b1cec097409995a2255430f80950b960d8c46740958a9a0dea045c2f5031607e40e940798d6a2642039c2e51141017e53e801b035d00d651f805e801f33cc2ad400b958e2b3c00588f51595002e567858b1592011400780cb0d3212bc724800f03aa051c03989131a0e34142c58ac9006a183c2b0884b11e6001c696821b1a8225c400580c118da11e43738257043a0bbc4a781890346397476b85ad07da383c396840b18ba060409e8eed030501ce2c58ac9001e051c06580450d3226a416a4035828e242400780cb0b162b24022869913520b5200bc5b50b620732007ced70396162c564804503aa23cc0038d2d0e5a254c007858b159201140d18e0f0452001c1718b99147a37ec00b8ad10b162b242a28045147a022c344833b07f2051c47980071a5a086c17180350b162b24022814711e6001c696821b05c6338413d801101fe025406e87dd12fe084a01ac223046e267c3ee8acb01ba35bc04a849904e9005e3268017011a12bc42e85b7015604241a280ad0415005e2c58ac91a0a005c0c781930362224419d8ad10d2601ca00bc1d5147a37ec0d18e0f1c920fb403c86490e76051c7438ed701c61cb4177840b070a11cc17c85ad1dda193c00b891312120e5c72e8144802f072c00381470b162b242a280450d120cec51e82e30131003e23889cf139a274401a800f002e21740c78e490d122b2c6a085430c5e03f410d897104ae043c37340fd8ea235040038d2d11e6133c37381a31c1e0fb44a9872d159618bc10d89710016087431e8eed0b5a051c74381d505de102c07e8acb0b162b24022814705c6341c68287cf042a1f54453879d14a6043443c802b13520c8c062847704b603d2086c14704d2131c6a080071a5a23cc62e84cf0dce072c2c58ce112fe254c3968acb0c5e086c4b8800b043a3bb456881a307da2b240228e0f03aa0bbc205894f1cba0d8c2e586750306184c09e828d122e1624341899508ee048c08640fd882a)))) (q (q (ReplayFast.packedGroup 6 0x560dc875f158e0d3c568800d000a05ac0088ac90c760cec00a8ac715922b44187815902c200d42714015802a014c0f986930515005656483dd05ae0d640c281d9002900963af896a802b17d41194013958e12a44d48998801b229c3af8414800b00345648ac7000a020406682f5158e12a4564804501e500365638005019a0dfc25481b9028e020411c8acb0ea61b344508ad1008e25ac20a890105010016565800515922b443a981b9158e0204009800d00221b34039826908d2105426389b9114e0c442e583631292122419a803109d900160dc8ac7008a1b34002808504d226a426389b90d3201a403584b115a1001662e81b900fa34b403a8c6d080a0324565887f0d9a2b1c17a80811dae01147438239002600340b583ed1c1e004415a80050462105413488a7098e26e472e8311013e004c0dc800d062208e400282b518ba2b2c43f86cd158e0bd476b804502d6383c00889630a9600540418d4104f23924568807d1372131c20a88a7046231b41b183350ce200c414086f5033218bc1868d2d080a03244b883630b96002c72e8415114e0fb45638eed091211a403c8ce1147a00946fd8257012e0624309807b19e5027e6b6816515a2172c1b184b112920cd413c808301f619c40188d411c920a0437a83cd03321df4317830d19c225c413880dd04921b9c0e18eed02d901ee0f984fc800b08e415a8c5d159621fc3668c6d037201f456382f51dae0114009800d02d60fb4707816f13a2149c3f788b90d7e25a4031854b1bf6020c03d8e491cba0c4400a8d4104f22b44776809f014a19c401886f511e21c0c00240a582d62b441b184c7066a2744453851b06d602944688ad0813f2b44776800d158e004c188801504f2350443f8c6d04720fb43788191026e23c4002c62f0816001438b81b1012f002c696840501922b1c6708271004a1f7412b81890c7e33ca042c177017101d656380c10371013e349832e80430d8c027401f95920bd40ac80b5039d00460dc8ad100222b2456781d1004201d45c881cd003d01d60108879003f04cc00f825f0bee02ca010c01115922b1c043801f093a12a40a387531102059401080f680933a1c5648a3f0e6218e40b6815b0b1a192403a8390803f2b3c6a08085013e01240b58eed100e004466f827b159204cc69680c912e2025c7438e5d0b963b5c5678481003e00645638e0f0d0a0fb402c832b130e245c72481d10dce06f412b8dfb01c619340d2838505f2056c324873b057635b43418906809300445648085013e04cc6968e871cba337c13d8d4100922b2c2e58807159e3b5c3c6848118da21fc138834d08c6249c3668e0f0aba0fb41b1810b0dce392412b821d131e069417c80c30d060aec62e83150cba3bb40bc40c380222b24366887f0aba042c7248753158e01cc04380c30022337c6368271026634b4373892707da1b347078e871cba201c76b8acf0f1a245c0de84851bf60e14776815b0c921cec2e0813c81871844276409f8b96105c45a4085810a037c27084df035d021648486cd039901d60bd8ac90b5210dc17e87ec804301c4044815e80232b3c0dc80110976105c56885f7025500460db8011018600843e285f715a1008636680b280231d7c04f81331a5a01d4636840501922b1c6fd8157124e0fb4707863d00220bd436681b71d0e021c022878d0902008400f89a9172206d4078883118ba021434180eb03f6036c3ee8ed71c9203740a7848519c20e14161847303560be439d8649023e171c565411f9cba3bb40ad407580ea2b4205cc1710cf901d62628ac702660bd4043811f036e172c02c8363083a031c03a826502aa216a02cc4c50bed004635a8ad1017210e411c8ac705ea06dc4e78011158e04cc17a86cd036e021c022822d02aa09943af8acb010a0acc02c80fa8023052c04b811f098a067c008885a82972b1c568836313a21ad405c827508720bd436681b70b96021c022888115962b1c35381c500e204c4044814b0de1071607889a9132902e6563813305ea1b340db85cb010e08dc13484c713720d8c2fb80c703a60c4405c8790813f28f456881c5134a0d0404f88ed139e21443d2899710f2245c26385f6838b027c20b8ad1097615442fb415f882e172c1b184bb08cd04ae563807b023e0bd40438045159603c409885c6823f047c56341258e76192434f812a8143028405181ce81a32b1c19d852101d101d60d682290879003e5668147134a0b54488891504ee003c0b78124801f2b340a389a505aa244448a82771212245c6798ce104f6002c4bc8d6f02be034469681d7001e31741508075159d049635f8ace80eb09ec00589791a5a03240cb8e5d1c1e1f7406e869f05e2051c7438229158e23b4139841500ea2b447768111114e17b42fc85cb0a46219c76b850505f2056c02182870b0a31b2068c0d10ebe2b347248ac903ce2b42068cac91c922b3c563885d038a07941698415114e2b44092840d158e1b3c0688269098e26e4013814483cf2b1c42e8125085210320f2ce49025e10320f0c2f1127e106a04ac0951599077e18c85f90b8a0afa0edc7551ade063c20081de823f021c08f807b0d5507665648159107907564d7833a83a71b3412f402399be2b2412c897f0045074651f86d50da612820e6c9b9132502563af809483972b441af84fc8393239c0c541c58452) (q (ReplayFast.packedGroup 6 0x63c0c682450291003e000823915a2005c1b185cb158e2b34172872f0ab2066c2ec83110676024c349838f03d607cc0f8832d01a600941ee80870c220e741d080f880032b4400b83630b9600a45638acd05ca35bc5678015000208dc3b18975082a09a40598e0f114e294c527801f0bee003c19a804d03ea07b424480270659003e0008acf0ec625d47078ac7001e2b442e58029002e02cc1b18d6f046e2b3c3b189751c1e10545298a4f003e11945668229158e0b9403e85b7011a0514257801d086602c413980e70b0d003e7248031002e1adc00740319bf6038c5688029002a02cc567876312ea383c20a88a704d200c401384691592338401e4031802e0fb400a807d1a5a33cc10d8ad1005202cc6b78237159e1d8c4ba8e0f082a229c5298a4f003e172c1b184651dae3bb45638e5d1d0e14044338585028231b438c84210fba037432683851a82078417c8c5d02b60b24019401f802a3b5c7768ac71cba2b3c03e8d2d1d0e245c2038311037a26540f48e490e5e37ec07189a70596043c5658d4107da03243ee84110dce037415d864d0e760a140ae864905f2056a000c015159e10e44768ac7002e00a401f8e0f01c637ec56883630b9611c413480b311f228fc4918ac919c2000413b8a27114e007c5678439002e00a456885cb06c60054476847111f228fc5638923000209dc51388a715922b3407480b304d200fc4d4806301a22b2c01880430bee1074214401f932a245c2fb803d15a2005c1b185cb159a2b1c065802701a2007a01ec01500fa34b413d80c9002e0fb456883631dae3bb4566800b1ade2b1c72e8acf1d0e09643ee80dd0c9a1034724838503c20be40ad86490e760a8419a897f19e607d41ff400195922b1c56680e905ca005400089110852265402189a90252085c1c1803c807f2b3c00a888f04d2244447b84da8053011c01f8ce1159200540148ed71dda005c56686d1033a2b1c172800b1ade3974567807d1a5a3a1c62e82590fba092406e83ed008a103472486cb0d8e10e44768dfb072a019400a8acf11da2954447805b08e20214488815902aa23e44d4830f03aa0eda032ce0f0c9a0e140f082f902b6192439d82a112fe33cc2008c6d00a7350437381c2809f212c13e878b0391011e5688363007e2b242e586d1002e010e5638acd0c1e08a4172807d015200bc20e857d09a100fe0148acf147e1b2c36384a0805f184444b4029802e2b3411486d1158e0b9430083d3034e06a4188812115a1005e366800515a2135c01c804715920d8c565887d005e0e04236875f0aea06b40148ac7008a14f41c0807d05ea26a433f891f08260fa404386ab0ae201dc0448071002e1172014c03f122e00a4059403f802a2652017cad1002a00144d2805300ce014c00a89a5000a2b4426b803912aa2b1c0238ac905ea0d8c56588b70b9621f43f780b3132a245c13a857f0bee1c94309875d028200fc01485310a3a013c2f1802f00860192033c0670c0215fc4ca4067812a2b2a014cac7008e2b2456885cb002a001426b803906c62554309803f0e4a05042fb854d159622dc43e896f005204ec0214053959606b41148094808f1b340598015159621f400288b70e8a1b34568807d02ce010c56380730dd20e042a683630b96135c567852d0f821ef44aa8099003e097c1208087018e28fc17f82350fda0d6a021c043008e1ec2027cac90d1a022a023c8fd04d1010e47f826880732b442e588e0806b101406487dd12e2019c0fd40339a5a0e7c0d5873b04da010a00fc5e511d204fc1f04015828e2b3400a80048037194c25b801a802b04b4568401181b22b22006ce5d001a1cec33982ad07da0dc2006cd2d054202b2002cacf0d9a0054568800d02d60044019801f037200141348ad1006a137c270857b035d00d60dc800d10cd007e56581b9000a09a40a38095035a1d7c006807d158e007c0dc800d1162219a00fcac9008a007c073886680670c3c1b180b307c100862db84c8800b06e4263800d15a200440b5801500421e9c00288b110cd00160dc84c7001a2b44008816b002a00843d3875f158e2b2c0028ac900662b4411b869310cd00ce01889ab10fa1d7c3f889690372051c1718045122a26544d480f3011e0822018cac9098e2b4401087a702b22b1c0228073094223e401880a1039e02dc0e584fd11220d9432882b2806302bc2f1830f0f4e00cc1ed4021898e008200ac37f002a001419d81b9001a2b44270828b01362b1c36a86d303a20534250401584d206e400a816b001a2b44002833b09c20a2c137875f159621f459e8363098e0f7c33887bb0122026c03e822d028a39246a085cb0a36294c527837f1d0e08ec76b8eed19e60fb47078011158e01cc2218a29139e00d41bf8030806b397401a8917122a09d42c2806f09621c9424486bb18da11640df88ef0cb6071c3bb803918ba37ec0308188806b06e403e801515a200140b5833b09c208b40a28e491a821d7c28d8a53149e0dfc7438ed71dda34b4679821b07da383c5658ac7037a07a44ca8dfb01c6269c0878411040a1f743738257034a193417c838502b617bc324830b0e761c1c0dd818b12fe17f44af8ce080631b344a34015800a06e400a872f067500560dc8005002a00340b58011004b2b44349872f0bea0c44433804f0465005600a8acb158e08dc0cd89ab0049) (ReplayFast.packedGroup 6 0x3a1c00786d1018a033c0658c6d07da1a4c4dc8405133203244d38009002e2b2a004c3f70fba03741ca8acb0dbe00243568e0f06f20a2409281830021003e5638e4900260104022803b002a00146b7807d1a5a2b34114819d00022b1c3ff810f0fba03740068dfb001633cc66f897f05420a140ab839505ca169c26987491dae3bb42b38acf15963504128800f0cd618bc2c6865d049a05f2007c015000a35bc000807d158e2b3411487ff021e002c6968cf319be25fc150800d1bf6055c0ce87dd01ba0e5417285a709a60f4c3a48acf15a23b5c77685671d0e383c1f68125079a16343078693001e02ea00bc005159a2b1c02f822915a2033c06586930202031436880010dbe00ac3388017030e0b1431d855905ba0c5c23f87a905ad005e5638015000a2b34062800100122b3c48486d1137226644d386ad06f20a2400686df1c1e038c03e8d2d18da10140648c5d07da3b5c0058eed1ade159c6fd8e8719e6043c3ee80dd024a01b43738d40802739240098ac7000a2b3417289a910623174000807d04521ffc0878cf30e92002c7768ad11ade159c0068acf1a5a350437380191a822b2c00a8005159a08a456382e50b4e03d40d1883118ba37ec0ab8d6f00fa34b40ce87dd01ba0e5426987ff1dae1d5407e81db074e0f34142801702fa19ac0ee824c803301b44ba80179bf62b1c0ab8015000a35bc03e8d2d033a1f7406e83951dae2b3c7438e0f00060fb4092817f0f15004e00a800112120b52001c0151dae3a1c6fd8ac702ae00146b7807d1a5a2b34114819d0fba03741ca8e0f0006078417c83ed18ba1ffc6798acf15963504009873b024a19247808f030bf61664429851306160e6438c870700361cd433981430a4a19740c0825101820a4a009c07d1a5a1b9c62e8acd04521ffc67982e50b4e002c6b7802300da0aec02f87fb0236077c08c80e1020a0d2c2a5833a801f172c076809b10d9003600089b9002a00044848884800737ec1df4001958e3974567801500fa34b47438017159a35bc00582e5045200a400086011dae000c66f827b01922b4426b85cb09fe04840a1810d01aa392448b841f013a042440d85b518da0f4c46c83630a9a0e0413881530a6a1f7426c852901ba37ec70781970c9a0fb41f38537070a0a7c0f08acb1a8233cc00882f901de0f04083800d0616140c0f18eed12aa05a408e8f030bf6281c288846b07321302001c017159a00043008195158e0e2c06781a1097e2b42000c029002e35bc5638e5d159e005403e8d2d1d0e3bb476b8001122a06f46fd83ed001e33cc10d8003080e39240098e0f01c6006400b8acd158e03144838029002a000448a81bd158e005c0098e0f01c6000c2038e4900fa34b40078cf304360fb46fd8ed71dda2b340058d6f1cba2b3c743801f002e2b3456881df158e03142628029002a000448a81bd0026383c0718003080e392420e800f19e60fb46fd823906c63b5c2e58eed04520b940058d6f159e01f402f84d1112219e406b857d0b1e350416f84d30622098c225815104de00843a483df0096015c089823306ae1402010c01500fa34b410d8e5d159e3a1c670821104f606944bc82f90fba1b9c06e864d070a17bc0ad830b0c921c1c39d818b0576212c3c5401f9592337c13d89870fba0374326838503c20be40ad86490e7625fc150401998da10843ee80dd0c9a0e140f082f902b6192439d8019003e0aec3738d40803f397456780151d0e013a00ccd6f00fa34b440382bb0dce3502009c015000205d40b981d680070054000817502e6075c0148015000224540de823915a2005c1b185cb159a08a456382e5159e01f400186b509c21a4c19d803b002617dc232801915a20d8c563843100a207f200ccc6d0032392401084af08661cf200cc017158e00a400a8001122a06f40018acd1c1e038c03e8d2d001e33cc10d83ed1bf63b5c776800b1ade39745678e8708421f7406e864d070a078417c815b0c921cec15083c119c222c2009cac7005200540008915037a08e456880030d2600ec2708017159a137c214833b1c1e01f4696800f19e6086c6fd815707da0d8c76b85cb1dda0b946b78e5d159e131c262801318da202401780f5084239243ee80dd15961a9c4438055024e0de40c881290f1604dc186801102d9000e56380171c1e2b442e58acd0452051405581110bf217b400185490272007c2628018803f005c566822902222b442e580ab0bf217b456380030a9204e40a28e0f06c60b9456784b10032031408a8117065a1d941ef85e105321ea408180a3016e1cda00cce49005200540008915037a2b1c00b80e300fa34b40078cf304360fb46fd8ed71dda35bc72e8acf1d0e31b421087dd01ba19341c281e105f2056c324873b18ba063a001c017159a2b442e5801500fa02ac2f685f90452051472481110052000448a81bd158e383c071800f19e637ec1b18ed71dda002c6b78acf1a5a219c2918505000600a400a8001122a06f4563801701c6003c6fd815707da2b441b18ed70b963bb456682291ade3974567807d1d0e00641208481010e17dc02c868b0c2206942638c6d05f2004c62e86ab031e2b2403087490091000e18780030052000448a8ad106c6131c262848d06862b2c35388870dd5000e30983d9000619c40258995159635046368c5d134e221c1b480350592))) (q (ReplayFast.packedGroup 4 0x55c00a80051ade01f4696800719c209ec064800918da09c43ee80dd072a00045668ac900be2b4476b82e51dda24242b38acf1d0e17e41f681251e023c0c24780110f16143c429851310b225842b880370831000e0058e49001a0054002800719c200246368271158e0004564804515a22b3417282291dda24242b38acf0ffe0f4c3fd81930622050c091812908b226a407f8acb000613d452a843f0cde00b2005c00715920014097840c801301f40038ac7159200145668229018a002400585b7011a12bc00e831a801739240048ac7000a2b3406280071592017c1728ad107da077c0058f011e06123c00883cd0a1e216410680e4801700540028d6f0002001c5648ac70802043c566800b00fa34b46708cf312fe0a840068dfb04f603243ee80dd02ae0ec406280451dae0b9477689090ace2b3c74381251c1e2b2c4da8a55087e19bc35688870dc61bdc1994009958e001456680c5120d001e0028acd045200240978ac7095e001c03e808d0b6e0b94054805d003a08ca008cacf1e023c0c3cf8853036601fc2b881348013005400089b9121218c4567874900121b1c4b54009800226e40028acd0012058a007c005159a000436889b902c50026724801515a23b5c0028acd04523bb46b780011212159c0068dfb158e055c567807d1a5a) (q (ReplayFast.packedGroup 3 0xe41b1854d000a001c3668381000226e442685c70ce222ec1a180bd0986111c22b8299010e04c405f4007958e2b34172800307022b2c56880030c0208a400280010242050c226841f1176206c0e0802a800b2b1c00183f3000a2b341148601018a0cc41838319023604640038ad100060e1c2a6810d06be14ca003c005013a000a002c001002a242436689b91325000e0038ac9001639240018acb001e005a001cac7002a0014003800918da000462e8ac9008a2b341728909000633841388d6f00fa34b40294003800620c44d482d480070004567801500060034707843f014e27440eb400d801639240068dfb158e) (ReplayFast.packedGroup 0 0x2b3c56588f5002a001c4938acb00062b1c1f98ad109ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840082004000000800090000000000000100080a0000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840082004000000800090000000000000100080a0000060000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840082004000000800090000000000000100080a0000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 77, 79, 87, 100, 156, 159, 175, 202, 213, 219, 230, 235, 250] 0x4000840082004000000800090000000000000100080a0000060000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
