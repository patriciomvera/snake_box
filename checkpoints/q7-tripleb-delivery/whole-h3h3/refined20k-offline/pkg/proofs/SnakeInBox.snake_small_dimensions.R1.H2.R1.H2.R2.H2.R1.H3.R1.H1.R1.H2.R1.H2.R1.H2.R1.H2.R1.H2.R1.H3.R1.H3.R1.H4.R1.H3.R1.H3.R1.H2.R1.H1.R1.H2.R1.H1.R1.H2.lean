import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e4748b9)) (.fork (leaf 0x1aa25449815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f637c6d89b)) (.fork (leaf 0xde19c2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c62cc51883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021fc3783f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd0d9a244)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc217c2781f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11e80c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea35462895)) (.fork (leaf 0xf61bc35863) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12689c)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1b21642b849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f470881)) (.fork (leaf 0x13225c4a889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8d6a236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xda19426845)) (.fork (leaf 0x1722a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15226444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd7da8248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c71867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x120810)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xb215c2a849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434831) (leaf 0x139842))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb4d62234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3446784f)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d239c718c7)) (.fork (leaf 0xf21dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee35c5b897)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xc21742a81d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x5602c)) (.fork (leaf 0x1b22844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbdd742e6)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb215c2a853)) (.fork (leaf 0x1762bc568ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19623c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219431825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x121892)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1a233c668cb)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12e25449883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe6dc6250)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d232462889)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10116f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd259d338)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be344678c7)) (.fork (leaf 0xfe17c2b81f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d81f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1942a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f2fc)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2bc4f88f)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdfdb824c)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6284d)) (.fork (leaf 0xc21642a849) (leaf 0x12c828))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7)) (.fork (leaf 0x1422644a889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbbd702de)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e434839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xcad8e240)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0xda1942682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a224446889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1288a0)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xc21642b849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x10ea1b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb6d66234)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c678af)) (.fork (leaf 0x18628c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4346)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1be33c6384f)) (.fork (leaf 0xe61ac32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xee1cc2b837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10c14b) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b435865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe2dbe37a)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1b43582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdcdb224a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x102a03) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xced96242)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a626c49883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xe7dc8250)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a232462889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233464851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xda1ac1682b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f879) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xbe15c2781f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc2d7e23c)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61ac3184b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdf5b724c)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346588d)) (.fork (leaf 0x1b21e42c857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb9d6c236)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1922a444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd8daa248)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43b839) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43282d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe45c1380)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0xb215c2a819) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5d64234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd55a3246)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de3446784f)) (.fork (leaf 0xce19431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4d81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c71867)) (.fork (leaf 0xfe1dc39857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374688cd)) (.fork (leaf 0xba1542681d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x6704e)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45582b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xea1b434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1f61ec3983b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xcdd94242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13625c49883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe75c7250)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11a804)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1bc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3345686d)) (.fork (leaf 0x20220438841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021842e859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc4581300)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de33c5788f)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0xf21642a849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x4e01c)) (.fork (leaf 0x1b22644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbcd722e2)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe61ac31843) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xcbd9031e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21842c857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x114197) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb7d68236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635469893)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x15224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124818)) (leaf 0x3783f0600bd1742d04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11318f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc217c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c848))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61b43584b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdd5b324a)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467891)) (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d877) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x122814)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f637c6e8db)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2644a893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x129822)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f636c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb155b2b4)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x620bc1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a473869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd159b244)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1181df)) (.fork (leaf 0xf21d42a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdedb624c)) (leaf 0x37c3f8600bf1742b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21642b819) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c460881)) (.fork (leaf 0x1422644b889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x114a27)) (.fork (leaf 0x19226444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd85a9248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619431823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e43b875) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x120890)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10e1f5)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe45c124e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e334658c3)) (.fork (leaf 0xf21642b855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xb5563234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23bc678af)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd4da2246)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1322240c809)) (.fork (leaf 0x13e26c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21dc2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c4f89b)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a23346284d)) (.fork (leaf 0xc21742681d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x5702e)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11d80a)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15626c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdbdb035e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678cd)) (.fork (leaf 0xca18c22825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xcd593242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13625449883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe6dc638a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b234464889)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a824))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043c861) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4b81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc3d802fe)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be33c4f88f)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xc21642a819) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x87)) (.fork (leaf 0x1722644a889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126645274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbc5712e0)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63d4798e3)) (.fork (leaf 0x19623445883) (leaf 0x142854))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12581a)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xcb58f240)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba354668c5)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe5dc4250)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b63346588b)) (.fork (leaf 0xc21642b819) (leaf 0x12b826))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x10d197) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11b806)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c6786f)) (.fork (leaf 0x13224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e31c4784f)) (.fork (leaf 0xd619431843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3284d) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742681d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x79072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3184b) (leaf 0x134838))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc71873)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1b432845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcf597242)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6b8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe7dc838e)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b232462889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeadce252))) (.fork (.fork (leaf 0x102131) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2644b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb255d2b8)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043e879) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c336)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1d432835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc357f23c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd618c2582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdf5b736c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a23346584d)) (.fork (leaf 0x1b21642b819) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x85)) (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023c4768b1)) (.fork (leaf 0x11e23445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e43a869) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16224446889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x128820)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0x1b21642b855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e27c4b817) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb6565234)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4246)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19e32c4784f)) (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x19222424809)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xee1cc33857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1cc32855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xd219c32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63dc79873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xda1a432825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c48821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xce595242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c6a8d3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d236464889)) (.fork (leaf 0xc21642b855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437831) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb4561234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1a433827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123896)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3446788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x18620c21803)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3a4738e3)) (.fork (leaf 0xf21dc39857) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4d82302)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2dc4f897)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1b21642a849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x4f01e)) (.fork (leaf 0x1722844c889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbd5732e4)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432829) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63d479873)) (.fork (leaf 0x15623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe61ac31823) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x121812)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14685c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe65c5388)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21642b849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x117197) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb8569236)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b635469853)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124898)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1c61ac32863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c718a7)) (.fork (leaf 0xee19c2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17a2ec568ab)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe3dc024e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x610a212422843084)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xea1941a825)) (.fork (leaf 0x1c62ac51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d89b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1298a2)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d21b9c2b713850dc64f6836f8d361d4a1adc8ad06b50dae4398989107d0da639c873702e90d7640a833686b722ac0ba434b8de22b74379434390e221cc523434193da26643a987390e6e0adc0ba87f512d50cfe2428aa3090d0cf64c682ff1576132a19dca3510c62bc443042ff931a0bfa19cc2b703ed0cde453892d121d0cd636086cf03d90cce39a89ed0ea50cc64578174865f28d41948aa707050ca61c38a3486271cd451d4305836a15aa181c2db05650c0622c845f03ee28ea17fc451099d0bf62408489012212840bb429f869e0a7a17dc9ef0ea50be60cb872f0d0e1a0a17bc9d913890bd615f8215055d0bce34b86f085e3082415942ef882a10440bb42ed8d5e0a62175ca0713ae262c50d42e7801228344ca89e914390b4e51d89d313ca0aea165c86515de21a215dca3b13962bf44e342b7929625340ba42b190ea21bc0bc42a788a614ba150c8df05410a9648c8913148d0a864718178853f0d340b942998d2e253434142978df62b6437a42958222044c0bb4293876a0ecc0b9428990ce28d2143c3b1075e05ca142c38d072605da141ceb71d8d07660ec8d1c8503076468d426f83b23462131c1d91a2d09860ec8d14837306e461a425f837230ca12dc1b9186109660dc8c2e84af06e461641c5838a309a12ac1c51849094e0e28c2284a30714610424d838a307a0e4c1c9181108f60e48c0684730724602422d8392300a112c1c91801074e0e98ba68447074c5d2420783a62e8a102c1d3174103be0778b84839b07345ba4203839a2dca0e7c1cf16cd070e0e78b64837b2d5c0de81c3169107fe0de8b4483fb28ac2ed4059945201620fdc90715ea242a0fbc9eb0ff225aa0f9ca2f013e07c6222810283df229c496890483db1bec56686f883d71a4437c41e9946a13d4196837e83cf041c51741e39a5e34c40efc7fb065e28d20eccd110002344a0ebc7610ec61d943b38179110e222c52341d5945e28d4023838700ba041a0e8c2e10d361d52015ca2f020600ac08441cb810601f20e4cbfd032e2ffa0e2cc1b0d3a30720e0cc0b14fa30320ddcc371872062e0c58a310d6906e661481a11855002e0058be317a5002e0ea81d703a62ea40e38b9b03a22e2c0e68b7b039606ec0e081c5039206e40058ec51d862c2a005c00b163106e60dc8b268393072459841c5838a2cfa0e0c1c1169d06ee0dd8b5e8397072c5b641d7977a2eaa0eacbc1179d06f60de8b33031e2cd20dec1bd166d074e5ce819f173d071e07781d1171103be0e981d5038e070c0de8b5916b62d4c5a38b4916862cdc0778b3483ab073c5b441d3839a2dda0e8c1d1039e072c5b541d1839a2de20e7cb6100062d8a0e6cb6f03262dc20e5c1bb038e2d720ddc1c103762d320e0c1c503822cf20e2c1c9038a2cba0e4c1c903963b0c7608b088397002c58b41c983722c920e3c1bb03862d2a0ddc1c103762cea0e0c1c503822cb20e2c1c5038e3b0475f8b06838f002c58a41c583722c8a0e1c1bb037a2ce20ddc1c103762caa0e0c1c103863afc75e8b048387002c58941c183722c820dec1bb165206f40e08ebb1d722c020e0c00b161d06f60dc8b1c837706ec0de8ebd1d762c0a0dec00b162106ee58f81b994522c6a005ca25161900260048ac5001506de0048ac3001506d60048ac1001506960048abf0015068e0048ab50015001e0048a9f001500160028a57000d06860028a55000d067e0028a53000d000e0028a51000d00060008a4f0005065e0008a4d0005064e0008a4b0005063e0008a49000505e65158a27148505de5148a25148105d65138a2b147d05ce5128a29147905c60058a21001105be0058a1f001105b6500800a82d727fc005416993fa002a0b3c9a7001505964a3800a82c725140054161901e001a0aec80d000d056e404800682b32014003413b9006001a09cc7ff000d04de3fe8006826b1f5400141338d56001a098c6a9000d04be3538006825b1a8c003412b8d42001a093c67d000504963128006824317e4001411f8bee000a082c5f5000504062f6800681ff179c00340fd8bc6001a07dc5e1000d03de2d9800281e716bc00140f18b5a000a077c5a70005036e00385a50009035600385a30009034e003859f00090346003859d0009033e003859b0009033600185990001032e00185970001032600185950001031e00185930001031600185910001030e001858f000103062888008817f143400440bd8686001205dc341000902e619f8004816f0cf400240b386760012058c339000902be19a8004815b0ccc00240ab86620012054c3010001029e17c8000814b0bac00440a382f2001204cc1770009025e0ba8004812305cc002408b82e2001203dc16f000901e60b6800480ef05ac002407582ce0012039c137000101be09a800080db04cc000406b81660012034c0af0009019e056800480cb02ac002406381520012030c0a50009017e051800480bb01b4002405780d60012029c0690009013e033800480930194002403b80c60012016c061000900ae02f800480530174002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8b460841c3837630f2047c2050a46023c10181c303fe159a225ce6509fe399a0afc44b145d04f60cb819102be04f22edc001103a1fd43ee45d9831215a22ebc1930bfa17ea287c6ff0a1d14b60c9808100f91446000851087b728ec1d4853707b62a6429645d58946130a226c19301060eac03e43ef889a28d21bdc00106f50c062288300801300241f741d185ae0742178c2bf05e10a660cb829885db065c17644c9899228e2204c4071552102228ec19301360eac109851c8817102c53584048a4f28ec2968a990a4d041e083810a87e725341f943b1876228d205ac19f016914ae2958a3a8ba71b7c51845cf80021f720d2c1a5135117364308a348af706dc2bd40e781ce28b2173c93305cd0c1e00083068b93028451586188b8f000c2f745c583462522165c2cb1469170e4358a348b83219451a45bb832e04f22dcc1a10d5916de0c9807c81d703ac51640e381c628b2072c0e5145903a60748a2c805f063c0174345800a0d120bdc1a102f514560d28514836306c451841ab835628c2038c00300e1069e0d38a30835b06b451841af835e28c2268c4d11471132e2658a38899f133c51c45b5832e1a0a1c0c3811469134e2698a388b671b7451845b1836e286a1c4c38914690dfe1bf8a348b5f271c51d45ad939628ea2d5c009143916a64e18a3a8b4f273451d45a5939228ea2c1c9c51475040e0818a2e8a4b149451d4239832617ea103c0090b0500fe01f85c11461073e11c81cf17e22fa45f38a2d023228ba0e7c20717822f140e78baa8b47082416b82b4835306a451845a186a20d4c0b9459f947627b439a85088b3b2414579890a8b3728bc171804b02051666636870718dd165e22e8172821304245174595831e205c2e885b683d71bfc0f5438391de23dc523405d946a0dfc1c1832300ba05da2b3c56716a90ede1db8e8a8b270edc7444207840e2f72047c08f1701148e2918b908b23091453f82488b1f360c1ca8d848b1b32ec3b48cbc8b17373c4728dd08b1332ec3b78cbc8b0f0d5448345858e2a08040bc800502ed160667b82e119e915fe6648cbb153632f22becd8310ee361227fc4ff133628d22bcc439066207ea286c2b10a1a05e2264c4d115561322152c2a5121515d618d8549090115ae51680eb14b6039a170c2e1145d15a616082aa882708a41138172881f1a6c37843a582a6090a1c2c3851469072622c84db0901071e0c785b6838b1a4c3b187568383227444c8174821b28bc0f38a6b021906e6209840f148903be6c183a51b09002e0e08569037207140e68c190392002c5d580ef176a2f045e4400b9782071c5e58be100162fea2b4c1bb1885070662b8c550ad231140e08c468ad3073460a825504be08f60dd8c40839b08f42b4820717c207340e38bcc8ad32fdc1038bdb17a5081e0e68bc11791073e0de8bb0839b06f40778bb6837b081c2b4856b039a073c2b381bc8ad7023c5c145698a462e4a2b3ca2f16a201545a940079a06001c68245659a7a001469f45639a960d546a6455f945e37f42258dfa8abb396c2638e5c84473a9c0db8ea883a73abc0048eb0838f03bc5dd81d30a46071c5cb40ef8446157404780ee8abb148c5ca408f96fa28b40478b7e8ab70cc40ba881d1209154e22882fc8a871a6c3d6875a8a7732ec13f8cbc8a5328ec1b483311385148e5c680a1171d0cce34d87ad06651476042807c8a3728ec4e589cd115e0da228cc19f02ed144e22d8311091514461938351060d143e34886f68a1b1f9c4224137907e21142df813702f1142e3b28763056112ae71f84ab1c81142651d89c315f2272a057c401015e101a106c04d06fd082e105820d02e5141e14a8177007203b2282c54304d60912281c4dd08b61202250c4a1094605da236c46f08da05ca280ca35070a0e2452f8a2e89ef2214447817886ab28e44108355146913ce29b84590a5d13c6134817689d7023407144df91ea23ec0bc44cd921a2b5448742438486298c12344c789be28e2261c14d067d12ee51c84d1155a132a258c4a3029a121a1edc3a907b5126e4938933148d015602a85d9146912664e183a907b10ebe2ac83ae88fb001414a433191620cc223dc81902e911e64578819120d11de3f28549079911d63ba8a4688d71fc41ee897912fe291a018c031145911a61c18a3488c731cc644426d997609b465e410b821628ba227c99d085d11363fc899906750576229815c888f12c4522444393da0adc220c96f15de25ca21eca2f05b60432217ca3909922ae426643e5947213d41f2442d899228e2215ce6f034a39c2214ca950555109651782d702190cf619e8a38882f373c20b8dd0884738fc7208985130e05e220fc10d145d10763de81e6820f28bc534810686831a6c1a040a1814228ba20dcda71b75106670381a31c110fe674883f8881b116429241358fea04d44b843fb8fe205e20dac1b51d350fe60da8e9887e71abc34b82f887df283450e43ed93d22794523415d8a6e14b20adc15b02ba20ea1f5c2ad15260aa209cc137027220ea1f2c45109910f764b68aff12e10f6e29b852686df27dc1b743d987a22a8c1e943c98d621e8c38086f887831c043828a46877f38fc2528e40876f3a142a58e86876321ac5668868875f083c297438791d6291a0dace95036a3a5a1bdc819115e1f7c3ee43778d3625aa1bac73d0e76)) (q (ReplayFast.packedGroup 6 0x5da3a8c6ff0d1e07b2351c2b10d451d3e4f681288cc7198c422474d90ea1aaa3a4c39b02ed1d1e26b8a448e7b1bfc0bc47318fc2173a36ec08d0db91cae65d877319791ca62a2857a8447370c6ea41bd978206f2047c223007e023a38fcd611aed1c66636871918dd1c6e518817f0e25079663681e518dd109e6e784271ba11c4e51881770c9200dc0d8470f8d2225cc09886f88e1b388c71946ef8eee05e207dc40f0d3603ea375cc6d0e2a31ba373cc9319351b8634786f9025e1d7236fc68f0eb604bc37c46dd82a2090236dc5390a5d1b6608580af05291b5e0898a2e8dab0b6c15646d399761ddc65e44df9b9e137c6e846d182a2121a363c7e30b9d19ee16782df0cf51b0610e821f02e51ad616782ac8d5f084410981728d5b1aac26e8a308b8328d42e08aed05111aae2df898d0bfd1aa6160817f05591a9e68f831d1a411a966f784391be119ee24f867a8d0b1a142da40fb81f61be2341c7610d051a8e0bc850d0fce198e563884282531d8c331412397d22f9c091812902ed1a862da81748d171a2c517469f8fde236a345c2db02051a0e3b38a468d03371c6ec4101820203f437d407f80fe16da33fc61302e919f651a82b102f21fbc2e1467b893a291233cc76502f10b7616e8a448cef0b5c51746758d5e1acc0ba4673993632ba2ffc83f15d6210211cc5ff047119c63b2860d0eb119be34787630eb519b6099812d0eb519ae51c81890cd328e426e84ba8ccf199c51c44d589da1352333c19509fa10b2332c4ed09ae134a331c6930eb519863ca865f8d621e42328c5370ca106c651881ab14f606c231ec2b10ee218f232ec999081d196e51884e302a2196c0c681a88cb728c42718151061e06140d446598d7a1aec0ba46578d7e132a0c2c18502e50b5616a82b48cab1ae435b8174838f16f40e3445788ae11540b944eb806613aa329c17905621fc42e1454b8a9614dc2d245618ab215842d446518a96160a2cbc45b0b2d13ae51682c509d50c36186830682bb057451d464f829a06ba326c311060d192e51884e902a2069e0d38a83035119260ee81e102ed191e04683cc8c8314dc297463f806a0664017463d86861dac15842eb84fa08fa0dbc91b036e1e6c175463b945a03ac53280e48c73136c1a484ce8c6f022407346359c4238c2131ce171be6098a319cdd31bc509461288dc48c6336bc6e2462f9b5e3702316cd891b3d18ae0038d728c3f35746b945639aba35e2130c2610ac517b66608cd48bd7330466d45e98b0a32aa2f3cc971955179664b8cb084af095c64441bb837631922f1cc4b18c916060dd8c5e8acb312c62f425184a217b46d84251840617ac6d0420383c616046c541e3800e15946ba400783c6080c12880071a4d078e0f18d5e8407178410185e919d917862ef85e719ad177e2ee85e5198517762c285e3195916162c285e11931161612b85df1915095e126825718e909360dd824d18c1072e0c98013050e072a0ddc2250376313217fc2ff147115760af894080fb064c041821f00f910ae38681f90b090ba63e3861e8507268c2ee41c39432278a02dc2e900b506f60de8bd7038615745f74225837a08941418bd8876f10ac1db45f1885617c22b3c5670be118a671d8e4c8c4f38f472546259c76392a311ce1d1c59188670e8e2a8c3337ac14046179b96377a30acdcd1bb918466e58ddc8c1f369c6de460b9afe3652304cd811b2918166c08d968c07096c6b441d999c20762300cce303b117f665c8ccc8bf732dc66645f99972333a2fbcc911945002e0058c808beb002c63f41bd8bea06f45d945f5975e2f1a0e9ce9f03a5097e74e81d284ab3a7c751423d9d3a3a8a0e6c1cd18d107fe0e68c66801707340058c6a839f07fc62741cd8bea08f412f8255039e073460b45f583fe314a2f9c1ff18a1074e75081d2836b3a4c0da43b79d060eda2f8ce81076d164e73f85928bdf39f42c9442b9cb210aa2b3ce570855157e72985668a47394429142819bf20a02137cdf704dd10666fa84190abe380220cc4191c1917b66ce85eb9b0e16066b8856583c6356a12dcd2d04b50966695825884a734a412945639a4a09420f1c0070ac6159469181e31a6515962b28d408ac7158c6a741d999e60762116ccf104590816677820484c333ac10140078bd209840038ce90b0233e2003c0071a0d17a666985e7997e179665485e3992a178664385df98e2095e62e824d83763122112cbed038506ee2ae81bb04ae09346078beb044906ee0dd8c3a8abb2f54141cbaf1785023e5a1808e84472d0404741d38506074c1118eac83a7074c75a4283850615741118eaa8abb074c759442b885639b42ae8e62885710ac73b45678ace39ac2ae8e608acf10ac73a45238a4639a42ae8e5e8a4710ac73942818502157c702428188323842137c26f0abe380a137c4191c1d098e131855f1bfd098e20c8e0a84b7096c13181e31a75098e2b28d4884b7158c6ab425984b2096c0f18d3884b715946a342598ac63552129c25304b2078c69b42598aca3512129c5631aa50946128825303c634d2129c5651a8509462b18d5083b3076412885811a0109460038d0e845b0a04116858119fd08b60038d0c840b09bc102858119f908160038d0a8407098c101858119f5080e0038d0883ff07fc12d81cf1826094a0ffc1bb187d070e0e1825904a2) (q (ReplayFast.packedGroup 6 0x816102825283ff07fc63d46a7839a31f2311c7d30c45096e3e98e2884b30964353825b1ad5234612c8d66905309646b2426f9bd209ba163c2c714590cbe19788288ca7194c51a485795d2215a467ca3b042e1f82435c2bf0d5e0aba412c5a102e6165c43548139136209231cc6391471191e2a486468c9f193c51846c790261b1a23bc7e308ed18fe1a7863e88ab1154195864c839700340e544678a9a2782186c34d08ce0c32255c5bd0955201e25a88068a23116c1d383110a211f2e3e58a388bc709842f146378c6e28b2466c5a5119715dc51c48c985c20b5c3aa48c793d6169a462c9d90b4920965098824918311b418348bd94720a7c45dc4db099522e66f3826e916f04ec0bc48b38e061bda456c04d021522ae10a82bf048910f6517804b08792296517810914ba042a1d1c5230c410e7e1cf83a31489228e126825708c6079462c481b945e042452f841e80bf017c03082448fab28b4043856a8b0f375420cc7d51bca10620fac9170b0d01a663681f518dd019e033806b0489018e031806904891cf6381873c8247008400f812314590e8e6c183a31b090e7e6c28d83073e18ce2be8a348a57360c5578d84874721dc1d18a3484c718cc131447b903611ea292ca3b0a4a2acc29547598eb22b5c3ab40e981d228b2123c24100ca091a44fcca70b1a22766578cc4844b28b45e08224913300dc0f081b289e3099c278488f8a7a14ba445c6130e720bea443ccbb197a16243bc8a4690d30674006834f006a21a2442c5490632154a3a3c4d90e8d15fe665857f194e32ba080c10102f111e648b889b0f7211e40ba487f87521564279487d946a0e14552846890d70c9c1d3864c84d3226c134486982e600ba395c72b0da605e2255c6b30b29111e71f8e410956111a433ca31058206aa432ca2d0119218e04d85b6900f12cc0bb8985100d21862198a4490bf1f4c713485788f2241c40d83748c7313f431c48558c8a190c0ba4853863220d2425c91d122e0f42420c1df081520f61a48a349077101c5528404906f0c8c0bb483587aa29941e74833863205da418c91d120d20be4ba8ad912dd20b626e84809057011c083482988d20ca427f81df12d514060fd8500904b1cb44ec89ce90471cd44f689ce9043000c2108176902f0a54408c0470215203e01c80e4901b1f6c085480b8142027c1994805888a2012404c1490481201e0018178900b1f7c20080a106651fde3fb85ce8ab707bc496881f0ab5200e49683ee900305143ffc2c504811ff60a4848087430e8452247fb805204320fbc99903ed1fce01c8176879b247448b83cc8fdf05d415b87f71032173a3f5c2e10eb51b5e36b8a2c86f71fac1bd47e98c8a0cc2015c4d5005602bc0bb47e5946a15f46c647e193da16a226aca2f02220254084420189ae13520fccc6d18de07e410081768fbf111404f84008fbb06a403d81aa8a3728ec4f6851a8117090404582448fb7045408b8a44861b0e9c195830c889b0274226440d947614dc20647d989b615d23bdc06900c608fa0c3c18703510dce51d89ed06e508960de82250f0e2f4219dca3513320bcc3bd833a8f571eac1e547af811a1f142a487ab95620f323d4c3a90a7a0f32352c91d02be243a30cc1a102f117ce18e87a90b9d148e352861884c71ebc35282628897112c29144198d4a1062130c7ab0be5023e3538260800f1eac353808f000e35e2129c6a704a5177e3d5808f0bbe336a12cc6a704b1180e353860283ff1eac0ff41cf8f56073a0ddc08f0f5606ea0e6c7ab0399078e3d586a7011e078a315c08f0f561a9c31545e98f56023c2f445dd8f56023c2ee4203811e1eac35382031b3d160604787ab0b0117863d5808f0bc11f5e04787ab0bbe335212bc7ab011e095a126c7ab011e0932112c7ab011e08920dec7ab011e06f22c2c7ab011e161465845f7801617da128c7ab0d4e023c12845678896159a1dbc44b076d17c622585f08abf112c2af46238f5e188a310c7af0c4109be352826e85031a946f682808fab1ebc70c47d38f5e386a3e8ca2d022600dc07542f185ae0bc23e7c17709420c64241404f8352013c0d747cd833606740b947cb899e2a2c26947c994620b040c481a881d303a452c80e68d8f1fd4363464b946200f4162864a8f8f32ec13e8cbc8f8b02342a483ca8f8727b434d875a8f830b5c15747bf811e1eac12684630b310e46160818905650e3e1c7839114891ef649689108f73206c134c917120d039651680e514c603a2124c08704d2092236ec5490db91ede2c78d771ab235823aac75515c21d4a3d4c813102e05d22fac08d1459002e3d585f50f6e31643d987a900151ede0ff800a8f67079462247af9472384c22f8e148f57302c0a98c0c8897112c51c408f811e28b2352c6a514591ea60e781cc8d530b6c35447a5830e1e12071ca2d058200cc071479f8b32311a3ceca31006613741e2c15103510ef61e283bd01c5010e0218031005d057651d855702b91e6e21884371489193e0ee864e89d728b427586ae8f330c94208840a8f171f7c3f685ce8f0f2fa408c8be6827704ec4b94785809a1e06019802e8eff1fe44bb477d832a0b6c1f54159907e056441e477b8fea05d2095c12b0de5024e049807e827704ec4b545318a9e14c429747758582062415647619472062426e84ca8aa31544182475f8132) (ReplayFast.packedGroup 6 0x31ba524cd8d13f9181e17181f28baf181c2eb4a43945e1c4c14a8a1c9483245c42a81fa946f331451b4a3f8aca118a51ec219043605ca51bcd7719b208146b04a3394423902444c46319391a4e23185e68c43360c6c286211112291a30ccdcf1ba2109c30c45938d26261c22043f98b260fe247dcd631aed186647d8618945736344fe8db28e1f03ec3874a29946a0c8c1c6832893bf279c002872a913f3274653889f195e277a513cdc30b0d289666c82049447118c64e8cae8b37027c2cd45478a8e291245bc327060d17862f0808e8e1f1c3c45b4a21896612d40bb4a1f8f5a1d4211ac231046a120250ec095114918fe025863e9437027c0814a1980aa043236dc2930db5168e15f85a2942f0a5440d47fd8a721ff2315c62b03c618b4508c58f1ab1283e30f862c94171f8c3fb48cf858610ec2bd47238e461c940ba40a58552029415547ed842a233a398c7ed0e61281639b8a038d2a16d2500c7db0219208662c8581104127fe21381770843373c2108dd09043118c3cf87be89bf373c6e884271042137a4f3ccbb138a32f20a2c1450b75271e0cf817893870544451412b825e04aa018c03113cd25160a981ae91db0ac44a246b5930a05e215cc2b90d6921ee3b287630d0621ec0bc40ff81fe1bca2f7c5ef07f1228e2a6848080b3015402c47bf93862eac45146a793862eac3df462d91da18b2003c9c317561a9c00345df9756270c2ef460f91da183a20dc8ed083506ee5d581ba8c572eac4e1862a8bd32eac4e185e88bbb2eac4e185dc8b032eac2c045e19756270c2f047d79756270c3eb42579756270c12b424d975609320decbab0379118e4e184628b0b270c5d585848bef270c2fb400b9386002c6488ca484a323b44e18bab0d4e09420dac9c703690fe64e383f893fb23b46d149fb9386323a4f9c9c3191927c64768da493d31a644b549e7808200ba33cc7630cf127960a385ba93c7054429c84808407055c2dd41e3938623b45d581e30c5a272410149e184da329a4efccc71926179a479c3a911e5277613a8a4493b728e42d083e48bd717ac10249cd89d206a24e5c14911650f4e1d6889b07a5231651d889b118927266b6852b1add271e74689f91d1d15fe65a857e8ca314dc51d854d0ca22bfc2d249c584fa09e40bb45fd842a17f24e1cc83042e3212242c48914fe121202bc05702ed21f602a85d110f92706043859086eb12ac1ba49bd90be38da4dac81d103e05d24d6c98509b626b20c6c2ef079d06160c68184936717b404749b1863626c203ec09d075601f24d8c537091126be2e88288935b14dc18d8459091126a616b8189058215cc15a424982a209224d3c4590a721b42124c2c5049123d621a88f4934b2eac5178bd30f0e093209ec1490279199e40a83550cce28d2112c2251755268e4148d7a8da31374368478582a21e124d0c4590bf926761428273071d266e51c84590ae619aa16ac19505a923d618d87ae830f28c401981868c33108447a8618932b00fc01e8842931b05dc18c82fc906728b40898956868b20cc177834502ed102620a809508110d16250834492ff08146628cd892f70e9c0b9497985c21f0a200c4011562100a2d3c5a70b5125d651680eb011925c60a3848092df01540268288840b1a9c102408f8d4e023a116c6a704591806353860083b31a9c0ec41e38d4e078a315c6a70c55080e353820292d315240a8847f156e12022d3cae30b4d258e0b9814712c5259e2a685a68c3318640bb496388ae128419f495f874e256e190830692b3085415f82aa8a6b14d42bd4957945a00dc31d4955947211444a9c4dd099d252615e82d4928f0cc40cb8824928b28d416585cb0ca50bde51d889b05ed1a2e51780510d1525060a882bd0d5e0214120493f9476284c45385a8927b086c1da809b0a5924ee0a784a3090d24e62c58dbe8dcf33242bf858d0dcd24de5178051021924d615684290fd524c6158850d0b7e17fa459c5490481117e22f8a388e3b172c45946e18dc22b4436f465798da1c7463744e394721ac427186569257207c2e885cc9253245c40a84cc8e93123471741279c7e39044c3812681df360c6c280ef0e91249637d86f900aa13fc1bf45d385c2222a2d9c5d3158e16ca37ac5cb0e061bd2491ca13018a030c322855a923f00140bc491181221222485c2e1081d138e2718a309047284c4114385946a0e2452f838489ef360c27b8d848d131a243b186ff0b7123fe17087ad05e923f651682bf11f328b408887d490c310ec43048f78d3216d2479c3ad0b5123c62a685370b591a9e67382c719c9073635381cd11de318a0e6c1cd18f523be6368c6f151e3162476cd9b1b320eb2093ce3f100e390208fc11f024e05d21cdc877073628d228bc54d0a2e16b23c2c08d058a0904033ca91047d018e0c6878480bf018c033805f016910a621482ac91d71eec49989f30b5523a615e86af0555239e4fc855712d507063f181c10b9d23964f68727025219e43ad42d584120b52470cdd51bae162c6df862e91bf0afc155438791d20e1a02ac055145d2376046824091a732ec13c8cbc87ab0f4c53383d48bfb28ec29c85248bf317f42fc8cbb197a32cc54d8ca6911b0afc10a82b48fa728ec2c18ae70b4d188e31185771471188e50982aa8c43360c4468d848a47148c31142818502188a129c2810c41)))) (q (q (ReplayFast.packedGroup 6 0xc643244aad945e2f4c3c3858094d3284c520413d8b2e04f23b6c76d0c7916de6ac8a68870328d41c08aad0651021604285b683f307e451885989597028408147e194761cd43f047dd8e6a16a202bc1b10fba015a564ca3b13d624fa4f0c3ad082220d24c9c2ef10691e760c78596880f101c0af85cc878b0f14518472994620b143ce44e789ce1ca244fc4dd14712076439899305111f0615f82090f8117ae40e885488c72f045168a2f17a61e1c0474205844a09846318a4d0aca118c44f8c930bba08144f085ea958f1f342d14ac593b22a22441c6831106075a251c14f0946120a561c44503d12b060408596957b099c02f47ff82a21ffa06ec0d701ba053c11f439792820e5c13a420b94760adc1054a09894e12b43ed4911922212024bec97d03491d7604c807903b519b615b88f68a77053c13c823e88d325342da40ad88d202b41bf42eb810e0baa1c7c41b0c210e361c68393071d0e860c0864903b50e76031817284eb32ec65e853b13ce09d41ce83a08b6304cc3ae866c85bb1e5c2d842cd859a0b721c7c277071d26764b28e2e85ef28ec3968a1305ed223644682e29243276455b405f89e2017c0bb420b93d6142209ec173041604f2446c88d147628bc028844505b6040c05083328b63248450489d50b61254e048823e8abf09dc11f41998302254a0c8c19903210d9626384ce86c716d40a9848684f70d8c1b280e484ef09ec13b817685c728bc02882e3157914b6727855e8437086c296462d933a18b202fc08700bd2aee2aa8a448433086410d85a0913b326c44e8a24911b223451747f7856e1fda446ca2d0d1b15cc44640ab815602c41c0426784ce2aea342c68d0d092afe14a856a957b28bc2228a1a94cf299c71f4191832205ca55dc14f048522360ca82db11191b1e4a586c6956f169457f8582956b33141164ab38ee6247c4e24a71905229c2558c7a10eb52abe51d8a13118913fe27f8a38955328b45e089a48f93054c3e44aa78036006400e8712896f364430741bf947228c425b817f12e606fa552c9b30b1a023a2f4c08f0bd216344d949739462137451882bd12e52a7e0918a32953b15cc44d8a3a9537266c51a4a8788b219a253eca7d1469270e34d80fb02771d4c09d875a896f28e425b89c30ae6226c22c85fc94d328d46b6857d141d27d64f6869b06e21f0c07d813b824a04ea4e1c4b7113628ea4b9c151035d21ee36987c7085521e643c887a925f03bc0cf84f6921728c426e81510f911f4e53481728b1f28d46b7858f14a116ae17083ea898324bc4fa87bb0b5512de5188a39150e2a6c26084b71476285454e43c5858a0f12260ca39153612dc2608a87147613fc518857713da270c3e988cd129625345168a3106d21ce410b8479023e03c44858390827725cc09d866d02f12a6e5168a39150e28ec5188a9b09ba284c54eca3b0e6a27b42cf85a508be270a54dca311472062416081510f3a23a42818548953328c416081890f3a23a254bc6af11bd2a4e15e8a918d5e0aaa245c4dd02a2152424541d38e56000c4f341b5836a074a547c09502152a2615b8822950f28c422c84dd13c51c5638a86f294fb0ac453e4a7b8ec208a453d4a838b1a17aa095c12b0eb509be6ea826e950308544214a7f91a235ea52aca5509ed29f62e582888a6b0b2429a48ed91da28d253dc227053d19f651a82b10cfa172c2e046a18cb21a823aecad10eb929e60a989c5047d1c2634d80fb0df21c240bc43af8a7a0ea41d74a7781420dc253ac65902ea17443d6840e94d328bc534425f8d3604ea11ec23d04bd1c2e348896c8e131c243858a4690870b040bf884294e706f42b24a719af629be6c889f294db14f4046824494d70ea40dc840694d3026c08549f180aa1bca038c04700e1227e6498c9b0bca227a4eecdc91bb126766b7861e8f7b190c3de408f992617744d989e1011d0e3e4ce8271071d250665d8cbd0a762772215c42b18d921a600a800d1281070640c80cd03811806008800f10d10966300825883b3076412c46038c02180a12ac1d90c0506d60da8254847b06d411e460f93e2183a4fdc9f11b7127ce4f88db683ff07fc4fd41cd839a27ea116ccdf045926a663c89f2924b07b4492495f844226a2495c92b146923ae4cf88ea910b008400e88848be7032c06685f286af0d541ab4491892238ba4a4c30912bd11561d3845483fb01540fe411f81ee047a0f0c037022607840228070895f12b425782948f7b245c3de47338e66184c3d6836e905728bc089882a863f0c7c18342398c2608e23ebc17f1291023e3eb808e946728cc71f4a6792fa3902530c9f70f5a29822efccc50bd508162ef820485430a8446d45258a6e1492532c8750b9621b2531c4630bc9298634d87548447088c1374a59808205da0d6c1af14b206b24fecd8f13f929762c68cc4823b2fa408e8be694b7122453d848294af244c493890e90870b6c15a45c78b96171a3f3c7e710de210a52ac1a101dd181e3038a2e8bdb17b404745199c7e390421184b50966146250dca1b145d294e12d8e368bdb1a4c2f64807930e006440347e583be1002295c9fd0a561f92528cd771491227e44f826d198928065008a2e949f28ec22985fc939b28c401e89cc8bfb17f451d474999ba08b2248c74909221212526cc7713e5292e375872a828b1abc0a2442b8856) (q (ReplayFast.packedGroup 6 0xb0426e84510baa0bbc02c85730aae0ea42d6864102ba0cac50582290785016622884dd03ba28b4322859b0f1e016c51682c109ba11442cd81dd05361f7c02c896880b70b2402d80a712d1016e51d85d5145e28b4160807f0baa28b41608a2f06aa0eac1de805b07560eb45168a2f1606038c21883bb14b619ec1ab407f92d22a8c18c80590ab6282c1e18291012a01fa1e1ca2d06aa0a540bb863b081200943528173032e0cc21dec31906b30ee450540e3945a038c074811112c50d5e2ea82ef0ab60f2c35284d480b70ef41e1802512e205ca02cc5d5145a28bc55183190636156c14a80950c76043440d802500b20d5c02d8358831b022c0c6464f811a263a2d6c55707521e622cdca2d05821b5c4ab440d9476104c206455b8baa29f2022c045021913ee27784fb148907760ee8573145e2a04516452182e6165c4f2450f8d3223dc3a1875a89d728b427586dc83bb077451d87890f061e3c3218645145e0adc51682c11086148426e87890c8628ec32282b7145e077451688430f061e343c782f70fda28b41608a2f147606241d6833113da16b447889e10d32143a290c7d70fda0cc44f6869915ee1d6c0a88833011a08fc4f089c48a070c44281450f8b6a0be40a987430c9e061c38d875b0d8202d4188806483bb13743c486430c8a0a8c14d828b0f1a1e3c5168a3b056e28bc1b98a9d10661b7451d8331031214840ee86990a1d14861778a3b0662065c51783ad15f628ec29089e1106a0a541888ae48a43153415d450f8b6a0be44a244c193321bc21eeca2f05ae285a1c3c2170a410bee4f5859b15c616a2098c2bf0d5e0aca07bc2e105b61972079c999114e24b451c8ac3145e248c40f87f913d6030c06280f301ee03cc453892d147228bc491881f0ff227ac5068a07142a04c40c4819514621744436865d0a1e21cc1c341318efa174432e82e107d503de2ad890f01e2246c48a886d0b9a03dc43987f9125a06240ca8a310cba143c475838681ef04c4260869b145a0bec51682db00a204340888113125a229c37488730ff227ac37187a7148e03dc158863d034226042dc897707ba054c22f85490f9d04c649687f910da21bc43988a7121e246c51689eb0cba23ac34d82e10f4e1bdc07b82b10e7a06840988a3112ee0f74160839110662a0c22f82170042152c53e4a8d842e0afc54642fb93d60afc18182170eb60bec306863c870f1e9c15880f78c1a0e1c46d40f3925a28e440f80f701e607bc50a87f90b9a12ac34d8a31060219aa561ca39145a248c1788a2e889b11344124abb88322ace20b8dd48a4314842d446b9842e1cb436e41c78d72071a546c7890565133e1a584ff099d0bc63e08a8b05e12a0e487891d141529f60bb84a11609297651d84590ae617f223fc1bf09a102f618e89e2816702cc05e847e94b313742ea4a0b945a0a5456d81768ac315642b089cf866228ea36ec2c50db9231e2a78aba914328c40a681dd035920860ef894b03811efe11288208d4f1a9c3df8a308cef015433b81029007200c51a48978ae613ca020c041145d07fe0ff8c6d039a073c6238c45151a31ba057c0af145d0d8e35b836291032a0c102481d818a22023dec8970f79095e12b8a5c8cdb031433647f781a229f23b6c0cb0fed05be0b7876c8e77207451a45b1942609a2234c73b08d106660cc8a38825b04b42d84893958628d229ac4370a6908e644b8238905f224c50544e78d76296205ac08901690b2616484e68eef0b8456542dd93160b723afc77715651b1e45086c680c70d4c03141c1818e07022cdc8c714750f5600e801903f1007e011801f03f10c5618a841107a90fb62cd8a2e835f121c3af81ae82d321cc1a183ed105e05a44e7403b871200ec1bf4529947627b429444e982a213a42ba4a85947210b454284d2834f069c5184a3f947e28ea585c4db0f9528fe1b483728fbb1f7451d4821904228fa584c73d03d92ade55b8a3a960f2c1c0c0835509fa10b2583c81514691f7e2a483110fbd2c1618c8a5a891711440bb84a10632122a3afc04f0ebd191e18d86469607022425084848c6f044431b4b018622120a1e8c41507a12bee041886295f3057c2ce48c1918205ca57bc54d0a7a16b257ac4c709952bce0af890895e3062c2654aef8a4215a251fcc59146231142cc8a3e91bb0afc29e821511b9263e10a853d011510160ef87f908090aee51d872713da0aea084ca2f022e10fc08444698d6e11a24bec98f12f9296639d829885fb05dc18b82fc815f02bc52c86d895db1f1c0fc41c982a60c3c0e44aeb811a28b2574c4bd005d210642085ce808305dc14a804102192b9e48e81fa850b0a1419749e191360c644f04ae5945e05cc025810c90030234400839c95c324f41ce4adf858a237256ec6450c86176e15b81750662176a56dc08901d11fbe45387ee873b16841ce4a9b89ba25c236cc6d9145d2a3e5178111151d24c604d81ca9107249c484419989fa06623d8c7b105cd220634b86a08fbf054428146e78ab21f7a273c43709cd102e40a8930879f205454d41d7910622040eb406b993632d4373406580d601941e7432b874e0cac20540b5882a025408880b495b30c6c1eb4ad38ae623322afc5410abd2976112826118c6293464e858514ba0812541c5dd150528765178111143906b60d68a3095a3117c22c85ae959f) (ReplayFast.packedGroup 6 0x190c322889b15120c9c4d38a2d0a9a2b8422c84dd11420b144b880b7148502c6518805d0ae61cd44f68333020a059439a869b0f5a0ab436389990162196436f894d01f60fec0bc8985134d059651a84450c8a226c54489a7145a0adc2a6845902a2137449e82c500c6228c05b8165000228f40c2824682cb28d43d6865910aa065c2d083d1081e270c09ec05503d104261f681ae817318c447040b38c8619143c640b1933229d202ec05d1296253442a405d913601742a6882280bb1164107809f0ab215cc4f6852f07660ed44098a2d04ce04f434d805d0ae6083c2ac852f07660ed4516813d0d361eb44f688130c8a190c39a89990d8e24a442a86590d42057c17983a500aa093c50d405d946a111405884ff00ba28b441589ed1026190c2ac8573032e052442a847b02ca20bc410824f04d6099427884030212081c3a380b2816328d4222882b0f5a099c12481770162015402686f106961afc3348a30816328d41918445013e286c085838105a20b941278117016202ec05c82e30909017651a844502e616840268a8f00ba042a171c3050e8d0926547824900aa0d2c518413d85c604f22eaca2f00a2181a1b1c36307db02dc24042e385c60fb451a815f125111be2e880f7145a17520aac14102aa11bc2dd435b819a0d6c3b6481f9b5a18c455947fb8f12215a07ec0fd0b99163e51a88150cf914ae2c7852b14911fb62b9887e8faf0234459404980921fea17cc2f911b91f3e517829508490fee4cc83330f8627b434d80fb024a1b7c1fd897686af05d434383568c3f29244fe89c90c3d1f264d987bf87aa195c4ef4647886a191a3ccc30f0901154629f85508ca728d415882cb1332172c329478f82de2ac41a1446588ca15cc29046698b2e19a23c6c89b15890bde51d82f715fe2aba3aac54d0a6e0aec38bc2b71475148610a85208a0b023428247118dea2b5c38e470b847a15dc0da42f98d2a0be2290c3a90a411ba66b78a350c0a182c50888288d830cc41b94327946a0c9c36046e1946a1114028832709fa1b061a8837e8d4b31642cc865e8b6b01ac3a440bd88b202f2221c15f020506ae2da8153067e12845108442805b00a401681aa8d3b1efc2f3403b807605da31eca350ff2266449540e98d4a03a2304c3a902e6104c57d46058c0a18244e48d7a8acb014427e837e86130c243444475844a15920b7c87310e205bc23a863c821f044404a810e8d13008c00e89928ce32a3c0bb465f98c62932122c08d048a29b44b346498a92099a2fac7ad0cbd140e0cb82f90b6a05cc51881530a0517ce10485d5857e0aba2d6c1b70685114e51d855708a60f6a2cdccb31991160e34786888af728d46b6857d14a115866368c6f0e221c5c523415d8cae05722adc46d075d149648c8913078114862ab888e81fb03f42e1451b946a35bc077860a8a2f27e428b450f946205444e644fb85321222279c94b0fea17ca275c525147513163ca85f51395130629b82a685f70adc17d431f86160c7a257c30b12b5091e12381ae840722ec51c41438286080a1e8c4ff15090f2e1a484e28787027c517427384ee09cc13b827109f509ce27d827302ed0ef604483d0877705dc324803710cd0d5e33a8a028677153418d87aa865728b45188019003a00dc02b8956859317542ad80211415069e5188995108a131c0d342c3861e22da153c557054d0ab63ad81250ea5071e061847b038d0a664c3870a850f183447188da84bb037c06b87aa82d327dc3fc896c82cb083c121415d8e32271c0fc4157914e0bea09ac4af0fb5038e161857a80ff0b843d682ac80f327e434d875480b719c4158405980b628ec3c687830f12077402c8a2d145e257c1e7899b06de183451a892d13321b8433e405b80b21e2402d85730c861914071405b945a01643c7807f00b610e41ae899b1469016e03f84590a6e13742cd818900b6089c4f2814712e20cfc18c8079141628ba02dca2d058201fc02c805b09ba1e243c68189026a0c7418884eb02ae063c019815d0c861fba0abc28702e6104c0e582b509e6028412e8a60826b116426e89e281c70adc564407f80b21e24564805b9296253442a40598fbe01642cd81dd0f121e0c3c6878f0312190c3228a2f145a137402d8a3b056e01fc03e81650546055c32280590c86016c51d82b70f1228b40b282a30dba0b4c517878f0f1a1e0c0ee84dd0582166c0318033146a18ec4cc82e70222057442a87e9136a2b743fa85830ca21a6c18e813513ae288407184c514b5055e0b985970a42065c0ab88550fd21584177865112e20c741de847b10810596516878f0f1a1e0c3c481dd00b2190c3228a2f00b601fc0c485a282bb1a5c14c82f90f91038e51a899900660adc0c4878100aa25bc19d829702ca05a41e0871110cd01fe51d82b713ea0dcc28d89ed13320cc42a68a350a1e018c434894680b713745168a2f0c8a190c02c81dd0f121e0c3c681890ae6257c22c8a5d056e27d427f84d080b3016451682c1145e166c26e845108aa175403f83ab077a2c0c07183bb0ab625c4088805b02e501fe02c84dd145a28bc0ee82c10b361e0c3c6818902ba0a6c1518afb00fe0c644b4407f945e28b426e84510baa115414a81770c760434204803300aa297c290807f1469057602c84510ec101fe34e84c080b700cc31d40598b361e3c5178645145a))) (q (ReplayFast.packedGroup 6 0x2761048a310db9021604e83ab010913360ce8042898b08843f6424988a213d41a48b0a841f28ec1078248898315042a34045945e044c02244a588a212120ccc45f0331046e519811b088d12664b682990d6908961128a4d135223bc23a448d936607e4349447794c625fc19d846d84da0f32234ca4d0f6606f2233c6930f660be221cc0510de108361968445041910563a486e887070e0c39e420d946a1684106817283e301440f8440390f219e21fdc92d115224121e8ca35125a163a1e6cca70d250f2e0af859c877b121c5508482837b06f452689a911de29ca1ddc1ab18c626a43528c4714e50ed61798889188e16620e1c5f703850ebe3978502837706ac0dd43a59b2627ca1c3cd9313f50e066c9860e86ff2344302435b91a235f21abc8290c090d1e4148d7c845b331c116433b998e28920ffc1ff193d0cde0ff8ca0801707fc00541cd839a327a193c1cd19410c160e6800a85f71a9c2f242f98d4e179a179c6a71939089611285e284c3089413041bd837a178a0aac155147105fe0bf83ba85d30bec51d42e58e460d5a171c6691471095e12b888085bb20543de42d18d621e8c3c98790827b253409e42c7950e28e2161c2c709890a5e4ec833a85070d1c161426b87521302127c637145909264d08a3a838f03140e340798ab201e20abc157147509161d58afa84871cdc3364239819e1fda10cc0c706b5081e2d38a3a83fb0d3c0ce803083d7117c1c341e98e4a08e20f3ca2f17a61e1c2c241c38bf2070a0e4c15f0ca5070e2da81d8835706f413041a7994e16342cd41918e42032435b86870cd9063650981818f2a1c842fa83f30fd2284c39a89ed10aa014c4a585a882fb0a5407641718bba2a920b5c5b314610596516843901cd055622887cb091a12120a0c9990e3904f634b81f6824302dc24341078aca28d2069c1070ba6079a066c9990dea07ac0bc40bd8d0a0ac2029ca2f00a628e2059ca31028e05f44b88acf035902c605182428157228414a4053945a1cd43218645056e02f402988550d3202ac346880b0f5a266432c86a1081e054c02a810b01662372057c41110a502ae51a82150c8a014c42a86990c860adc39a86a102a6196449e853d05f228c403180b115bd017611f82790eb5014e05e805d011a24f429e86430c8a0adc50983a90e6a27b40668001115e2064411878b015e28d402980d313da01743218645056e02f40578a35024213f445788230a7a0ea439a851f146a01442ea808d0c86191415b8a131016150c452874b0dae03840c6824501562712029c49908ee0ef420887ef0b9e077c373813d146a064402884fd07020dfc2d0821902aa05dc14a805301c904f640587ad0d36150c1998805055a1d2c28f85c91002187451882830d621cf414b892500aa07f42d0810b00060a544e281410485048640c88af123a133415b80af146a208c000893d0a7a1cd43d6869b01a6155c2ac851f0a860ccc156874b02d6235c2e488010c360ba451881c312861ac438789970aba05c423340d38752085444b40af8ae620644578001011a14f450983a90fea13cc41a83cd08b2105419b880b0d362664473852f12d628f425180ae817b1a342b98445146a20540af86430c8a0adc39a89ed0f5a1a6c05e8459075d02f651a89990a860ab432986df026619643fa897681672664322864313da1d5422c869b056e1cd436b81150222045c059899908b21a6c3d682b7075215cc39a84dd09b2135c51888c706ae1ac4388864106f6088447240b3816622bc3fa84f30aa625aa059c8550cb206aa058c6430c8a0adc39a869b0eaa02cc26e846d0ae600040b98185016212ec51a40b390aa196428140b18c86191415b81970fd22b74411831d0a9a2a6a02ec5730e6a27b402e80b1145a24f444d80bd016224f444d863f0c861914544846d0a9a223426d864b146a02cc0cb869908d207240b940bd8c86191415b87ad0d36116426d82ad01a627b439a869b0f5a0ab426d84590c8a190c54489d113aa153415b8a130ae61ec44cc80bd10aa17ac059873114ae0d3c271870881a71eb451a844506920f2c06984ff09a5034e34d870f027a103a05ec9990e6a1a6c3d682ad019a207435d815307f61c3c25284868167215456e8001063a1ff40b940b180ba1cd44f6891701620b7422c889b0c86191454482b713a202cc36387b1102a215432a869908d21a143c781530cc60c7445184c708160ab43d640b3817a226c32286431512153415b80b3145a245c058805d0e6a27b451a8445111a202c2a187ad0d361ac4156812108d21a140a98215048609f413c80d30e7a05e44928003106d048644686b10c86191415b885508f62084398810081a709e40698005102e1d7a080c73d124902f6516893d122e02c402e873513da0d5405e835508b2245c05882dd00ba1cd44f68101018a03244a6869908d21adc34281530a72226c54487b1125227443c78663063a228c24184c7081617fc15686c90f4225f424d41018d8e215205eca35111a168410c86430c8a226c54480b3032e150c3d6869b0d620adc0ba854d055a05243f187310486198c3b98100816302cc05881650d8e02f4064812114d102f605980b102ca01743638a310e6a27b4322889b15121ec440a8855145a27544e8869902a2137405e82c50f1e069a0b2ca31030228d4222805109fa) (q (ReplayFast.packedGroup 6 0x324c6228ca705f228c43e4808e84ef159413b839e816f13942408487016e12a40bb42f789b61132126cc93188a089464d8a3105ee09344bf87c7192611dc4bf81f98da607e2034cc93037a326c12682f708ee25fc0348940813728bc16d809a850f0a1c45c44938fb205240ad40c981921cdc1b9428b8f9a1684217415b8a3a209209cc13902b625b2123c45914620a2c4d380b709ba054429c821503120af4123445784261abc22b8798891f123c2498486891b324c2138421091a15d446984de8a8f1b7c2a3446d956a11b411643c7878e25a20c8c1911b65186e2e5869b02820d2c0c585aa8697266434d834a82ab1f3414f830f02a918165038a0d148d047608e81708b8338942e045418c0a186c2a0879f05ed18d63d383428c671ce41b486278fea0adc30ec99904c9186e13686048c330adc09d461793de26643fc869b056e25da1f7ca350b9624b41f7460f8b961c52303c16f126918166538caf12fe21ec23b41a984c206a2192c32502ed17ee51d89ef112a16922fcc117145d17de3b487ea84971abc12545f181060a5a2f7c3190f5d14ae2e58288868b13843854325864a0d120c8c52b032117b6347893481c322444fb80e081cb03943ea87f28bcb179411243d9842e1d5a143c6190d0103863fc892d050d036606c80e107b1129649684a48bd728e43468a2e8bcf14dc56c45e58f66197a0ddc1bd0f6606ea2f1c4e104791776314858f077e38ba2bdce230af5175e6b68a350afa182a0bfcd5902fd174e31a8e4484b7096c31345c184b638e22c7c85f0c4d15ee42f8e388adb371c30b45679b8e376a182c3050bf5002e00585fa8abb0c142fc4545801617e229ac5f70bf114ce73c85668a0339e42f844e19cf217ba26cce7b0acd133673d85ee82c724140b1890688e7284c51d446f8d6611ba144c5c10511101641d8404828b003c0a244378a0228ea1e9c3a907a506362b7818c874b15b427042fb86a61332124c24914710bde14d82fa838f19140e342438192090a179c3a5080d0a6e11282f283e327dc2ae41bb837629320eec41b0c2906466ac853480b727dc299805a82ff35842bd8db281270774049819102fe28e422c845f14261f84198818f0b2e14745174093946228b416081dd0e5a07c417b8a13147205fc22f8195057627b42a688f308b602bc55c83dd154e1c4c177883508e6061c2cb86af012507c60bf84591471077651c817f08b228ea0c6c4d90a8a10dc071417f82fe174c0c6410f888a0144087417f947206542e98a3109ba07c45168b0705820f7450981dd0b1e05fc18c85d683e3174c51c829b032a28b41ee8a310582284c0ee84dd0bba28bc0f8880a8bbb28d440a858f02fe0c642ebc1510a9212022c7ca2f143a163c127409b813607c22eac4db098e102a2e9ca5d1471173e6ac8a351ada15f453845c9816a05da205c917081516d65e08aac8b67262424d409d813a26ca29acd610af5138627085348b4f329c2f6458f923a2bca2c2c1f1145d07e638c865703f1158e05a84a0880f35b451a8a7f0ac5101651a8405080d0a26165828902be1f92295cd631aee14aa2baccbd0ee632ea06dc023004203ba068c0cf01a213da06ac0d501b613da2b2c019003603ba2b1c57d14dd07e648f81f88abb14cc3bb81c487f7190c1fd455794260cc4483454f9aee14122a3c2ad02f11506531826c8a7b187c6d9446998c611a2299c9f70251149e2c68ab48a0b29241c343a594fe0e92042cd610109140e4448a62810b0d6c0424501856e167a279c8b113da0cc415b89e88897211c427890887f30fe4727844a897328d440a8af2894b24744874185946205cc0c28728889b128425243a594de1edc1d2426d84da25fa20ccc9308ed02e605c8418887324ec4c643dd94621374450420d946a13d410643d38a9e14cc29341a7834e324c03543479ac20d1a1ddc05508710dde51782db126d0d8e1d4889685c71ac450f42d984521f3216acd630ac50ad62328a3512961fd41328a3513310ace14982a6855f0b84107428b89ba278a132c9ed06ed02e605c881e84bb0eac4bd40a38146254a107c2b315160aba0f9ca35133226ba027ca3109ba013a077c0ef0c6506a611286a5188d050e0b98457029215d2080c59914e61a4a06bcc59077502760ae8692810b29bc1d289c91aed017e45f8dac8027004c151829b00be02740428824813b0274009857315160a2c1518a2f013e0a6c0f9804702020bdc22e814305de206c51d857701ae004c151857314760a2c080818c81af28c426e8147035228b4517809f07ba083c06f80d706320f4c328420f945e027c1ee831904b9040657589ca813b004c2b987351475004e009821d152a087c412805f945e01340f9401380be083c04e81010026066c0c682e3146104060428824813b28b4008800d158e28ba02fc209145a0afc02f8a2d057e08242a4809d157a13ca02fc5110a92021404686490a0a1f342c889cb056a09942d0844d05b210bc26684ed00be0bbc3cd83190f89027604e82d7145d027634d820f041228b415f82d5013a226c48b87fb06460ad40cd819d0a06284c0fa836315f2001435887ad0bae04021b1ca1311361ee42a4891708f20adc273869702a60904040859702e60d8c18584b9090602ec28045039136284c02986430c8a0dca279ca2f088a20aa271c4ff0f95) (ReplayFast.packedGroup 6 0x2adc2a68aa707ba01bc10e821f012a28ec4538a35013e24b440188150cee2a0c1f480ae80df01bc04440958b420662044ca3901260bc42f58e1f194e01b462381cf0b1a0c1404d8a35082e36fc0498de10dde36b451d8cd1102a089419381a70e92175c1c783a3011222c404a82b7015622e420c864b0b9d02ae04d8a35102a17ac70f899905b628e4055819f09aa08e40af8345133a24aa055c09b146a205451c819500da17ac1ee8e1f14620b6c38483451c5e07844b2887703e502562f58a3b013628d440a8089147201b451884dd032a0f7438989ed01261aa42bb82c10e4e0b6c15d82d311e2275c4f0871b0156290c0cf8095083e057c32980550e9e18d41654089947201b451885eb09ba06541ee82c1147627b404986a90ade15c42bb872705b60e4437781eb0ca202cc044811101d21352059c71b01660c64344848904ba12b4253804b1401026e16d8a3900da28c40318093032a1444098406d9472024c178806d00df17ac51d89eb0e4e195c45386ef00de02dc2f586ef00de055c22f8a3b13d6229c393854b156e0b6c0228a39032a13f4028810f088a161404d863f0a2202841f8836f0eb202bc371873f0e8605dc0b5875d09ba0e7409f833e816f28d431e899905d2184c0e283d080df17ac51d87270d3628e40ca80930aee281c50686d500de28d44cc892d0ff20c0433385cd076203f437684030f8501be16d858506ee0f9c1f880d880db28e404982f1147202dc28885eb00da28e422e845f147627b41f9806f147213f42bb828b013501be103809b046501b651c80b705b6043c2f58a3b0e4e27b4288844500a213f40c680930b0a026c1bb863f01420dc43ac86e3045e1aa41c884dd073a15c4036806f067e28241d042338f3a0cc2117c7450e8205aa05bca3901260bc451a85eb14760fcc16d8a39032a024c05b845f08a2116c063822f14720b6c0ca80930aee0faa117c529031e04c205bc6ef11ea17ac51d8a39031a1bbc6d682db012633440db87150ae202dc51c8e1f0dde36b40498cd10b1a17ac16d8195077e0afc107822f0ac63112117cde11b7e105c51a857d1ada35646538261060a0954305838f0746166451c8225064e069c3a485cf083222e42c785330e1613842b6857b0b0e370c515871f12fe2aa451140b79c5e011438c82bf0e02083c1198237045e084410987df0da202d457280b702691c6651a88150e2638fc7208a671466260c4c3819f0d06194a2b1ca3909ba08cc11b822f0da222642b1471585b628e40ca809307d51c26519804483c3078419247019b7e105c51a857d1ada35642c68ca704c20c1412a860b071e378451c8c45044a0c9c0d387490b9e106445c82811c3e0d12377c5eb1476226c4ec8a390dde15dc3938ab68ddf0b6c51c819501260faa324c627074628ac3248345937a163c1a24501882e36fc282841911720a0451585008a7b35b453f853c891b021420d83a30c4a14cc0da84e10ada12344de409d81b603542c5809c8d4f28ac2c589b28bcb22e451587088bc70e8c2f141718af605c22f1c625083214cc45c86ef0e1514066e185870e02232c37e440784b60d162b68501068905c638085e3077e38ba08ecdad1b7e105c13081cd0bca01ac353838f07461d245e98475079a101c20c88b9137a1bf431485870a66370c0da819109c204740b88a9f0ad91c4e3dd82e68d07249c393849b0d061e9c3e146fd94a618a429986fd03691c266e1858705021c022f1c25b0bc51c0652986290a6608f437ec4e10a5a387c38646ef8dde13822f1c5330ada178a37ac97f0f7e0f3224cc69b09311bbe4de856c8a8b07fc2a246e9866e151236bc5e5066d1afe2348336879b140c136c26d079a0cea2c5c0db0aca279a2b3c6810c56162c35f448d91721a042b3848d0dad18f651a892d0c7912663b286790fe2126229eca350afa1842230cd6d146a23ec36443b385aa14f2141c46107660a0a1c0c57f12720e020c8cd6d03211b9e6b7871e8dcb0efc717870c8daf0b5429e8dc28d9315f428246c18afa170a35fcdad1455189e20b857e876b140c236418399260ed4126400784ae05c46b18006819328ec06280c8818f031c0658626828b005c0c181448bcb09842f281a888d3035c0d58468876f39241db452d9c9214b2280ce470a0115b6723852c86b7358c1ad44d99c9e1362299ce4f0a6512de25b856c87030e042b6441b883615b2308c4b70c211ade1c086108c2b12dc30a457f8702185214dc29b0afd187e444857e870f187c1c346b58c3e36d22e1ca491b69150633585c2876b0ed42a0428b851628e20f2c3b503c9119e233869c83cf079c5178bd30f0e0a6a1e9c3d314750ed60dd83b48baf09642eb46a78386175a2fdca3b13b21c9c2fd43838e021c141c141bb837606a22a7cd610a9d0ce607983388b8728d44968815056228e426e818909a213fc3fc85c280b71e9c02d46a18142232220ccdbf082e1a020f2c41903ca093213bc0db04ed04765e98a2f07aa0472345c69b01a218843d388e48d0f1b0451d466d853632ba334c69b13321bf211cca351332390421189510471195e30687650eb1088e6df84170445192631588b88c8313b426b87ca8c7f1b9453b868a8c6f18c455d462b882e2772272c7730ddd07e63e381f8895331145188d590c56283c00f8719125d11de0e981e2811f))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce288840c80af15dc02d80f314ba2bf45038a0d00ad06c61e380ec82cf36fc28284b7016622e420c41298d8a1c4202bc18900da0b0448b89d903aa28d440a807f13321c9c26e89ed0d361d3c3e1837115a20ab409482b10ca61d9c05084d1037e057c341831d108a26540b381b10de6183c02a8679151e042c002805683ab266c055866a825301b434d807f069604a40ccc2ad0b961a8a079ca5d0aee016c50980f3136e01b451887270d3606642888a2f01d225620ccc1990e4e1d3c17082f4833304dc0b8c2ad05c20bd209bca35102a245c30d86a281e735640368c590b1a329c0058c45039e28c42cc865f064e069c3018a1319a21d241ab85771c3e37845178bd30f0e05844bf8347026e36fc20b81d5026e078402d8a3113b21a6c4f680ab14261c9c2bb851103e2064c3e684bb03d2075c6b781991c3e378420b8dbf1ab201b462c858d194e002c62281cf1462166432f8327034e180c5098cd10e920d5c5e9816112fe0d1c38f86b7074628bc3c38a0d140e03542828419117205c42c38dc30b8603cc50741f193b20aec15b818f0d5d075651a8d6d0a7a15f438f83a30a0a10640ea41e98ec60afc49a41d78baa06662d582ac826f016c4ec82bb141a281c5188577033227b4393865703c21a6c0558afd122e14440f8819303d2184c3e6890312021d5c0e284bb03ae131c3558137054107c64ec82bb056e063c35741e1988a073c0368c591462166432f8327034e284c66887491ab216346538bd302c225fc1a38a2f0f0e002c30183570aee387c6f081e11462016c4ec82bb033228bc12285110f9a0afc31141e19b7e105c0f08a2f048a14443e682bf0c45078651a8d6d0a7a15f438f83a30a0a1a040eac8b902e2161c6e185c30b6e2f042f4419993da1c9c32b8917146a0fbc40a809b0d46184c0e2405b9472016c0cc8a13098a28ea0ccc05b05e228ba09fcdbf082e289a02dc05b14b904b651a89990d3627e440a8803125a0ffc1fb865702d219f402a810305c204b206cc3ff07ee28bc026880c80b715dc5098a07141a03644dd89b7027e016c20b8a35102a1c9c34d8999145e066422c85208333097c0cc82c103121dd42b489351192147c0eb81d50cf106667178e1f1bc236b451a857d1ab201b462c858d194e002c66882551ada182c6df838f07462f4c35f80d7034e1d242e78419117226f431489990d361c9c0b0897f0e3e28ac6e185870e1a14b41db870b07f2390c38c8003033204ea0eac0a10a55066617082f482d731645188c450b3211d4349405b946a2054393892d0cae28d434d89990ff2194c02d877e827f036450985770a2228bc074895881fb387c6ac806d18b21634653800b04aa31140e78a310b32197c19381a70e920d5c6d6816112fe021420d83a30c521c7c5158dc30f0e161c386852d076e1c2c1fc85d304c618bc5078bc10bd1035606a84f70d1626042c140e9833a066c304405b8762260402d834281b3284c5038577027e28bc06c819d0336056a06cca130aee28bc28880d900c623a206ccd5900da31642c68ca70016284c66882550aee03a45e986bf01ae069c3a48357145e11143c389ed1c5e105c3938dad1bc228c4622859914e6288c4bf808503ba03f46ac806d18b21634653800b1426334412a8577140e28340748bd30d7e035c0d3874906ae105c6d68a310b3231145398a2312fe02140ee8347145e111434d89ed1c5e063470f8de113a626ac0b58e1f00da15dc20b8a2f088a1e1c06c416b885e113c27684f904ca097c345816b03be28bc7178dad1c3e07dc46c8d6f11921c7c26a81d5146619220b5c0950a0238fc38f81351ade0df442d841d069503f615d80fd01e60eca07ece1f074601b434d84170c5622e40b880b30b0e39046e1894f01fa195c6df413f946a15f46ac806d18b21634653800b19a209546b6860b082e1c9c6d689ed0d3626645178bd301ae1afc0d387490b9e268c0ee813f00da2f4c06b8a2f0f0e1a6c4f68a35102a33443938c5908a205ac160818909ba1dd403f84d111921d3c1568495092e0284329854102be10020b5ce1f1bc228d42be8d590b1a329c00582551ada182c6d68bd30d7e069c3a485cf03ba0e8c5188c450b3229cc511897f0e3e28ac31588b902e218dc2db8bc10bd104fe717813f0e3e25fc15f85490a3a05840c485690fbe24d410881850e96186c05584990da1058606b8c59146231142cc8a73144504fe4f68a350afa1c9c6d68e1f1bc219242808e3f1c821c6432b880681fb049c21184d5151e1c0c17089f081e701b462c859919a2329c5e085e881d303a40ce819b02b628ba074ca130a2215dc1f28353057e2a4206ccde11ab231642c68ca70016284c6688255188a073c51885990cbe0c9c0d3874906ae36b457e8bd314e6288c4bf808503ba0e8c5068a0713a626ac07483b30c5622e40b885870c6e370c6df80f306aa0de406c40f39ade283c06a868a81d331646228a310b32329c5e085e881b3266434d89ed0e4e24b407987f90cae1dfc0f88a6502f20dec0b082e50c261a7a05bc8b9016728e41d183448157117c15d409b81e60ada04acdbf14720e3c04285e280db01b4517409394721bf42bd8e2f077e101a044ca3b11362482037ca390a32387c1a2406d85b628e40ca85eb1476024c377806d14620b0435483910e4e15dc04488a702ae) (q (ReplayFast.packedGroup 6 0x292074c34d01d10296060800b11ea1c9c04440958a3a050a03cca39001601bc5188a2f069a0d3c5558a350ae6116420982a9099226c405282e1017e104c0c6806d06c601e4463834b014210fc04a406f80de002c18d84350f5d01be0058a3900de03044ec80ab09d103662b98959127a1f3206ac04d0c0103465188c450201033e4cc883d09c5030652e8a38813308a44984071822600e41c98070812b01542fc810a80df11642b98a7b0bb1015e0e280d102cd013e53983cc8017015c005804f114e01bc396809513d628e45648ab7129a252c42a859d125a28d40098098817713740a881090da1026639985430f5a196439f8790812b01bc005804f00ae229c029859d125a28d40c0899b146101be51c8a2f05e2002c02b806f02ae013c4f587270cae0254005805700de28bc0368c59009e33443c38d5917a6035c37482550d7e069c3a483570b1a329c5e0802d12fe0d1c2fd8dad010a026451c818913d6229c39385a500c602ea04aca35102a24b40f78095013502ee39387df0e9625e4098409993d6229c39385a513ae2f042fd8dad0cae329c0ab8e1f17a635646f08a31188a16642f482d50766189c31583a31172024c31b874b0f861d643dd861301aa026c316406f947201bc11087ec80df002c027805700de28c41f98099145e15cc28880e912b102664f587270cae28d431e82b5102a24b40f78175012b06fc329406f8ae6075202cc5110419013e51d804f098a28e2027c00b147228ec2b980d8805b06a462c8581005900ae4968815122e2244487400b80ae002c03e806f012a28e4396818d002628d440a8999078628bc16b80bb0582227c0c48059032e0fcc4a6869709ce1aec0a9804f030e06b42cb83af04ba0cfc29f851701820264177802b080a1124079405980da01bc02b800b012a28e426280130176062451a889f00b2033c08686bd0b2a00fc1e2410d80da316402b800b00de025451c8013146a131470f8bd3145e1e1c05d8059019e311c0c4889f0582098436b855d102a15f439680891b5a35b420b8dbf1ab237842bc83310aae194455b859d02c6246c5e0832b049e274c49985610536079c51986030a4e182c2e7838f083222e40598e2f08a20b22079c0551401033e51a83c31332205439686b1036e198416884ab0f6a0cc455b83cb02c6274c33b83c1148e16b437b89890e7625740d240bb830228c204aca3b098a28e2037c00b145e0bc451c403b817600ea016c66d0f3e288a005c1370e4e28e407981890582015c4f6800b0302150c3b485490fbe02340a887290495002e51780f3147200b409b872700ae02246d68e1f13da0b040368c590b1a329c00584171b7e35646f08cd104aa01bc6688a2f026e1c9c4f6869b147203cc0c4851100c6025415682e10261025609b872700da1a6c4f68a2f088a053420b8057005a02246d68dbf1ab231642c68ca7001609545e986bf01ae069c3a48357071e03cc51c80631c3e06246f08a550856049c0678d6f012a329c5118bc1155902564bf80951c5e13d44aa845106f20db452c832502260432067ce1f1bc228e428884dd0312268c5378419117202cc71784510a9205440ad86af091e16ea037ca351ada15f440a860b17a606a41c786bf034e0e8c3a485cf083222e428e806f02a21f7c2a484dd0582114444284b1091e0a540a28173006618ea037ce2f01660584067883300dd058651a869b1c7e0efc09382390b2607240a6410d82161a84086414d816a17dc26a402d826e27b434d8727147203cc0c482c100ae15cc517807f0e9e1f0c1b882ad0ed2028405a814d00b206040168a390ae60624163402d946a20542d8865302be00b20a6ca390ae60b040c48aef0eea0ae415582df0a3e1c9c51c85730582062403f837101421a6c4f682ad0f861d3c1d283a913360f3c26e8a350ca613444cc850b02be0a245358055017e130c36c402d8752062416084dd0a6e116405781af029a0a540bb802d021504de52e8a3881e7015c51881d70302387c6ac806d18b21634653800b188a073c51885990cbe0cdc0d3860319a21d241ab8a3901e6075c2b98727082e36fc02b8de1011228bc5e98dad0f0e05841c7897f0746021420c88b90126161c6e183b3178217a2079c0571462075c0c080f281fb1f3415540f383ae27b40368a311ab231642c68ca7001631140e785990cbe0cdc0d3860319a21d241ab8727082e36fc02b8de11c3e07a451c8de1075214dc22c8215054e14bc2988e2f0aaa28bc5e980f303ae08544f687271472078451881d70e4e01b434d89ed145e05c409b8a390a2203a44ac40f39c3e3564036858d1472329c0798c59188a073c51885990cbe0cdc0d38cd10e9236b40428419117226f40c684171b7e256417a819d03360b3c0ad839f1ada03f20f4c8c5145e2f4c6d6878702c20e3c4bf83a3010a106445c80930b0e370c1d98bc10bd1078633782bf055d075e52e8a3881e7334407941d5842a1762096c4f5065a0e12079c97f042a17640b040d9947611640c684eb08a60f6c1d483d3042e08a41138555025a03cc2d0819d040203620e2c3811b7e059c0598565050d016e4968815122e03843fc899914ca1a8a02bca39038a205402d805715aa16c452e405780ae0bc451741c580ae28d400982f1145d015e02b8a38837f04140e240ff856214342ff85cb01fd) (ReplayFast.packedGroup 6 0x28ea0b6ca0d147505065038a3a82730bb451d40ab929a28ea04fca39012302440098a350282245c44d8a1303f6009c509889b156e27544e88091041228b4005854904ce28bc04f8227133202ac35887830d360f240f686f10e0a14941e080550936295c3e78425108e001408c83830b8902ae509888d146a009c44d859f0192252c53440919426009c2cf894b11360324048888d148228d2048cbc10666028439a8a13004e167c4a5816d1136032442a82d10d361eb43588a2f039227544e8845f0a9227b451682bf02e21ccc05584db11f2138c20780fb0df2151c02a87070e0a001409c8a2f001611140484139946a0b9c24d82a4815728b40058c9317a606ac0e68a2f0f0e06ec0358ca701fa19cc34e822d04b231643d6869b055a17d416886b11c3e167c22f81d71ab202ac48b83571ade268c09c899712c2253c27186211c5e390426e8c4504ae1c7c6f08166827328d407d86f90a8e0eec36686cf112604e20b8ca13004e167c4a5889b0192215423c409180e205dc081829101210506363814082db284c013889b03ea1914321843682831e241ba4027804e28e206cc11102260bf2013c027145d033640a89090cc6112c4268849038e13ca029c4d70871009e013868d1459009e11089ed0ae628b40298027042a0afc12381710d3623fc0da8a2f01b208bc45887390ea60ab43ad8105019a088434d89ed145a014c2b988ff045e1ce43a980a10eb628bc06c8215057e0aac0ce819b052614e40138459088a0d440fc831f0302271445540cd946a05044cc871303da033409d87f1137625b40fd816d123a023429283110f5108be0298a2d145e08840138247042a15cc15f82ab033606740da88ff02e2086c51a815a84371a6c4f6846f028226643198618830328b40464171842a15cc13540dd81e2103a055c7ad066a0602029c465142628b4005824702e2085411087ad0e6a27b434d833300a60ab40508791015628d410d8221145a002c0b8824700a61cd43d689ed0d360ab40558a35066602842a1822f142614e42b982fb06a6113c36f870f081e03ec0bc89bf00aa1d7c0028af901b9086e161829304362092117ca2d0016091c29c8171042a08843d6873513da15cc0ce819b05660a4c34d833300a60ab4050821b015628d441240ab94261cd43d687910f2e0b4434d87b1133202ac2358b0882571a3c0954229807e18ea113c7b505cd02ee5168a31058a02ea110ca2f042a15cc51685a3033a066c2ac84590db5087e0058a2c83f307e451740dd951e00bc08580dd02ed08765178113101d081e5188599188a073c3528c5908ea0f320fcc113102107de26e815107da1b420f9ca2f17a61e1c0dd41f185c21eb409841e98c4628ea0a2c1451475079e70f809283c321841b341d7945a166451c8185811a002c51882bd0fbe152409b8869030907564538a3a8397245c40a890e837f27b40df41c98e6a27b42d241c5857e0c0a0dfc3690b4906de51a8445020d06d60c586b10555065e4658196835b05bc2f6419788b61d8200ac00d002a2a5a0c3c08514de162c2ef418185c6102a086c50302190246048814f077905c635882471471058e27f842c816f28ec4f687dc80ef36fc20c8417071e02da02ec05d145a023400582bf0a92022a02ec29d0546017422f8a390f5a1cd44f684bb145a023450985491296253442a82bf029e13745188661041208fc13c854280bb28b450989ed0e6a2bdc51c87ad011a002c15f864f01161f741048211042622bc458865900ba0cc40c7882480bb27b434a805d140901d603b8075047d025e0058a2c80bb054c02e407b80f6025a0b0c6af101205ca0abc397073209d2027c1bd18b21664027414d839a01ac2cd8aed0cbd052e518814b031215244b98097812e08fa0a2c8cb14261df20a1c5750da6277c15885bf0e06171a09bc2111395049e2ba86d30d4504366498ab503f211b2084cc930356073406b806b18b228c4622859914e60ed2037cd6d00dd04062be854e81ff0894339800b192503f6182855d0b1a324c0e6406f9ab2182c03740f3945e1e1c4d28bd30016060a074c2e10f5a083a058ca310fbe0612048c0910161026e5378a2b0135035617082d70f8500f651882c5007a196a068c56d0dca14b204dc6270c56026a060cc5901a102ae40a89151105026e1d188b90c4a26f426c856d099a026611e88cb0369025656483fb0135022647d808387662844515407d855a03fa03cc877064901be38f8a350afa0e3c2e786810bc901b63208a38801728e400580c1004e284c0c08a31007a242a013c00b004e01b41d48a390ae60d2421a84db08b20a0c26582d90f9a0d8c04181cb07c6179a036c00b1472009c0608a2f01aa124c21a80ab0be2165a013ca3500f20254044802700da01bc5188a2f01321a6c06089ed0e4e0ea451c85731332002c18d84db08b214dc1018af1033a066c38888c103be25b427d89ad02e205e2013ca39001601f42b982bf0ab610a40138600811301e40058435147203043938a2f0636136c04488cb057e02342a4851d052e02ac10189110fb206740cd87cd0476097425780b50a0d0226005808911e902560058a2f1472114426d830d0fb20254442823b029e07f42e440799472002c1a7834d00f2232c51782bf0d5e029612280fc80f3002c5178a3900f203a4052407980f2))) (q (ReplayFast.packedGroup 6 0x9e451680970a92023415f808b0a7608242a140cd838e28b40fa82270caa05c41d6881506020ba41778177109620d40cf831d019a198c32281ef048d033613281fb019a28ea0f7c2b106061a120e3c293145906de18082e9036e1914321831e836f0ba42ce8a2f05b606dc517824e836f06dc2214045945a387c6df84171ab2025c6498bd30356073429a81f300d6180c1ab838f074601120dbca2d102a0ba4122835d10ca09e418082e70a9a2b9c3d58311145e015402581c7063e064c0e88172808b35b42e784191172034409f8a2b0e3e0a6402289e682070c0413c82e903aa0c9c11080c910aa040c40a81ee820728b451781d505d209e418083270442032442a83cb05b602342a48a39146a014408183fd07ce0fc40db884b05450816622820486c7111425c435d830a28e21a7ca2d05d228e40fb825903d50246516864b012223d45164315945a10d418a43458042007418b82f6862b0eb40b883148683004c51c42578c8a190c12b42d785ae2a4a19fc71f01350b8e28282e2856b099415a409f84ca027a125c265049502ae13280aa8437099410d8a3a80bb099402e407784ca01da141c2650505079e13281e6837f09940df427984ca09e206ac26501aa28ea037c26500dd05161328144812b099404a40b384ca02ca19cc2650919024e1328092853b099414e405784ca015a0b3c26502cd0cde132833914750cd613286868193099406440c784ca031a135c26504d509a613282688667099430b8a3a84cf0994133413d84ca04f210cc2650431034e13280d3147507ae13281ea816f099405b433184ca28fa12fc26504bd090e132824284b3099412c425784ca095a127c265049d082e132820a865709944fa8a3a864f099449f432584ca23320f4c26503d1091e1328246848b0994122423d84ca08f218fc26506e508ee132823a8473099411c423784ca08da18dc2650a110c4e132834114750c1613289ce84670994119422f84ca08ba004c265001108b6132822c844f0994113422184ca0882181c2650e2d07be13281ee842b099410a41d584ca07520fac26503e907b613281ec839309940e441bb84ca06ea180c26506250606132818082e309940b842fd84ca16ba17ac2650b5105b6132816c828309940a042ed84ca2bf451d42e984ca11ca173c2650b4904e61328138806700cc51642e5814e11fa171c381054d0b762da8a2c85b307cc44e42c999260ecc1648a2a82ab324c3398155079a32ec65e83d50dd61d7a16bc351032d0a5e6b68a351ab215f438f8296855317042b6412d825a28d2132c265147109d66df8a350afa35b46ac871f05520abc13a415d9926057423b42a1994e023c6ac8c93141e162c150409d9926141404e838685a70ecc51380d084eb22e40684183812e324c13a41479926119c0c1871f0d4e022201dc03b0711048626e8a9b028e0482143c28714610b466538c59034e166c525865e859728bc026810281a3387c2bd85dd01a20262164c58b0bc10b1e6228a73194e324c4d981d70d250b0e6df89ff0d010b0604281dc857b14141c0406782a20b1403387fe857703044d942b98df21bdc1708a18856f106c49c81dc840b075c10240ed811a10d407642b5916a230c2d240b1816228e2159c18514710abe51a85b70d8204fa048ca3904ca024451c42978a0a0a5a154cd6d08c223ec14b42a79b5a105c0ee42998ce6055213acc451462089423a8274852728bc16d804483fb324c4f384f10b4d074615f813680cb019411f41a198b2075c32f41558bbe075c3494073875a191c516403d945e2f4c3c38204804f26644fb87f9054e28b415f8691032606843fc88d5007a1a4446581d111960afc0c9802708e61f0451c823b09b603a403f807302a907464b5896d08be04cc14981d108e607242f98756807b00f416e8a390602099426d82f1047603a42a488fd01b20bf42b581fd0462115a01eca2d057e1a443fc896b12da0a6422f813303a200f451c826515160aa404f850e85530afc17883d9041d00f651682931472136c242830f007a1f3404883ea854f184c46d42a59462062428742758ce61bd204dca6f01361922052c2bf0149026604c82750a650a8e1aa8906854312a42db4069812e01a206cc0d9145903960728a2c82c3002c0b0414b8016052a14ec345147107963328a38816302c4516418383ca060a144c45f051106160c28a2c826f002c09b42978ace1062013c027149d0a4e01385fc8323084c431408381060642044c08903210a460058c9304c20732086cc9302190a2e03581c308290a1e622804e830731642c0818281330a1c04c428989fe134a005c00b14590a1e27080270999027e04f8a3a8123024451d405d80ba28ea141c605147506fe0df8a3a84f327b451d409b804e026a04ac095147509d601384d8818f031c51d426b8c3a28ea134c6331475099e35c8a3a827b04f451d4219843228ea0f5c1eb147509960138a5c84bf139c51d4243848628ea12cc9e11475095e2ed8a3a849f202c51d424b8d8e28ea123c7e9147509161348a3a847b11e451d423b911628ea11cc7c3147508de1998a3a84670dc451d422f86ba28ea004c009147508b61b48a3a844f22bc51d4221929628ea0f7c1ef147508564e88a3a83eb22c451d41ed93aa28ea0e4c9b9147506ee39b8a3a83031ce451d41719136) (q (ReplayFast.packedGroup 6 0xafc0eb865f039e3114031805c805b0114016804b145d00b6516800b005a053c2a482bf011a022c10980a314721abc2cb8b00808b28b415f800b02e20234016814f0a920eb4057801b0abe01d403d80a302f6022c51c818d032a011451681710016152415f808d005a022c10b814f075a02bc00d855f00ea01ec29d8a39031a06540098279031e0c1434c89350ae20a3c0ed84ef1401011635783110a261ebc26b843104e60b340ed402d805a28ba01dca2d145e071c0e28177045602d2016ca2d005a0eb40b88a390a9202bc0ca8013038a08ac05a8177038d00b651681710a920eb4057802d02ee071a016ca2d001605c415f87d7075a02342a4823f00ca1dec03083110d5e10f200fc699049605d200cca2d00320314061847b04f200b4173854d031e0afc01d8019003d00ee51c808d012201743d784a51469007e516818f057e023409b8a3902b600ac51a4019945a0314061847b1ab209e401682e70a9a0bd422f8e1f031e329c009800b19260afc0eb8cd11b7e00646d6805f011a105c15a8a39030a28bc5e985bd0cc61e1c02e8091035628d46b68083039a03f42be87e710ea007c5168917018a030c23d80130016324c6688875024e2f0416c401f988a09545e08aa90e56378430580ff05360be423689b30a7a268c1d18274803328b406280c308f609e401682e70a9a0bd422f8e1f031e329c009800b19260afc0eb8cd1147228bc5e981ab039a006413c802d145e0b9c2a6818f012100660418045145a09e401683bf147236fc06280c308f63564173854d05ea117c70f8ca70026002c64982bf19a2128c0418c450076073c00c84270f8e021c0e680fd0b3628bc5e982550e9204440de835702ca19cc1c7897f010a0b0c1298089145a004c66887c7194e002c6498c4517a606f4339897f0246109c6df8d5903ae287462c82c705aa0ecc5e08dc303c63784137801e807728b4009854d1472019c251818f057e28bc0248a3509ea0cb42228095012e0524108819b09060aac25e803a812f28d40ad4095945a28bc2228a3909ea1f2c240844d06a2052408980470fa501166228e2f037a01ac3a48045145a35640098cd1194e2f4c0d580fd04aa002c64981cd04f20bd422f82e70a9a28e40418c45037a01ac3a48357145e1e1c6df8e1f1bc22f04554824d05f20ce40428e3f1c820adc25984b5130e26141d184df03a61a044d988b905a501163d7808d00ba147409b8831146a058412e8de101e215f407b830917822aa40228c5904ca0472048ca2d057e023428e831102c102260af890e810705444164049945a174451780c5018611ec2a6818f057e16f4024821503da245c0e58a5706d624cc24d83c10f4e19a2024c08d0a3a07440b0825d06120a540bb80f7009218ea033ca31031202ea016ca2d031e329c009800b19260afc0eb8cd1075a07540b88dbf1b5a28e420b808d1c3e07440398d59145e2f4c3c3819100ba06ac0b98a351ada073407e87df0afa09546228de11782182c4d280f301fe0a6c1c7846d005a0bcc20c83a3044604fc068402d945a2f040f9801319a2075c0058c93079a1a4c517878717a605c46d68147011235644d98435062a08744f3401385d2004c0b880b7005a004c0b880ab05d20884520402d945a087c0168151058a28e426e801302e20ba40338279060202dc2a1854908be0bac0fb8189013e06ba033c341146900f65168bd3007a1c7c164402d9462027c009401f810602e4317825b04c60aa404c4013945a02345178067146a004c00f8301057e025462c8bd308d21ba447a8d590d7e02442cc82dd0c3e180c005810d06ae2f043c38ca7005a36b464984671ade268c0c382a704f211142a48543046e093c0fc8097145a0ba415f80c904be096453c40979bc228b451a8a2f088a0c04174824f03f228e428883350326184c0c6813700ba387c20c820d059622b412988b91c5e0b7c167811b0539025651c818f00b9004e51c8067002628d2033ca2d012223d440a857d1ab2105c00f859918b22f4c23486e90d7e28bc3c38dad05d22f0416e861f0c060c04005810d1c3e0d5c0338205010a0b040588de10746025451c80971455025631588b901a2025409f40b1945a007c048800b145e1ac43d6875106020afc13c8549011a02c42a182370d3614ec092847d161102c600f87ad060209e440a8a2f0a8608dc12789990cba049402a810b02be111447640978e3e004c6b64067945a0c0415f800b04f228bc2a4808d02a2019c36e87d1047e0d3c4e28542812328b451882c5145e152404682e91472002c36e8279012228b451882c5011a052c51c409181221f441d680b103d6025a048ca2d0a9228c40058785012102c61d580b0812f04841ac8a9a812328b41628a2f106609e41338549015e05dc05a827d0a85017609b815a803f28e400f8a351119007e516835d012206dc046854904b203345e08a2d01220d7451c8451036e025c0b8854904b2105c6d68de10afa040c6df8c9317a606ac0e685351c3e35640f9806b0c0602f400d801f11a6017452c8d6d188a182c4d2838f021a0e8c2e784191172034409f8a2b0e3e0a6465382bf04122af205eca2d01220d740db81710a92096404681f5044e19541d68103145e0c040e38a2d102a0ba41778177109620d40cf8409063a0d8c12b8663015602f2066c0cd0602) (ReplayFast.packedGroup 6 0x594668801711962a2c01082170522071429a8c5904aa2f4c0d5814d0e920d5c0148a2d1bc2004c6688d590016023464982bf1c3e04dc36e85a1040e28d42e7817f058208bc31583a3027e22e40494029945a0afc00e8295002e232c51c800b011a059401081bb030211ec014801319a201246ac8c93042e0a4429a82551516071462c8ca717a606ac0a6874906ae035c3398de1082e36b43c381d7006205640e9897f010a0b0470f82b30dba0e8c622846317820ecc0ae862b017222e40494031945a28e40098cd1009235640058c930042085c148853504aa005c54581c518b2329c00e82bf011a0a540b2802d119606ec0c0847b17a606ac0a6874906ae0224487820f059e37842b78571082e36b40eb8e1f056615242c886dd04ee31141038a7300d60b041a383a300760244018802503fa28d41178274807728b41598e1f147236b43d7803b0862111c03b809b125a1b9a01dc4c71c5e124417f4029945a00fc31d4025945a00c40268670804328b451c80171516007404682bf004200945168021005a005c465827914722b4c2a682f515160afc046801d052a059440a8089005200c40bb80b509aa09f41708238805328b415f808d026e117c28e816104ba0244326883505de0f7c085802901d5009651a844500ba010c0268177151d008651682bf001602340168017119609e409b82f508be0acc70f8a3915a615346f08a8b0026334400e829502ca147420b80491ab236b46498ca706aa168425e890f146a35b44968bd30afa09846df80fd04aa182c1c783a3004228b415f80250c7500860b080910fbe1204622803b009e04241a3817f052e04fc45c80d0802f28b415f801d052a005c010825d007a009431d403d945a28e4009851d00420e9c3e683eb014a085c00b825d003a00c40bb80b504fa0352010ca2d0a3a005c51c8049003a0a5401e85a1004228b428e8a3900260afc3e68a97004a18ea01ec03d145a005c6f08a39002633440248d590016324c3be8c590a8a095420b801d1b5a329c00885490122056c22d8455106a28d41838e2f0afa09841f0814d17a636fc3a487df050e01ba01eca2d0a3a28e4009801d0f9a2a5c05283eb0062085c0bb80b504fa0352010ca2d1b5a28e40098cd100161df462c8c93194e09840a687490b9e075c32f8673007a0084315817f12fe060c01b89e6807b28b415f863a804328b451c8a350afa004c6688d590016324c3be8c590a8a09546b6860b082e36b46538261029a1d242e781dd03ae37843c388b905022f043ef80d1188a161c5e9803d054218c200bca2d1472004c00b8211014900765168a39002633440248d590016324c029814518b2151412a81ff1196104428e8005004200740468dad057e387c1598549026e17bc519831910a637841d3805904c20b4404a874906ae01cc51c8dad08be11441358e2f0ff201da039cbd3145a105c0098cd11ab2002c6498c590a8a09540ff826105a21d241ab81dd0a3a0e9c3e680450862063415f808d026e15240418287012e18ac0bf80730b4208044a04097945a004c28e83a70f9a0fac16780a5042e01146f08a331c3e22e403280d50c3612842728551145a1e6c1dc84d70909014e5168a3900263344208851d082e0014010801d00923564005808d1b5a324c15f8ca71c3e0acc2a48137031a17bc519831910a624742188de1074e09743e6804500b2098411780fd039a36fc12a8053145a1f34022802d04f20b6c3be81c500962b940f580df14122ba4242405385a202543a4841906ae22e41c7852300ca122c2288053128201cc09f80d0812b28b40058c93039a356462c82d10e9201ac2e7839d188901665168a3900261474208800b0a92214c1d387cd008a0afc046813704ba00740108a33031a334406d8dad1926075c6538a351ade016422283230b420e740268e2f020e0ca46228c5902ae073c0ff859b0cbe1d240c1828b13460cfa039cca70016324c5188c45039e1a94339897f1ab20ecc0b589b280b328b451a851d011a28e415f813700b101ae653800b1926075c0e7865f0ce6004c668808508ea1bd2033c1cf039a004c66883570e92089403540659bc238bc059405f805a09e402f4061945a00b415f8279041e017e0f58484809323d451640458ae20b7c1f5402d805a002c6498c5903fe004c66880450e9201ac0eb82610cbd0116022818514710116517802d02e207540228419002633440058c9318b215140ec84171b5a36fc024817100e501266ac8357071e28b40b8800b0a92378445c828103aa1474016808d147236b40098cd119260afc068813f00be28b40ea8de102e20eb401688b90502034409f800b0a9202bc0248295044e07d433a8dad002633446498ca70d2a01845168695037605c42a483ad015e0a540468a39057e09e4222805d009a0bec20e81770eb609f405a4061946a05fc13081a10ce6090c4cc833b05721b2c0b5405f860a063c02e816117a605fc3ef8286809328b40b8800b0a92089c01681f50cea023451c8dad03aa004c66882ed1bc2324c15f8279194e234c29d808b042e00643ac830501421a543ad82e117a6035c339897f01a204fc0bf844505960172022c17100e628bc51681711b5a356404285cf005a002c0468a390026334464982bf194e0114339833b02d6018c02e4045945a00b462c808d1472)))) (q (q (ReplayFast.packedGroup 6 0x334400b89171ab20024016800b1926075c13c8ca7032a0b6c0a2877d038a011409881eb0ade085c569854d001a00c413088150afa03f40e68089143a071c12a817703ee0c84622822500ce19cc0d38749001e268c1a38d6d12fe0d4402884fd02ae0e2a007c00f0022004c668800b1926075c554826c80231c7c16a8d6d06a2014427e838b02ae26cc5548692801f378470f817706420c2c519802d04f2085c569854d042207ac28280571c5e154c25e825d0c9900365168009032a004c16d86e1026100265168017005a002c6498279194e067400e8111052a03bc0108d5900120b6c0258013028a33441f581c503d6085c569854d03ee31140e780fd04aa019c0068a2d0016324c016819d0026071413c814503d60b6c1f5821715a615340fb8c45039e07340f6856f008a28246688021122e37842108031102a072c1128a5717a624cc0d38749001e12f40308318801f28b46df800b033a1ca470f804b1ab2045c3c38c93194e00bc01f836b1782221c03482f913660d1c16a86c90c2210641d188b903ce0abc27e885106ca17fa006ca3506a613f422280ac801328b400e829500423564002811101de0044007800d0016324c0eb8ca718b215140ff803b145a007414a8021033a005c009800901ea0fac4658034801328b400e82950042005c00488cb00690026516801319a2002c6498c5903fe007414a8021000a044407781190226067400b8bd30356035c1688749008228b400b801d052a0444077800b192631642a280211ab2004c6688255000a07fc0ce83eb17a606ac168874906ae329c06b8673057e0aac10b807f0842044c2e589df12fe0d1c01283531ada1c7c1718505009200240194049945a004c6688ca70016324c06b86730b96277c4bf8d591ada1c7c6f08c590f0e075c622816b136616dc35a862b11720a04068858717820942020c041145a002c6498c590a8a35640098cd104aa0d5c0ce82bf0556085c03f83531ada268c024827910ea013401682790d1e04ac3ad899f109a05bc0a081ca809b05e434d82ac80930d2c0098cd118b235640058ca71462311c019847502aa1c7a020c781004a050c518403b946a35bc1a987a5188a073c5e082d101fe11d4301846d0a36268c6b78d59194e004c66881830e3e0b8c2828a2d1ade3564653801319a2060c38f811302221e1c0058a330076170c1508bd28077378470f862b117208340324035945a06740c78729005a01041258330806728b46f0819d057e01fc48b8a2d102a06740c78e1f0e5228cc26e8663063a1134717804302cd0026566802d04f2213c0e58009028205bc06a4025945a004c668801d052a00140058c9318b207fc0ce8bd303560b443a480211ab2329c06b867312fe0d1c00b811101de37842a2825506ae2054089878703ae1e040178a31188a00fc2318bc105aa1b2470f81e305c628cc35a862b1172019419e80790bfd0086516819d0c0203d4009801f945a0afc02283eb041e232c2b78a0909b60c5c02f401d945a0afc00e803501d900760278a2d0066005c48b819d00761ca40c7802d057e0074010881504960c0c00f822d02ea19d41988685119601fc01e4021945a005c01d8033003a245c0ce8729031e09e451a8353009a111420e83030d360cbc0108753037608b423d87e3004a0e6c331403d84f206641a54021814222b200eca2d033a1ca40c0801d145a06046ac801319a2329c62281cf01fa09540058c93039a1a940d3874906ae19cc48b8e1f1bc236fc0c7802d057e15f440a816b06760d1c02088cb02da050403f8021082e0dac30883a3009228b415f807f00263344007818f001a057c4938887136609d402689db007a0c4a024c90d020a08ca00eca35009a111420e801c808300b40658917102a060413c81cb03f606fc499810503da1d640b78663118500ce516819d002e1ca4031804f0066137415f81510366063c0298a2d00c635b451a857d1ab2004c6688ca704c203f412a860b0016324c0e68815033a00cc00b803b09ba0afc0a881b3122e1ca470f8de10082137402440419c5e013c35287070d36266433981a705721d2436286c3134620fc43a8059145a266434d8181102a245c13c8e3f1c8212cc4c3840b00fa067c170804080b3059c0938a3680a728d4383824b146a05d433a869513320ae2027c011001e003416d8ae4809328b415f808d036100f6050810a807700ec01e804d00921a6c22280d2809328b400b819d06a61e94518804f031e012415f81750cea016400b819d06a60134007800d00a6224a02cc20b0156232c03f844f0655014e01588cb13b5013e3f18819043101260dd8181045a11ec3f18218807b28d40c78017007a0b8402180530c1a2364024802b145a11440ce82bf119607a40a0816d02c6085c0274053946a005c02988cb0055014e5168a35007a004c170819d11be085c119404f945a28d44968013057e09e440a867d035a0ec2024ca2d146a24b4009819d057e09e41aa83b100560ac446581e9028205b434782170c0d010e063813d0cfe0c4a01ec017033a004c1f588cb005500ee00b803b145a012c16d844506a60bec27e810f02ee00c4056403b946a00c60a2802a805328b415f821103360aaa010c2291459007611980a11159005e516801d052a01246ac800b011a28e46d68c93057e329c20b851d0026) (q (ReplayFast.packedGroup 6 0xc62c81ff03ae098432f81a70e92070c65386731bc2002400b8787005a0afc13c8bc111fa15ac14a811302320d1418b8a33028638bc242897f0d362664510837f17a625b40b4869d13660d6c0b388fb000e35b462288590022072a00cc005030206ec00682e10006000400b84db0032117c0e482210606033c11e811f01b90066516869b001a000451a834904f200645168001011a28b415f856a8033044407c80f505090016516800109b600341708a350692000c01682bf04f21a6c11980a1000a232c54582f50a1e117c2678055088a07e45148670800b28b413c82e100061a6c15680d50002136c16f82cf146a0d240048017005a002c15f801d031606241468005146213fc06789910512165c568831b032602042a682150b22090400c838d0ede09fc0a98471070a0a0c09c81df0346070452281750a2a1c1c43e86fa800b28b434d82e10002002c15f818b03120a3437c80fb14621c1c39e8071000a1d7c4e08176803b28b400980150b2e080a006ca2d146a004c00482bf041e1abc0068a8b08b628b40048013057e083c35780010692136c18781e50f9613e4242801f046a007200fca2d022e0a5408a8135098212b443080e2803b28b415f856a8033233c516400d945a002400982bf041e1abc10b8001146a00b413c804507d6232c19281eb0a9a136c1878481090a08c4516856f06920afc03681350ad5000e5168001005a0afc13c819505b6004c0a2820f03d6000c51682db057e0004009820f042e00240ca8131061e136c0a28017005a072c0e3815f09aa05dc00f8a2d005a09e40f582bf05ce153424082310ad5000e31c8a34800328b4001800900021abc00988cb014900060058c93001a005c0018019001200746228ca7028205b4465845b000200841aa8351014e12fc0b58de11c3e004c6688d590016324c62c854504aa07fc0e786a5034e1d241ab8a350afa35b44d18ca70ce60cec38f82bd0746121448b869b0c36049c4d9854904ea1204496805b0ff2054c37f8987076205bc2dc4021945a116c0098cd11ab2002c649800d18b2151412a81ff002e000c00c8009003a31140e786a5034e1d241ab8ca70ce6387c4658029122e378415f8021102a15f40b5833b068e1a6c4cc861b024e26cc16a82bd0746023402e825d08aa252413a864d066e0a5440183f500aa034a010c009146a003a000ca2d08b6004c006801700060064004801d028205b446582bf008a0aac1f5807f042e0b3c0008a2d1196004c15f82ab042e01fc22d8cd11ab2002c6498c590a8a09540ff8019188a073c35281a70e920d5c65386731c3e245c6f0835506a202a40538a351ada15f40b5847513460cec38f82bd013a0e8c012874d024e26cc2db86b50c5622e4068869b04720abc11d803d004204cc1994025945a28d44658013057e0aac10b807f0032387c6f0827909a2121424880bf00420094516849f011a15240c681b90f360f5a012c0430d36186c02b82ad084500062178af509fe00940008815122e00b434d8233047200f4097877102661dac0b78751034a19d424d81051219009651a800e804328d435985d10cb9007600988cb03122a4c3ef4019945a232c0098a311532062426e819708b60b92008c8cb0026062416b400380263344653800b192600340d486730006075c1368c5905b9000e516801319a235640058c93001a31642a2825503fe06a40d3874906ae00241a38003084e021c0088019145a3784004800d002e000c0438bd30f8e387c1d18a2d1ab2004c668800b192631640ff81a9034e1d241a38de1057e329c2a4809100ba147451a85970056020c15d8274803318542bf89c90e3d00465168d59068e0afc02e8a351ada0402001c003031228c40778d59002633440058c93001a31640ff80170352069c3a483471c3e151412a83571bc200240168ca717a6030400e802b039600644d982d50d920b8c20c83a311720344008401d946a003a00cccbb197a15d436985890ef2102c4c585b2800700240128a2d002633440058c93001a31640ff80170352069c3a4801d004200240778003122e00b40fd8019151a28b400682bf042e03a400b802d122e07ec40a802f005a072c427834a805f198c3f1822d023e174407b4019805a072c499881504f20b9c18d854d042a07b422f80bb00320d0c0b787a70471006613c831b122e198c3f1867500320c0a012ca35001d00865168a31006e242a001ca2d17a6000c6ac801319a2002c6498c5903fe06a40d38749068e387c2a2825506ae245c6f08787005a329c0c980c3019606042cb81bf0a9a02ec01088150056049c5e0869d13660b5436482e3083200441d188b901a100865168113146a111402381f9083a0284119401d945a28cc0bb89ff01de387c0098cd11ab2002c649800d18b2151412a80171bc21e1c1ab8347004215d436989df005e205401582b11b7e1ab430883a3003a00946b6871f0a0a106445c888500c900be0048a35001d00965e9802d039631640098cd10016075c42e8bc108c6023c6238129081500860048021002e35641a3801319a2002c649800d18b2151412a835713fe03bc70f8de103ae329c0158dbf0c220e8c00e89b305ba1a4a010ca35001f28b415f800e803b005c0158de11ab2002416a86c9058622e40f38011945a0afc157800f811a0172006ca2d0026) (ReplayFast.packedGroup 4 0x4c004800f05c221ac186400f8002001c007801d0012007c357830c803f28b400982bf041e0b7c1678001004a001c007845109b60064001887510ee21bc3a88179033e007c187848505ee127c24e803903c1007e51680130149005600a88bc803b00640008a35072a04b2007ca2d002600a400082bf06be0d8414f8081068a05f2003ca2d002600a400080250006002415f8007069a0d2414f86af146a064c07481b50435001e70f801319a2002c649800318b207fc0eb8009000200740c48c45039e197c0d387490386329c33980191c5e378400b800f0afa26640b5887510de0cec3958bd306fe26cc1ad80070d3600b40708337125a009c0bc4007945a004c66887870016324c15f81d7194e2f0447e800702ce28cc01c811312e9003e0048a35001d00660098019003e00bc51680030032000401282bf042e03a4015845100260d1414a80210ad500be5168279002e0c6c465802d05fa1534000802509b6000c00482bf005e28b426d82bf08a2008406c856a805f1a6c4cc861b088204ec17080e910d6116c1878485114612cc1188abe803f00040128a2d003e0232015c2690ba20d2a012ca2d057e0a92010ca2d09b60afc1a2829504f603942428433087619ec11a820e803f00646c28011945a387c22f800109b6004c668800b1926))) (q (ReplayFast.packedGroup 3 0x28c03d8075029e05ec138801b0046157c51c818d0116084c009802d04f207ac2438b0109ae1f3402287db0f36039a001c597033a03541f54001947228b40008019104e20e40168025000e232c487800f000615f4424826b00220232001c02d000e232c001869b000200644138839121e057c00b82451516009426d800904f228d4006800506920e541708181002a28b4170802509b60afc02a80f5099e2b042b54015865e117c18180f1099d003e0018007119600b40008019104e20e44878a8b0012092451a884f061a28b41248a35004a07c41a54007945a00040098029000e1144007818b0029003e51680070002) (q (ReplayFast.packedGroup 1 0x28ba000ca2f0a9228b40058001057e0234051814f0a76022c1098217002628e400288cb000628e40098b010f9a03541f54005945a002c00082bf011a) (ReplayFast.packedGroup 0 0x14720004516801305e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900800200000808000500000000000002004a000000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900800200000808000500000000000002004a000000820000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900800200000808000500000000000002004a000000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 85, 87, 90, 101, 156, 158, 175, 183, 205, 219, 228, 231, 234] 0x4900800200000808000500000000000002004a000000820000004000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
