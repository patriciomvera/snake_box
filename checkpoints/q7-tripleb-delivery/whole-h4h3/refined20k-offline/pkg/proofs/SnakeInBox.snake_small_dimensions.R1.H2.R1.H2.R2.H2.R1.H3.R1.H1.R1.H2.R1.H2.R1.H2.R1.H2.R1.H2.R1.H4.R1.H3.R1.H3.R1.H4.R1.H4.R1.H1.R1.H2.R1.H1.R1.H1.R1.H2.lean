import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21642a849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xd219c32849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xda19426845)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0xce19431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1922a444809) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb6565234)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10317b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe618c29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc6d8623e)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b616c2984b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c4768d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd219c32863)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234467851)) (.fork (leaf 0xea19431825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021c434831) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043f841) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c31847) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21d432855) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1b61742d84b) (leaf 0x12581a))) (.fork (.fork (leaf 0x102139) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e43a859) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1161a7) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe61ac33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2444688b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10416f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xba56d236)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xc217c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21b43584d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ba354668c5)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235469895)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xca58d240)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023fc4087f)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469853)) (.fork (leaf 0xea1a432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc29833) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842e859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14624c41803) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3582f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb255d2b8)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c62cc51883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433829) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd619431843) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x15623c45883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44486))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb8569236)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10d1c7)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec578ab)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd214424809) (leaf 0x19222424809)) (.fork (leaf 0x13225c4a889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc8589310)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d61b43584b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1b434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x6604c)) (.fork (leaf 0x16224447889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc157b2f4)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da374668c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc738d7)) (.fork (leaf 0x20220438841) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc33847) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631c61883)) (.fork (leaf 0xf617c2d84b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de39c678af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66891)) (.fork (leaf 0xe619c31823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x19e27c4888f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c437869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbd5732e4)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe17c2d857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de39c678c7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ce1bc34867) (leaf 0x131832))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1d439865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121812)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3545a895)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b635469853)) (.fork (leaf 0xea1b432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10218428821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1161f7)) (.fork (leaf 0x15224444809) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac3384f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee1cc33857) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd45a1246)) (leaf 0x3783f0600bd1742b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 10 3 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21642a819) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1c619c32863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x110a1f)) (.fork (leaf 0x13623445883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11b806)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ba1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10817b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61ac2582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622bc568ab)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1322240c809)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc758730c)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4688b1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6989b)) (.fork (leaf 0xf61b43584b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467851)) (.fork (leaf 0x1ca19431845) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc05792f0)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3446688d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c861) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1b43282d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc37867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18e31461883)) (.fork (leaf 0xbe16c2984b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e434859) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2444788b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x108a0f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbc5712e0)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b435865) (leaf 0x1378be))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0x1ea3946a8c5)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1a433847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x420740c815)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xcb58f240)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1be33c4f88f)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219422825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da3344684d)) (.fork (leaf 0x1021842c851) (leaf 0x12b826))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x18628c41803) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae34c63857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x123816)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61742d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac738af)) (.fork (leaf 0x106a0b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718a3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb956b236)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2d857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021f43a83d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10e1dd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2ec5a8b3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c69853)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x120890)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa33462845)) (.fork (leaf 0xba16c2a84d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61bc35863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x79072)) (.fork (leaf 0x16224446889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61d439833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3346284d)) (.fork (leaf 0x1021842f85d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14622c41803) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8dd)) (.fork (leaf 0xe21bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb155b2b4)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ce19c23827) (leaf 0x132834))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1c629451883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd159b244)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21a432829) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722a452889) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7)) (.fork (leaf 0x15e27c4788b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c437831) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11d80a)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a23346284d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f879) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1b43582d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce1a433847) (leaf 0x105603262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcd593242)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac3182b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1be36c4f89b)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635469893)) (.fork (leaf 0xea19422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11f88e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15226444809) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb5563234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0xee1cc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b21642a849) (leaf 0x124818))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1942a845)) (.fork (leaf 0x10f1a5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be33c6388f)) (.fork (leaf 0xce19431823) (leaf 0x12c828))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x11e23445883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb6d66234)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x104a07) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de39c578a7)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca19422825) (leaf 0x130830))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc758723e)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12689c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c4768b1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61b435863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234467891)) (.fork (leaf 0xca18c22825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5a034)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021c428831) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbfd782ee)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x2022043e879) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3ac728e3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d432855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021e43a839) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21c434865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb215c2a853)) (.fork (leaf 0x15229c52889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44688b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x10716f) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbbd702de)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b43582d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1da394668c5)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1bc34867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcad8e240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xba16c2681d) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf61cc3585b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17e2bc4f88f)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x12e25449883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842e851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x18624c41803) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10314b) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61742d853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619431823) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15626c45883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb8d6a236)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1151c7)) (.fork (leaf 0x10615d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1d61ac2582b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de3ac578ab)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e636c69893)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x120810)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742d81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x13583a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x6a054)) (.fork (leaf 0x1a224447889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c63867)) (.fork (leaf 0xf61d439853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11e80c)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346288d)) (.fork (leaf 0xfe17c2781f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x116a2b)) (.fork (leaf 0xfa1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee19c1b827)) (.fork (leaf 0x14e29451883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a432849) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622a452889) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1c61cc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x85)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c71867)) (.fork (leaf 0x1021c437851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da344668c5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043f87d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c6a8d3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd219c23827) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x121892)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21742681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61ac3184b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xda19422825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11620c05803)) (.fork (leaf 0x16a25449815) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc29833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11f80e)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19224444809) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb4d62234)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10e1ed)) (.fork (leaf 0xee1cc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd4da2246)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf617c2e85b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a433849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe61ac32863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f4768dd)) (.fork (leaf 0x13623c45883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb7d68236)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfa1742681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021f43d875) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1da3ac568ab)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15222414809)) (.fork (leaf 0x115197) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc7d8830e)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca31461845)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3986b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2022043c841) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de3ac738e3)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c23827) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x122814)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c631461883)) (.fork (leaf 0x1b617c2d853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e42c839) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0xe619c31843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e470881)) (.fork (leaf 0x15e2444788b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da39452865)) (.fork (leaf 0x1021c43786d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbcd722e2)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b234464889)) (.fork (leaf 0xbe16c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac3284d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x104151) (leaf 0x1be35c678c7)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba35462895)) (.fork (leaf 0xde1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21d439855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcbd9031e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c69873)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de33c5788f)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1a432825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842c821) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101f7)) (.fork (leaf 0x13224444809) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11a804)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0xf61742d84b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a869) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x10d1a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619431823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2444688b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x10116f) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb9d6c236)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0xc217c2d81f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1151dd)) (.fork (leaf 0xe21b435865) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1341680d)) (.fork (leaf 0x1722644a889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc9d8c240)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xfa1742d855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023f44087d)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae35469893)) (.fork (leaf 0xea1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x16228448889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3746688d)) (.fork (leaf 0x1021842f851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0xe21bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c63857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc33837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd1d9c244)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa324628c3)) (.fork (leaf 0xf616c2984b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61bc3686b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c234467891)) (.fork (leaf 0xe61ac31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x105145) (leaf 0x87)) (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c434851) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da374688cd)) (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2022043f861) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcdd94242)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e31c61847)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x102a03) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d4568a5)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61ec39833) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc658523e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xe619c32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x19226444809) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb5d64234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22245ac888c883f28fc556440b9316263413344059132224c13544039416221a200c47f0ba50ffe24883cb8bf6171a1e3c95112b22ae21dfc905077d0f1649f893915710f0e1bc837b04c90f0611d88e1077f242413543bd85b20992042c0850f650ede55285fb012e07c21dac6bf154203441d9c0f701f209a21d8caa50bfa026c0f843af94c629442e743ad8bfa171a1d2c5c706cf0dd41b9826483f72a940fd8aeb03ed08ee46e823b11c10d8e1b3836304c90e8e1b5836904c90b2e45482ca87330cdc19e8268872b3c7479642bf857e35ea1c9c2bf1af10e3e15f8d76871b0afc6ba438b857e35ca13fc27f191d0e1e13f8c8c870309fc645437f84fe32221b0c27f190d0a1e1438c8086af0a1c63f4355850e31f21a7c28718f50d1e1438c7885370a6c6314343853631821a0c29b18bd0cd614d8c5c86630a6c62d42c185823032197c2c118150ca61608c08863b0b0460341df83be2fba15dc2bb17bd0c3615d8bdc857b0af45e84297857a2f3a142cbc1050a0a5c5d942f5850a2eba179ca9f0e19015654e805485e3027423280ea85df2304165c95712590b263bd8b370ef10b1e1b88264858b1c243bc42c384de1ae445b86b4857f35bc0008d70808703ac02180ee8573020c03e42a5931e2644133405d95520bfc02e83068537315c1388c58850f31d463b813d827a2a92140cc6515ca319a13fcc8304ea3212005cc1100160a841608c4104fe2ffc6068c1d0016310c6118c2c84ff30cc5fa8add17ed002e16182c50582303c1508c01057e2fcc15d8be505720a04143829b054a09fc0058f2b1e522dd2005c00b170509fe13f8b90854b0a945cd429b85362ea2143c28717710a061408bc885730ae45eb42c598223082161cc2318610a161428b9d04da2e7a142c28517410b06601827318090a860ef82bf17e1077e16082c305420a5c1428bc3178a2ef45d88bb3175a2e840ef8b9e85870af45e942c185762f8215fc2bf057a0ae45ea42bf85762f8a15ecbcb00062f3215dcbd904de2f6a15cc28105422f1a140c28705022eda143c29b050e2e9a14dc2a505362e62152c2a505723ca47938b728573002c5c042a584fe2e3a150c281052e2ed2140c28705022e92143c29b050e2e5a14dc29b05423c9c7928b708543002c5bf429b84fe2e3214bc281050a2e8a140c28705022e52143c287052e3c947918b6e852f002c5be428784fe2e2a142c28117260a141438f211e3e2daa143c00b16f10a1613f8b8685030a041428f231e422db2142c00b16f50a065c4827f953a2e12005ca9916ed00260048b31001509f60048b2f001509ee0048b2d001509e60048b2b001509de0048b1f0015001e0048afd001500160028ac9000d09d60028ac7000d09ce0028ac5000d000e0028ac3000d00060008ac1000509c60008abf000509be0008abd000509b60008abb000509ae54f8a9b156909a654e8a991565099e54d8a9f1561099654c8a9d155d098e0058a970011097e0058a950011096e548800a84b32a3c00542579512002a12aca870015094e53f800a84a329f4005424f94f6002a125ca2300150926510800a848f25bc005423f92da002a11ec857000d08ee42a80068473214c003423790a2001a11ac84f000d08ce426800684632064001422f9022002a116c71f000d08ae38e800684531c6c00342278e2e001a112c715000d088e389800684431bbc001421f8da6001a10ec6d1000d086e367800684331b2c00342178d92001a10ac6b1000d084e357800683fb1ab400341ef8d56001a0f1c6a9000d0786353800683bf1a0c00141dd800e1a0400241d7800e19fc00241d5800e19f400241d3800e19ec00241d1800e19e400241cf800e19dc00241cd800619d400041bb800619cc00041a5800619c400041a1800619bc000419f800619b4000419d801219a400541978012199c00541958cae00220c1c653001105fe328800882fb185c004417b8c2a00220bbc613001105d6307800882e3168c004416f8b4200220b5c59f0011059e2cd800882cb166400441638b2e00220afc4790011057623b800882af11d4004415188e600220a7c471001105362378008829711b40044149859600120a3c2c900090516163800482870b1400241418586001209fc2c1000904de15f8004823b0af4002411b8576001208cc2b90009045e1408000822b09fc000410f84f60002084c275000103a6138800881cf09bc00440e584da002206fc26900110366133800881af054400240d3829e0012063c14d0009030e0a58004817f052400240b3828e0012058c145000902be0a18004815b050400240ab827e0012054c11d0001029e08d8000814b046400040a3822e0002050c115000102260598004810302c4002407b815e001203cc0ad000901de055800480eb02a40024073814e0012037c0a5000901b6051800480d70284002406980ee0002033c07500010196039800080c701bc002406180da001202fc06b00090176034800480b7018c002405980c20012021c05f000900ae02e8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1d2e2e78aac8b8f171c55645d18ba22ab23a4c7b715451d1e3da8aa28e8b1eec5514007800e204a3a1c00110391d0613c8a268c9f09f432740cd819a2a8239fc7e7154d1cf600082828d8b027c54f86c48e7309dc4b8473784e2047a23dc27708f51cd6137807c81a30344550473381962a82067c0cf15410bfe17f8aa88e6309b4016472f85fa2aa2166c00505991cb613a81528b4b09e42d24071800601c2379c2710de507d60fa8aa483ef07dc55241f383e62a920fcc1f915490c1e1838aa8860b0c14554430186022aa2395c27d151500260048a928e5328e455647278f662a8a392ca4115591ad651e8aac8d1328ec55645c98b922ab232cc26f0d69142e3f08aa68a0f002432c43418a0e142c55b42bd86820af46278c47188a03fc55042bd8d12308c6138c1105791c8e55387e285c70b8c17482648653181409d83288e43097402580ea8e3f330c3c28cc48917122c13244ab80c6016c255468d84da1a8434642c58efa0b1238ec911122e2ae238dc06104d11c6650689ce8d0f1a1c5df45a18b423bc238bc5a11ddd1a263448c3c8cff19fc5f546778cee2fe238ac16102d20b1a389caa90076018c1804711954a027412e81f08e1b273c4e9859f10ca1a32381c5850ae62ada380c82b11c91bc66f0833f1bc51bbe719890b1c691bb655482ff027e0c02375c793039209ac374c00504d11b9e6aa86951aa51b966928d011a111b666f0889b1bc51b4e4898ab886070c0c55446d181922a82367c8030fc11b3636f87e08d970ad427c46c9827613da35dcaa90d670c1c56683028d63279c4e846af82722a92356c90712062ae21e5c3cb15591aae148850109951aa635f86a79542034456680cc8d3b2a9404e86998c0a07c22c1c58302b6153234ac807154d1a4e2a981cb03191a3e37d8aa28d1700c40c543e5890e155c26343298b12192a150c26d0d190a6e55187bb16821eda08bc6fb0f6502a6054811704c90a1e45b88b304cd0a060768adb01e509fe1f483e5156d077e4988b5d1259002e140868b04fe0a1c15d8c730536002c60881df18320ca2005cc23054230b461f800b18a91a2e6498c9c850332bc656868b0502327a345c2bb18de0d5c1c383439926326a15dc3430d161a2461f82bb054230ba345cc530d1230ec6198c51188e2b84622468985760ca66118c2a857b0a1460a42bb850a077c60d428586521a2434582bb057a1a1c142468b8cfe2fb2344c67717f51a1e5dd86a517791a166b080071ac51a0e6ce80051b3d1a0673284691cc5177e76185691d8916862d08eed0bbe3baa2d0c5a115590cbe786827d1e1d0b0678a80091e2d0a860ef8c1f058219dc1508bfe83bf0cbc340867f03bd1a0633b8bfc8cff2f9c5518be90d7d19f66c882b71b1d07c60f88aa48cf711f423146799546293c37f87b28cef2fd404f8bf68ceb376c6f78df10ce737846f18dd516223732338c26b04e609a2337c2ad05c60a0a336c7090eed19a600082d70cd119ae4518ab88cd30a2c14146678f722a8a289cea70a263aa21a8c35111362aa2332c44d04cd198e5518a510f69088e551822704461ed2330c775044a0854135465f8cae1efc25d465d8f622a8a32dc1cb156d08963b882250ee9195e3e187c7080919561a9834904d1194e68a8d170f962a8a328ce331c6a2462179c7710eea04f411282f2858f0db416345cd8b9a2ab2326caad14de261451c411d87ae04741ee464b856a13ba324c97d12fe099a323c7e5154d190611182290ee50176554830700ba133c26381470c81190e1d980390195190606182688c7b1fd4550803d019518e609c81f08c6f156424484c68c6b140428182688c63127c24e82648c5f23845aa88e28c570e6418046258bba121c2e94623954e1fa437287e28c3f0efc1ec8619922a185e48d826a890b12144e74615922a244c48d826b0f1a2ae22b4c56913de2aa2309c127096d184628181270995183e2818127099917fe04c80ee8beb2a84001803704d603440658ad7047517ce15585010be313e457484f28bc72a94099820703e5145e1ae85168bc3254c4ae8ab88b530aac1fb83d88b4f34541068d168b4702b41344475919611d2017c02f154116867758eed14a5167e4c4898704cd16766648cde8b37257c49b4599905209aa2cbc8431432221a293c47f0a4d164628c8ab68b1f3b5413c8ed68b03121c2e843ed9c660fb471a457184ba03ca2b1c26b105223922adcad901d915567028e1a8a8739bc13b8e708a7f284c4ed453b9dee14ea29ec4870b9113862708f008a77138477f452d936a26cc55c452b94d6299455c45278bba174228bc5dd0b9514463cd86f289e309e4278450f9d4e141475444f18a9e13f42b685a489c7223c59b888c89c33bec13d8efc89bf217c44444dd8f521e9c13344d3843e09aa25dc895112e2ae225cca6714da2ae225bc4cb16061332256cd150406345a255c13b0af606ba253caa70fd1128e27a8b0909ed1286460847992ae24d223bc8030fc911d6464826688e727b4238ca1313a511be13d861888db172c55642d585aa0b3c1324463898e133c061850104d10ef616f83bc88bb15ec2be877088b304ec2774455955a1e8c228ca51147511363858770888b09c437c86f28883251c52f8a8b10b6236c5ad88dc887b0fac1f38268883f2ab45248a65083d10de3de8404885f) (ReplayFast.packedGroup 6 0xadc47e83d691ef177447b4193831a2b8c0c9494f8dda21ec0c6494d8afa15e4443494b82c209924a2c45b084d08d64438889046a1982241c4830902099224dc99309362ab2493ca13139d247e1808b010609245e35c8a61122320ac42a483984d6101441c888e921f25dc4bc82669047208c3a1490d8fe21faa482c6bd0e92087c47048f192ee23c22f2c5e50bba1ad2305c5fd0c161ca247fc9b7137209aa47bc5e50d1123d64f389da91e320943d8448b8912122a474c03102b21cc2466c2b10e79149e2938aac91932ab42fe85c7118f076c0ec8264913f2aa401a8878911b0a3439e473f848a1cfa440c1350e6d21fe24c849704c921f60c48aed031521ee0d881b504d121e655482950ace0bfa43bc5dd0ba521d601981730e6121ce36b865890df0bac176826490d326044c1826690c72604430c83b0e8520b64a0893d15522a842af803d06010a6614c882d1551215e71f8e4107da389c7048e1290ab24f446e4853954e1fc42534851954e1b8c28545ed89fe17b427c484f9542034456b8732909b181409c84ee9097021c066467f9d5619fa40ece891d391f867448e98871f39fc72d838e8fbb38dc724467d8cfa38a23edce0f1c511f667078e228faf379c6fe431d863a37423e9cdbd1ba11a166de8dd68d071a1434147d19a3634c23e7cd1b1a6d1f0e6788d048f7f33c4685463f8c7e337a198c33119751eee6518cba8f730cc465a47b7994632d2375c6e70fba38e2373c67d0fb6389233ec67d0fb2384233ec38b0fae37fa1c5c3550fa637a21aac31d0dce374a18ec67d063a0d541c58d848cfb19f46df431d8dd60c743e88d488dd71b1c3e78d328d8f19c43e18d1c8ce319c43df8d068ce319c43dd8cf28ce318fc3dc8ce08c87000441e888f10b6207231fc3610f6e332a1b0c33106c232da15cc26f00260e8c15c4331868e0cc4652460d803a006c3218aa0805b003c006826d009a0b5401645df86a6227445383490ce116863c581c10dd5165655388030db61f82288c97904e21c2c37d85108b2725ac3634395950627ea17ac5950b250a7e306829e842318fc1084285850a30dc17a85df18990d1e1428347072a30e22c7c58f0b411f962c787e48fbf1f7c3f248499d4a3ad2423cea51d6520c67518eb2905f3a1474a48279d0a3a4a40dce530ced20667188e44902f38bc72248159c62390a409ce2f1c8520467028e1c901f37746f9480d9bbe37ca405cddf1be9201e1c68dc8857f34f415f48019a7e0afa3fdcd131a511fe66748cfc8fdf33ac67f400b8016335a3f4c00b19a90a163f48285182d1fa66098c2885833c1416043879e060b021abcf051e110d0e7818f0885770aec65f430d857632f2005c2bb0016330215ec30d194d0aee3f48343070e0d5c15e82bb18e11fa61868caa8fcf0c3465442c19e0e0b02270cef909c1168677485a08fcb3b9c2d047179dca1c5a3f1cee30e2d163e760858e8fbf3afc2c746879d7a1a1a340cebb0d0d19fe75c867e8cef398433b43939cbe0e4a2a1ce5d0a861a0473445438a8639d23eece210fb738343eccdfb0faf37943e9cdcf0dcf19f46dd438d9b1a0e321c0cd8b07010dfe6c3837e8d07360c1aa467d87161b9c3418d810cfa364a341c6831b411b9e6d58dac857f354415f434f9a9e0d3a19acd4b06691a166a3831c87171f441c586851a8a1b9c6ab46858d0a35923e8cd2f0f9f34643e1cd030f7f33bc3ddccdd0f73331c3dbccb306c30cc4650434798960bd2198c5df0f6e0d841a38c6918920cc23dbcc931929177e61a83959826309214bcbad052d0cbe5d5829685830e54160832f1e250b061608f1a872b0e542ef832f1e21177e1608f188b1f163c76985df1d95163e2c78edc8d0f1a1c76885df1d911a1e2c78eda8cff19fc76785df1d8d19fe2c78ed88cef19dc3408e6c8cef150c73c439387261a0473543938a8639da1c7c38f0d02399a1c7c5431ce50e361c6838f0cfa366a1c7c6831b510e366d58db487030e041c6867d1b310e363418da6870336ac6d9437f86fe0e0433e8d9687031a0c6d2437f9b5636c21aac35506fe19f46ca437f8d06368a1aacdab1b5d0afe15f83550dce357a1aac6851ad90d3e1c9834f0dce35721a7c6851ad50cd61c783350dce356a19ac6851ad10c761c6831d0dce356218ec6851acd0c361868381057a31b41aa430d9926326217ac2f506fe0d3c19a8c6a85eb324c64b4297863a19dc33f830d052e0bd434347b5807e2a8217ec9830df61e8c37940cb9cb2395c4a040c995522a8401e80cb01920bf456a86548c2b246430a444184fa11021d2caad0bf20e923d9caad0bfa0e92369ce331c6a194436947b1800220f440e466d8efa19b23c2c9ed13a51b3655388030d991b2e2fc86ca8cdf0004337411f84e2120c092811e80fb09bc04b807c8b032ab42ee85808a2f145c556476f84de026c03e46138a06184a141c00105161204141476d84de020c1af807c809f012c0278a130ee11da65378a7108b22a923b2c2db05dd0dde556837707590ffe1ff8aac8ec70f7458483de85871b843ce82c28ec301e403583da8ebf01b404083da8ebb0f8456d83da8eb724bc59e89348dab2a8c3dd8b390f7104fe09f81470995054e13a8503026206c409381528b9f1af413987c7122e1b522e5caad0b9e2c6c2e5455b8ab603c205ac2730169))) (q (q (ReplayFast.packedGroup 6 0x2d565aa8aa696ff25044974b7d813a0f725bdc0470ab52de62af8b7096ef011c1344b758f3e29445214b7380060fdc1344b71807a062a315caa905a618aa584c82105320f9455445b98b7216fc092816116122a925b7ca510e4d2db602d828096d7000c1354b65818613ca5b0c825149a2392359c141028a1aca02ecaa9052a0172420c8410e85165e4ab859696b32d1c5ac41f9954a07e456c81f496bf2d1c5774b5b955210fc4b54b59954200e421f80ce96af2a9c3cf8b558fe21c8a5a9ca0d15252d4634a8aa5013a07c25a5cb47168925d64ba8b4994de290a5a3c0f915412d1655087f5006e1cca5a1c129031d2d063f887f503191346093850309a12cfe2b78043023a09a259ecdcd1bd637b436c8db90fa52cde077855b0122011c31a456f81ee024c07740758da201d4399454f8a9e15ba0e4ccc3198a07040e4826896671194598c09d07ad2cbe55482950aae0bfa059c18b01660632596c0fb01fa2ada595c14904d12c36401890c8edb026c3b6453d955a177429e434795620d1a182caa90e5e2c341824b2392be2c8636f892c959b25042348409126911de36f8476958f09d413549f785321d0a40dcac713ed0d0e56383428197032c40d438f959a032c1c7467f958e19fa2a1c0cb0a851f9e56487e68d0727bc341437f93de0dfa363cac9007e1b1c69b438193de0e02403c9ef100d0c36564830c857b2b2415e4331807e2b2419842bb95920aea1aacac913de00fc1aa431d807e2b244f7831c8ce32b2401f86708dcf00fc4f78ac90dcd0e2e01f8ac913de0e2c6fe47b9807e2b243dc4b1f807e2b243638d308c7f2b2401f863e86c32b2401f8360868f2b2401f8346850b2b2401f82848ff3002c3fc47ef80161fba33ecac913de00fc33e47df958e1f7a2c7cac70b1d1f9656387e48d0f2b1c3434681958e1a02417cacd105d209e56688268727032c1c946778196395433b4b1d959a3a02300cacd1d051186300857708c209843168506962b2a8407c803701a12c2609c8736960709941638afd85620f5a2cacaa70b2a200c13386d70a151b3e3678aa6917b099c45e882111b92bee3728ced19e92bde4ee89e315711f163e487c504d52bc623280ef01da026402682648fd7200c3f54aef819e2b2c0664a21907a2882576c8df16a2238245ec8bb117a099a573c3f1028209a21fccde10bbe378a1f8c3f107f22ada572c6bf15452b8616b82dd04c92686509866113411f1e55186bd0f8e197256fcaa50c0a04ec0f94add86720cec55b4adb92ae24da56bc93d125d207e5638ea1103e21243f2868115ab13843f1853b15891fa64f289d880172b243f4800b159f06e4658400b861a002a566ce7b093639f2564cc650252319a563ca131d9900fe01f8aa0958b3c2c1604ac38af21532560c71f193d2afe2bc84ee957b1af448d88da95772ab42fc85268b17162c2bd89d2829f10e42218ab68297053c0a583dc956b0adc15a889991322682559c88b044a10123afc7610ebe03421f3c2ab07ce1d72558cc4701fe3112557caa10a06140431a83b3005e213a555c431084d2a7e0268a96953b25ec52142b38e7a2a3c1598a9b9426221a54cc3a10756033254bc0310e612a562bd854c952727b44ed49b1908626c20f6c4f503da13e2548ca130d46221a4e2c2670e0a2712115c72704561d22547c2af0e791dce01a8730844f089c3b94a8d8c6a128a047c08f136d2a2e2ea85d2951304f41644a878afa2222542c5fb0ba5023604689b6950726a427b4a6d94a21d22512ca6d14491df63be826a903f143c7574353903e1d0a197c3530e5d0a5e098850309450a166118284807f0cbc01f8296950337046ea479799861e5c66241b9998606e46624a7f9c660ff471a4a7d84d221ec53dc0370325268e44c89a294ef181415a83d7163a0f8a538c26d04c9271615289c48c1318242fd86b494ab13cc58384f694a73a2c74d4a4b90b6222a523c09d01d52906551821b0d7a198a14ec29915320a7251fccc30f26331251ec6070bf21ad251dc45b147303c408e83b2946f263c51046199c66186471a4a2990b6237210dc21f04362382513c5610b4928965078008843b239410e88dc94470ac42774a2190421d0a50fc6ad11c9285617382e104c928460338264940b024405a49fd91122d5c44549fb99861e2c66249f79d2e143c4188e9f1d5e0d0a4fac00104c927be6be82991afd26a627f89a893af34543e28d1693ab0ecc39949cd8d72099a422c6bf0da1044e4228402821b311c622810d022609a24e5c6f304cd271e15885f0938b099c37a86f2937338ac71f49b780fe1cd2474ce3f1c9d19860e981cf03de1982028c05111d126d60b28ab6936710141358837906e223a4d7c9e113d62ae24d5ce9f1d5d0e1e4218a0b111d0d0e3ef868109c21f8c1a1853b070d26a627e8ab6934f27b450689d2934b33d468449a3933a2d5c4d0c69b1426222a4cec69b14262222473c6bd11cd266e27e857509ed0b3616682688d231a44150456387820efc35e85628b0715642c149939056298446e456f8ade15324c6c16f156d2606552860502761c424bcc6bd122125c6393821b0ccd228645288a1157125be2e385fd154925b6451826a897f01ec03b80ce894b129425f85d092d72aa42af803d05fd25a60fa8ae703ed259e0ed81d910dd258615282a092ab) (ReplayFast.packedGroup 6 0x3a7a655caad090e32a655685fd0a2d329e5a88646994b0f1447249f9887e2e9a1cac39513f1252e0b4894a99471f443414ca1955209a401c8b96993b0a542ee84ce877310f41ae83b8993734541038d169933082c6768d1719ea169a64bcaa1010e10fc0884361982230cc5588360992b17f4388434798220d1a649ccf71a1230ba36dc6db154d324658e8dd8991f0994646c09b07ad322e59285cc99131e6c3ce8266990f095c32348db91b62d7446f4c85927a2392641c5df09c5320601d8059031d05b60b68173078531fe0b48161078500ae02d802b060531f6302809d07b20adc15582b5076631f44454c5987ee245462c4c7d8d4a03c263dc2690526118a63ccaa101f23122598c605166131de15a8605166531d61f580930ec531ce553879f0e4531c66f086551bc531be04e8ac898db37bc33a8de11bc630c46e0889d173631ae19a8d1f1a6931a66f08be11bc5319e1ad826498cb0d744f74c6381662cfa564cac907ad2c4e30989ee95932c4c1ec47258e4a1ca24f7c43d07ce0f7404982688dd7049426345438d4a0134445411f8272047a01fc82f0a862b244f7803f0dd6393219ac82f06691a0e4178682869f20bc1a74801905e200215fc82f057d0d564178354863b20bc18e438b905e0e2a630c5dd08fe133a62fc2b509c5275655080b313a931765728c5b94a22372392cb4f0e4931665638268950f15e45434c5785461cf262ac3dd07b611a415b888e98a7012c3984c51856a1b2c05884ee989f257c11a4c4d8bb6193a625c36708d931265508037109d310e09d84fa98830f8403983d6987f1be45a14451955a22d42284ac59c2638b440c80cb10621f7c2708ac50a761f8c3408eaf1d3e2e3c5e78e3f10ae30f63778e1e932b15a44ca849b098d30ee4a08433187324bc45a479999861e646624c3793ae2a8a61ac6a310060892618cde1114e378a617cd2119da1f0a616c6a1110d30ae49e89349853136474b4c27949a25d2612c129098d1e0634d87810ee930864a0893d12d5307e37182ee983b1e7c5864abf957e15e460dc0b109f1306656e86ba982f0f942ab8c158186133a609c2450e4d303e03d81f6971304ec5c44c0d943a282c22c4c0b81222b4a5b2c13316c9302612284a6980f1fb43fe84a6980b277c50189da98071e8c3d282669727111c5c94c018b1211625ffc09d08b60f5a417cd43048a350215dc82f05762bd465c42bb8576334257accc3198a2bd46584bfd9bf237dc45c4bfb884e10d42158ab697f32aa42ab828b05fd11662fd845897ef25cc5068bf593ca276a54fc169153d1e86550843f007a1b4236dc7a115451b5e36b86db04cd06de0db81b3156d2fce22d804297e3327c3dd8ccd199e06e465887b697df25044704bed90422fae143874297d33ab43434be79bd61bc459e47fb8ff634046864be5927a22d449b48278dae1b6c15246778d3e27f2300c6770c010dfe33b8826866b0cd41bf430d861a3342417c2bb19a51806300882e97c71804748438d8a8638dc7264381870227bc1c68dca97a30e046e34b1d870237122a1c54316390e4e72883928f1b18643c8878d0da509161228aa090ff005443f4bb983762ee2502c021140924164828aa2961322d45ba496f92822f424aac825161123163038954911b1e7c55687a112dd218e462886290e71e7435c887290eb0b7c43a448189020ac444646c98bf61b2215cc00d05711ace3598aa897c3227432a88a7158d1226244835b051a19ba512c963144919a6240836d056219a2360c79b08891ade3ce86c10d6e21ca48fc91f155123c645988f08f771f9c3dd484b90962a825efc09101dd2f76537872497b7294435a4bd982ce2ada24ac493092a09925ebc79f0d112f5639e826497a71be43934bd1927a2f2c5544bcf9c9e0e4a5e6caad132211522b5c56b0c9d2f2e5508033019d21fe43f8a8e8ef7158427e84ce8e571bec379421394be1caa0f0c21303c21dea5e4c48d091e09925e3c45f084d2b460778ad101e1032e0658826978b2edc5dd8ab6959f0d8431f859d159d2b4e0778ad301e52f0e71d8bc1963a392c2a14bbf87a2387a4b4c96915491df63c0877c821b008400f810d15412ef645c8ad694b7296c39548e99c5623a41c94bbb9bc20d446f14bb98c9220943a14bb79bc637841a68b118db22aa23eecde11622378a1c7c7dd071d0f261e48e1e976b191c5d9c69503ed2ec64af86a311112ebe37186e10b3d20de4ab8836975b26244e74a6394c62a8a5d5c50302662952577c8bf125904465778aa0821726a408581110c692ea60a282688b4f342468f43479542308c1a344ad8b4e12b455b4a058766281209bc4ef026e13da384c70914321dda45fc8bf1186099a5d3c03305fd2e96553826709ba1b842854ba381f603f41a083b2817b02f406086ed07652e861ae85fd0c492e7e45a8ad6973b124c466447788ee2a9a2c8cea71d52144c2c84b9b9a2a1f1468b4b9995520c0c57f83009693102c5a44b979552155c31541c38386071c55b4b9581321cd25c9c43b156d1c4e37687129723018c13447138e2609a25c7c6011d1d2e3604e8b048feb1fc43fa816116f127ce3f989f30e552e2e09c8a54971315ec2774b878af613da5c2c6e30dc2099a5aacaa70dc62d525c1c03716812e0615b875c907f1d0c41d883f0eb92c161ee8b0507b5)) (q (ReplayFast.packedGroup 6 0x70a6c6c09907ad04d609a87108a37146c7544d8b8b3a33da4cac9cf132a274a6c4c59d0f85361e05881f48e2f38cc71a8a7f18b114ee38b853a8faf1f4c63487d69b0b370c6ea4c59923631626c0ccf303e935fe7138d779bd6349c7094c418a56290a5dcccc3198a07241398cfe9033387c70c88189657389c5e14ad59a6a0cd24d5c59d19ee34221f0c3e118822caa441c2ad07ad2066715881910ae1fa60658bcf10622e3c74f8eaf0eb71a0456a467b813a1c82317c2ad0e79147604c80ea86870dfc1c98831171e26ac1a1451b8a361474134452f92e6282c3f445219056293410e40ed8af615dc2b68aa10a5e148429b8539143a2aa435d8aa71afe0e2c4b58b5b007a250421d84471aee24d43ad892f159a1b843718cbb0bf22a8c076895d12a615dc2b68539143a19244ed89dd13c619ec5518a61048a2d343f68b7915ee04a413d8b2d0d5218bc12987468cf719ec34a87fd15ee2a9413d809d1b0519ee5518a6112ba15ec50e84a719122a945dc8825013a0adc44188e51b020f62076c67b0baa2b3c0768b2d04821f343ea8b790d5212c468740ed959e03b46b6467b899e26a4120818d00c6037c2b7867a99772ab41528bd7154503b62ea8acf165a071406f8cbb01d9360e59680ee9b03089430a87749aff2a9c29a85370a4215b42bb8aa1155235fc6a38b231b0236144b54d8195422a9c29a8aa90a6e1484297856d0aee35fc6c08d471646133c4b585d90baa2cb421d8acd159e360c5524d858a061aec0a383b309fe2aa421d8447159a2adc6c2824d15493616140856f005618d26c1c09d049a03ba6c0caa1154e14d455485371afe351c50e88f512fa25fc5c28c21125d35fe5508aa9154e14dc5568aa317ae2f344c78b85187625aa6becb85059535ee4a084789af3229c4ce4d77871635d661084789ae70dcc5ce4837913a20da6b8c69b0ee935be36f895f1ab535b6120818c9ad7024c5684875809621d236bc6d704ce1a7c1504cbd930e2882383c6f50e0e1bca32bc1d9197910de32b8436814716c41b380a3098d2ff65fe82649ad300045c2402d806600b26b2c55b1aca03aa6b3c6950a1535960ca8b2c9ac711a44ab80ef07662ea408d83d89ac300cc3984d5f970a24ba6aec7f11545356e49e893694bf297c52c8ab890e71b5c36746c38d8621ca367c8030d9e2d343234d59930a29bc5ba46fd8dfa26626abc7d30fad08de4108840846708dc11988e49aab24245764d53955210cc17f4d5195422aa435d86a7028e0eca5ebcaad14a22f5a6a7c3b30ab532fe68a8cbf1a2d111638584449a9b20140044d4b920a09aa1a9c83306a535266f088a11bc520d641a83529a8f0dbc21989449a1f133c2658a631a1d0eb61b783ac9a8b1f0455c4a6994d22ae26a1c97311e9350659682809a7f0e0c1d085c89a5b32c4696411794c2045a330c661133934b63dc8d2c9a7b20944304be990622e3c5f44d378d0e2b52699ccbf04d134c653f82691a5f38cc1fb8e34984f22b46134d2d8b3a2b044174d298bc224da5f4ce9f1d163abc74d8be915a92dce7198e3514fe2dcc30c41218256048268dc82511b933fe3c5879304d52596351880312ca08d2674cd151a3d3306139826a99771a943ba47a594a22a8a320c6410cba089e1168226843708ec10d826a8f471e8c3d288bc805f00bc68d431d863a1f5a4dec3f104d126ee4dd89bd15712cd64458b35111d304644e826a8bcf2ab42ea85e70ba12ff61b3866e8fc71f8c29d4bd985fe0c0c0a88bd88bd72ab42ea85eb0e952b3e2ea85d9156d01563528054958b3304562482f99763044567403f97fa32ec608803e903f330440f481b9982206a1a1ccc106851f5e5fe87d68d8f304465d86c690232ff4408455597fa1552198cc1106610c766088cbb063919c66088cbb0ce11b9e5fe8cbb182220bc37347b998221ee258fcc1119762c7a31fcc11197618fa142cc110509167665d859c8ff332ec3fc400b9976002c6748cfe8cfb2ff465d8c11105e19f2270ccc109c114ee660853a9a4f2ff47004ce599763392671ccbb19c534965fe8e029a3b27944bd853e81cb1be409480e5187d30964b2865f8d3e221a072c0e503150a6e14d8c248bd32ab42ea85e90ba110de32f84370975346e02087308b932ab42e88af90b910f0611583c09a330c5c2ad4d138db61c8a629c1250e6d30963a486d514c6309201ac03518a534462638d0f82521c9a080c24d02022f7a685c9651521341e0958736936b132c4da84c702ea132a1c5caa9086625aa1aaccbb17fa30441aa87d7198e0e2a56accc10fca2b525b8c49b15291abe3578b5093cf2794554856913ce2dc2682c6051711340e50e857b139d33f64c287188f9f1f3c19a4cf3827a1dc2678c95f185533be01e8ce099d715a44e84ce7955a293c5eb4ce1824a337e2b3818a99bb27944bd89d099b70ac41ed4cd998562aa266bc14901ae09a25d4c08100c22ea266ac399123d334e4158c84825b04b4090c1210e6d334655485670e5d332e55688b517b5332624d859f09dd331e3ee8dcc99833bcc3038ef48fdf32ec67287ee8dcb343c37249ad827a181c4d68a54997f082c5524cbd824a220265dccd90db6336a57dcd011a1a2bea65bcaad06de32d62fe8c8a8a7b2ab431983650a7932ce35089fc99172ab464585c6995f017c1344cad971e) (ReplayFast.packedGroup 6 0x9143b186a51532373c55945758ade2cfc1408269013206b60208264832b209c59a8c350d46219420286b712c105ee63c843c82c70324550867506de11fc2fc8aa3143a37cc40f845b02c629440bd8589154a2ffc04e825d09aa1d8c5c68ae30bba373a0bdc1631546294433a881f08b62a846f980c906de11fc2fc8a1d13a615a43088aa518ee2ffc04e82b709aa0aac3b18b3f18c20ecc6e7869513b2156a0b1c81f0cea2a846f9836f08fe058c2ba858702f6161c2ba845b06de11fc2fc861d154a2ffc04e84d515d22b420bdc64f0bd22cb40d541638cea207c22d8aa11be603241b7847f0bf22a8c50e8a290c9e17a42e8852714c6058c33a8aa11be628a4327881f08fe16140bd4163954a2ffc04e82b705561d8c6e78b8d0d2a065455986a50ab635940b1832a835706b40d5828095d32b8c2ea8b2c959701041344a298cea207c22d8aa11be603241b7847f0bf22a8c50e817f0c3a28a430e817f08fe05ee0bd8aa49453274c2b48611154a2ffc04e82b709aa0aac3b18b3f15c63184195869514c6156c6e789d98d4a2aca42fc85f1451267e25484b103230644565818e903f03246b78aa68e5f2fc467145df9bda349a0abce8b17c6207a064caa90cea2a9c5518a1d17522aa433a8aa7154628742fc836f1be637d42b38611154210cc01e872f02ce273c552815715462a9455485671b3e0b74219803d0e5e0c2c308866906de17e450e80c90db61e6c4468419133e195c5708c8f011e0adc4ec40c995462a9455485671b3e10cc01e872f061618442fc8a1d0bbe2ba432b8ae10192076c3f783b08bbf30d42ef8bb082af027422d8bff167e1d8c26a8195049a055c6234ba9955a2f5c5e68a510f3e28f424d897b0ace18445508433007a1cbc5d48aa912f6159c5508433007a1cbc185849b0c221e7c50e8827133e03243914ba988b62a9404e8ba916061a540774ba981ee2ea432a8c7c960718f425349d98caa2cd24cfcc350d4621cc2ef823111151fbe34a84a681932aa42b3872f048a18f403a80c900c22cd4134899f0be51f461d98ad08e4317e422d809d192a07640ed8721160519d65538aa30cea2b5c37086e318522a8c5538c23193e19d456b86df18662a84558882f143a276449e893508d21b8c37082bd05761fbc6728ced19f21fec69582bf068e2fc46718cf50dca34e41a78381154a391c75b8d010f86324c69a833517a21b645f3880d124e274c5d782a513d2277c74b8ee10fa21b7c2b985850666291c2ad824d168e37a23e8cdcd1bb237bc69288111bae349c6f58dd51b861a0c3e88d151a2e194c3e085e098532ab41528bd697cf287440dc56913a520665c7881a8ceb34ac64f82bd057633946768cf915462a9c1a38bf119c633d43728d39069e308c55087ef0ff60afc7238eb7155236e44038b1d1be6159c6fa86111a022c8c6198ab1105e1f0c6498d35066a370433a8ddb1a4a202c4088dbf193e0af415d87ef19ca33b467c87fb1a560afc6dc880715462a9c1a38bf119c633d43728d39069e2c746808aa518462aa4550803d1be6159c5918c33156220bc6498d35066a37046ed880b0cea349440887c3013a37d4308850f1d0e18147238a1d1d6e36546e68dd5139e206404e8aa90ace00f474b8c2909d22ebc2658ae3125e077c5bf81250bb217544a0846919a22cc40b383670052359240ccbe71a4e2064770879f1322263c5c28c3b03be142c66886951ac536fe5568edf17ae261474b8dd71a4e2f9c6ca8dbe97cf37ac5f383f90d06275c3e84df995ca04426fbc9a9188d37d624d847f17ad37ce50e8b629bd303dc6d2c0fd1a9711fc56784628f472a8c11d87a30456352a0aec15d1b49139e27381f29bcf2ea46ef83b29bcb1aac1344ddf85561d726eec2ab04d13266219803d10da21c442288dc9523257c5484c47959e2b8a622c59d000a32640e44107988e041c6224d8d88ca36326ebce870a1e2062414c829122a3212571c4cf15c613226e9c93912a624d26e8c1c304d12e3604e8a470d4a2e326e7c6bd12362bb26e5ca630bba23725c6c3d7167e0adc13a84051115193e2b285d9086a090c3274b3d807a159c2198ae106110cae07d80fd167a0eca0bdc4570bfa0dbc04e8bff171a0474195855b01f603f41d98127136a058c5968acf02f613226e4caad06de322a6e3c6a10b3d34ce68a8d17196f081c699465782aa195a054caad06de32dc46481db0151371604e825d01d536d66808d1f185e36d45cd4dbf9b9a3752105cd151a2e2e6c10582070dd135b63d687af11c106ce0d98d6c9b7b2f8c74f4b25977219c2262c4cb164a13126ddc9fb07f130466f08de3186230426daca3f0b392cf609389b48fbb349c3ee8b3c9b6700c45504db19baa36626d7cb85173d36b650e897b139d36ae018826493b3279456b86e10dc619244ec4da99c6638d46d3c3f31b4b0fec55b427f86b209fc3b14da3815a295266fc03d19bd368669c834e98b30ff462c4d9f955200f46a94afd8bf209941b38afc999b3334671430b86160bfa5b1c9d316c6273a647c2c7191d36361ba8d8c9b3b024c1fe83d89b3716846624c8d86ea323243fc36710fe09926cccdeb1a4d0c2e185872e94fb29f41d98d6a9b2f24f46af4b7f9aa62dfc17f4d9586320c9435d4d9380de02245824d9188d2107449a4d8f9c6638d469883fb07e6)))) (q (q (q (ReplayFast.packedGroup 6 0x5fe04c80f082bf011c038415795420e841d585d7165a044206cc8f1170903360bf80c9143a2a9c0af830908fe21c455180d9019a16bc52885bf0f3e2b8c26a84d702ae1b0c23d415788fe2b8c281861d15422e8c55285fb03f213fc3bd8b1b13a626542b48129024a055c207840708561cf42ad8ab7049a08041db81ad08c5055e0888ae500ee055c393447b943a273c4c78991054a284435b867682af2d14231410b9c5a38fa066c309154e057c0858db71546036406685ad13021b646e68d2b193e0af415d800b19da33e43fd84e1101e1774704855514c628744e78ee11a023a1c06486ef1d6e32c450889a3197230cc14287b70e6a2bec6d08b1d1bb237bc53688151542308c5588d2d19262b546e08dd51b32384c7168e3f06fe11ec4fd89d70cfa1b9c0ab447b927a158a0abce3b071a0e4c0ab40cd8612057c06c887115462a9c0648d6f143a26540948aa508fe2c6c2fd846d15c61354550850108fe274c2b48611076627a40ec86db1636107420980cd0ab6044412286a515ca129c23d87449423200c68586a310761dc411085c08e07011431a447b900a10dc4fe4317970a2b6a166c09d15a1036655188710c3a0c2423f8aa7143a03244e78aa1154a17ec16685af1ab216fc4c7899115c62eac2e084d70a0213fc0fc83b308be156c59b8b35062e03645d48a110e050b365538aa30c8a03240af830910e22a94550861d08fe2ce453185d50bba2a8422f817f0ae62cb42ad8317166a2c1c50e841313a604442b48ae50c222bb4485847b0e0609340808be305992ce622f85fb160e2c6c30e847f02fe2b8c2368503174607640ed855b170601345ea4a11885611ea471ccc3038a3312066caa1084a104c39e8733019a00c4508487182be032420c46cf8dc22b6a085c15f154e0324085830982be28744f289d28217106450e89d313d2277c433830913fa1a9455286a310da21c45508433007a2a8c2b38b1b0c3a05fc3678aa10bf621b443884331546159c23f86db0f3e11b453185dd1b9632645728241022201f40858345098a059c0928b3c8d9f238c6e58aa108fe18445728845167204441228ba3094e318436748e3954211fc3bd8ae3068a13fc399855b0482238a622caa5006a099450fc1db1889238e2278ab68d9f1ff44028a1e86132a84551817f154a0c24322c6df0d9d18ee53184628613117c16885730ace00f421983451a320c22311c1011351106649e8478868b03dc07d80f91b490bd649e8c8503572ce4471415f954e2a8455181ab05ea2aa42198b1b0c3a00f450e80c902fe37cc23f856719a218446cf81670832057c39980cf0482188c36d879f154a17ec2368acf069a0d141a589fd04d21a94139807700d6156c4b489648c472a84219803d019e2b9439982410c7a159c58186231a1e1a5407789a900d60d2c31a458d848226a217acaa9086600f42b3830a83572aa4550803d154e032450e817f03562a8455485671b2906ae5b18b2308f225042b38cd102ce057c39982430c76191417a81ab0b19057e07b806102be03ec6a54c45954a09741db4c2f9a022a946da8c45185d2fb66cd8cc297c72e8c59b4a8f94c63212424cae30a020ed23adcbe31d3e143c75788490eb5201e1bc8a8e900307345f6470793121e6c383438190020e0215fc2bf0701138615f880686af13841ab48119a4a204261acd251c3129b66928e16861b0c3467242bb857633921a7cd3b069d1cd66678ce28d7f2a8c39a86bf14d921ce4af8d628e431c8455245c190e62a9a051c5c10145300e5828c54938b300c4e246cf8d9e2a9a612c8ab1a79307664a8aa493f327e45544bf18dbe30725f3c3eb0c0a0d6422b8095056a0f8a5afcb5f1541281600f8a048caf11f40ad85591529123e24786568c9f18743274a37917628da240c35b09012ea60448cd68d0700dc07c81b5008a01c20b1c1630d052e0e22f8a1d064628544e9855b024a15a407d80fd13692dee0758d6695b724f456d4b3581f22dea1a1ce3f1c760d0a34bc09704c91a4634b8690963f1a9407f855a937726ec7544b17848a1c8a01ac2dd0069045e08b8aa2865f07640ed8ae0807700ec197415582b205541324ae9963e1a0a01ac1590069146e28d8ea694fb0dec53e4a9994e6353253ec3c31792195a514cd1f0f9d27666808c928d8f09d41df43358d8e0cd21c3c957070d21ae4218c24903f256c6ad46759a2a345c3298d448b2b2cb4427431f863e0c8c075425b8b3a1efa0cdc7c3177216720bcc9571859058e6768b1e8193287455380c902c62ab45518bd70cea05e458b835903361e7c52886b5154a02744e989df13d226444c7879f14a224f45c289370e46142c12d89530fda1a5455c80eb049e1a945768c850d7221ac4b0432b8b421dda0cdc991131e2a8c0cac79f0b2905e60648aa702c62ab46d68aa317ae261424d879f14a228f45508675032a17cc40f84d5056235bc22d879f0b16066c2b484350486184426583b314fa05e4399419b8b0e162c2b4861109960cac0928ad10aea024c34a819b034e09a45c184a68d6f1b5c432858a832b03245538163155a36b45518bd70f3e294424d8a3d154219d450e89d30ad2184440f82b709aa0aac15882b515c6132c0ca812508b60ecc2ba8695094e1adc552481f954e058c5568aa30f3e294451e867517fe2a9235bc09d0ab6) (ReplayFast.packedGroup 6 0x2e1a64cc6df12b62f925edcaad0f3e2f6a64acbc11afe38ea14fc69518110a761cf8151053e0a72649c9e113b5323e6c9826883ff07fc56e4c278f3e309a5e9c79b17a506ae2b183bf03553146552825d18f92fae2fc8c5088971b8c5c28bea8893014c12e82f0826304c45c3429f88920a7c2254c7d954a17ec09d81f098ab17ec6214c4d8fe2322439145a799ea169c56a4c4b8f761c7c6664c478bfa312a609c93d1b21302e07b8c0a97bf04c42818a549317262c5104bd58d6a2da43444b3b81ee2f7a583c25d013a26f622d8b3e92cb1c8c59d84a69293126c4e74829807a10cc399481f9542308c1b048079bde20423c8caad08fe17e4236470d8db236e237bc1931686304a35bc92b0a15198e6e389268c771c34217457d9b9a1b646ab44d585b6351a22ec42b135111060e7861887870efc3c886ac85c30b8440343578fe6129a160c357058108564ce869b04290a6e36f881e8467024c07840a38af6028a076c5fd06ce174a051c0a301d9059609384cb01a6063a051c0a3154d052e4148dcf04d5028e0ab80a30296059420c8aa5090e1564551857d084231fc2068365154215e42b68577184a0f0c56d8031152e0d1406786a50e662b944fe8225048a110440287d5086e0a6a0b2c14b02ae028c55284870ab22a8c2be841912ae108463f8365154215e42b68577184a0d144d983c3129209cc017863a829703340ab80a31542121c2ac8aa3154a2ff40a585fb046615f42bc81d512ca255c20c85770ada0d1432781650a72356c612845d0d2a1f341158ae5022210ac2048df70ab603bc12086a5012e2f541598daa88bb0894352855b0812044457282230ef208a41e0c22d0e8d08ce36d879f0b8d05962438aa317fa074420c85fb127a104420d89670222156c3128ae50d4a2b6c1e082230f9a11720a5c57912ae10642fd84870ab22a8c5fe857d160e26cc2ee8c6110ee09cc23184d503b607644b3873d04ca252c01740a382ae121c55180cd154a028c0a58bfd02c9052e0ab80a3154a052c0b2c1651541052e0518aa502ae03340a5416586de30ac234895f013a15dc2b685590afa0d14077855b0d2a1a94112414b890e1564551888d154209d40ea85fd0afa15e42b68577029615dc2b684870afa193c0b285790aee15b42438559154622340ea85fd127a15f42cd845b17fe0d1426a8b8d0ab62b8c2628695049a1a942ea85b5025204941138bfb0cc625e20b2c8710bd21bdc35b85391ade00c4398809d08b61a940b28d82829730ac234895f013a0d144ca8b31023a135457184c50bb204a45c6855b0d2a09343528227159e0fc4333814b168a09a20b2c6950449028e55285fd019a055c2438aa304662ff41b78a6315c61354615809d08d20f64550895f08d202742bb84870ab22a8c5fe837306ea252c5318ae302ca17f41d780a30db60d140188c2f01de00bc34a84a708c6091403c80d089a71f544974317880a0c5a119caa50bfa24f40ab84870ab22a8c2be856d0c2215dc04e823306de0dcc1ba835d1856252c234895f184a0d9c13684d3068a2a82269cc2f154200c439880ef005e1a9412689bd0d2a1dd44108c89127a2a8c25382451682062c5ea8793025208ec57684d30e8d26f62bb856d0afa087446e88e5080a2f542d489bd18f908ce49e8c4708b62cc41198b38988f30ac234899504662cc24dec243137930be014855a984b076408f423389aa31846e7823297fb298c52885c892932c9c20289fd0d360efc2b18aed129237e2583cb27080a2c1a53dcd311b1e29ea59cc36f16712f8e680833497ab2b940684b83856e210c5ff4b3988b62652331cae50cc52c9e35e8d54960f27f449e8b3892f32e5443743a187ee0e822cdc6df0b350e4e71d8392921f2f446ec45db9c7a0e4a0abcaa51542243c6f980cd164e2a8c0ab85db12f210c41b7845b128a26544b3839b150925e649e836f14c217ec2bb856d10560bd44c9897915ca08cc0e8827506de116c04e8995023a0fec62c83b3162a0444120841117f5176e4878df3154e15f458342338af215f420285db046525361b38afd11cf076c03e45db880a11a44ca8b3110520adc13583178d36222a0abc90f1be615e40668aa5154e15f44ab882b127a2a8c53088e713660c5c20c85770ada2c9c4a683650b92176c0ab494d954a2a846f9890f0af20334553841912ae2a8c5308b27105615f417a897913660c5c37b88ef06de35cc4a688c90d4a05a454b46f78842259c1e543179056218c18b87a713061c1437b4b7d84863132119c579150e138c34d823304d52cf61b38b94921318c45fe48e79212239a4d9c40513661a6c4fe4b398d36158a59bc0310da12c1e4f28ad713b61b8c4ebc6e10c91085610a8776932b17f45be490f81da37ca09acaa50bfa076409a48a78d36229c4fe487183b20ffa3c4c1db07fd1e1e37186e1170a243c412884087172aa416d838a8def1bdc379474596861c9a35bc367173a232233ecc2f19d119de120884e8baf1e1c3c48ab889af25f4612447b850a1eda207cdef14d90bf609e82fc880f00f421986d0868738b43ed834287e736642ef8c310fa62e6c65143a187fa0fcc6e8431390420bd2184c3131a31033629a80cc835b052415383d882bb2a942fd809d0b522cb41d9815d026608143b185bb03e9063612080b31b1e063206cc51101b1)) (q (ReplayFast.packedGroup 6 0x46c0a284f9184e1d72061caa1007a2b8c1f2816f0302061439985150325023e554893d083230ac5cf8d9112ba023c37086e31552294445a8aa10f3e00a40618cd301b221a45218df307ba03c451c88c507f62cb440085091c1a128a047c8bd1c0e023a061caa115c6131c0618a391be508ce07b8232845b2a8407b88b50dc22e140888869104a01e441f4223824a0f920b8c1bf1b4d05465538dfb01a602b406c84f6822f1e7c3f886788163039c55085bf0446039c2a285310a4a18cc5508aa7119a16f42d785b70b7e186c3138b29022e09b40128029116a2c8c528893d08322e7c6c88dc702a205c4410898b0dc221a4411883f056e0e741c884ef09f22d7c05883b882e32b8c2638b130ef613fc55781810cee10e47014151954e10646e386e11542054407c859501b2272c09e83e713de13dc286817084472aa42dc82b9077905c65508aa702a20ecc70786e11bf50546553879f109e0a0414f41178b7e385a073caa101ce154c5ad40e79c0a18cc55088cd0b7a16bc2db85bf0c36189c59488b5184224bc073817101ce2a9c31988b51542308449786e10dc629443cf88cd0b7a16dc2df8b2901b216e41328099172a26dc572899311ba25ac41280bb018a2e144e586fb022e04f43828aa514821d1c3f881f90bea081c051815082e30f940928265154e1e7c52888b507ca04a45208c1715c62a845d1822d15ca019403f808504761d1c2ca8245000617d43e2822312d205c2116c8e7154905c6572808504761d1c3e6826b045a0b220a8c13704d1039e5538633116a2a84610892f0dc21b8c5288e05007a157c3cf85af0b6e16fc30d8627165205a401789190d7625ac0a880e71c0a157c3198aa112321aec0b488b5184224bc01785bd0b5e16dc30d8627165212846c88171154e1b843718a51116a1e7c434882514861d0c4628df282e32b8c60b816b028e09a40498dd707ba354412083f081cf2e1470889cb0df6036409e8aa503f238643cf8ae51a221d1c0b880e7041a2ada70cce19154209143f880d1014602cc09b83b29c332d442534e11954225ac2af86bb02a2294401e8ae3182e16540a383b3135209046a886a900ee01ac68880df03f52f661208bd8923318cc45a8aa1184205a40178e05007a16f42d785b71652364448c4e058c662a84553879f119a16f42d785b70b7e2ca45548e11116a18cc68c893d0c662a845538b230b7a16dc2df8e049c2322d4591855314a2308420c8c2b173e374c6c8895d011e252c45e8031005e2466553841915422c8c3cf8d1d0b2a03dc6eb856f053e034245ecaa70c6622f4132822784e2365a047caa1011e02645ca83dd023a2b9410c8dcf1232264c5718559098e04a406180850e8e0ecc13482450fe61fb43e680f10bea2ae43528a07044d22f63198aa7173e1b8437185bd0b7e073445e8ae518272e5470045538c6622d455088cd0b7a16bc2db85bf1652154c70b81a103762a840b48a97005e10644108c131b8e16544348823107e38441ce839101aa044270bc2b91c01154e31988b5154216f42a98c21083238566c88995154919de5508031156e2cb433b4e11856e20ec56445958ab2118a2a9c8cd0b7e2a8415c894b154e1e7c2d785b70c36189c59483e90b7209941368031005e10f470786e10e4637ec12285530b29383e5508aa70f3e38345a88853094e091442780b30aa62cb2706c13d0162272c5714e0b8a162a9434a8b51013a02bc0fb4e07927a1064702cd911bd9380e550803716be2b94688cb410f3e37fc68842b981320ae2700c5b904c937fe3cf8b410e4e19e45a14975949e25d25a4c79f04ce102c5a487af1bd537f6502820104122ada4e5c79f04ce21a437d89ca92eb23044ba4df98ffa20143564ca58d5a3292466cdf9051623326fdcaa70f3e1c8c5ab8245016537e62de88cd021237e42db8aa9127a22d46c883d71be537e63198d191551233631988b5002e004400a88cd127a34646c88afd1be7027455248cd8b7a005c00a8b2915520ef44664ded954a027412e8b2f167d37ae38589ca9a7334e45564de9848a1e825b3c5fd166519be5b389d0893b12743374dd780f201ac1ee4dd1810201b41ee4dcb827a07c26e3c01f0032024c21e83dc9b7f255c42188869b6b091468940b587d6024c07b80b49b5b18141f14dab858e2cc24a7caa1155200f403a894e9a0b0d1c3f38cb9199a2762249c2b1092634126d2c2b11661366e2188bc684332b940418aec842f085c10c8aec939b1bec4e64d6b81ee35aa574cd0115d126ee4dd8ea69b2b30cc55887b89b2736dc2be4d7f917222d42fc85d0922f22dc48b4d73907a208a1a1caad08ea1a220f3ca6d102a0d0a0f2c1e703ca03aa6b2c0d7016207ca597caa5025e1c42216caa9085a2cba657c09d0239064e0c980b3195d193655688c10c99358e1ee8d5588d2221a6a6c0ad018e07ca6a5caa3149e1d1a6a2c897140e222a3adce970eb5296e49f8a5a9a7b252c2af854c9a772ab445a8cd69a7317ec2364d358c6a0aa427c4d27955a29346934699954a04ec34c4d2790d21a22692c27106cd145628a8b2c9a3f02c405584c4982b30542634d1991521062685c555102515462a8833b0d7533a6234845f03bd339654f826494af22a452b890719a517de2fb846b0a0d338e556879f08a1335e556879f199f29445ea4b878276) (ReplayFast.packedGroup 6 0x2a9c3cf885282a309e41e241438fc219fa098c11d159628e208bc133167d03566828ad481a311a44ab83dc81631fc405840cf84d218d409840c79c7a2f02061caa70f3e214c5d940b196de2a8a049c265051a131a047c26500960a0203fc07f1545018e03185a280ff15640a180d1123a24844a08aa715421b843718093011e0a643cf88cd0b7a16bc2df8b2914a224f415c8aa9007a0ee455381431542034449e8aa9007a247449089410dc21b8c0678093011e0a643cf85bd0b5e16dc2df8b2911a601fc0b482df0dda20b4398802f0d4a02c407b817f0766037406a80c3018e231448d83b681632a8401e8a51154e1e7c088863d0e9208ac10f80b1003e01e41d040b184d22f843078a8702a237fa03fc0d112822a9c0a18aa10dc6033c46685bd0b5e16dc2df8b29053a02c43b0807f1296099409282710e6e08b417e40b1819e050c0688941053a233455386df0162234c550893d155200f452889210126023c14c879f0b7a16bc2db85bf0c36189c59485b904ca05c406888d3154e050c550893d155200f44a080cf011e23342d785b70b7e186c3138b2901f602e40bf80d9022e06140598533154a0e4409980e109ee14240ae41718e6618f4120874902e22a8449e8aa9007a250455385450dda20b458186950502178c17c41718302183c06381711bfd06065538aa10f3e234c5288941127a2aa431e8749043e08ac393803d123a083434a8853168606043ae8b810232138c134823d16d508364698a51154e1e7c55086df128224f4554863d0e92094c01e8733048217fc14084530d4a2a944c083b103ee04f410687c1156e09e41e28a1b100a1dc21dcc8df15ca1af45ca8111053a252c07b817f05be030c416873117c2037406a88c509c50ede5f084e287432e0464142fd89b6133217cc05b04d10a7646685bd0b7e304a068c08f053223342de85bf116a0ae462d8ae5172a380446685bd0c66050c2df8aa7116a023c14c82b918b62b945ca894b14a2239455086e10dc616bc2db861b0c4e2ca401882fd07f60e8430780d910d20344596856d0a1213dc27c813d056e1d0c4e540d182822a8406881110482369c2b681bf0a12169417c829c87430ff40a08aa100620ecc0c08269022200bc02082df053a01c217ec0cf0b7a22d470a40c7954e2a8437086e30f3e183c434883f139604f40fc8b51017e031c429819085732a9c0a186df1542033c049808f0f3e23342de85b70b7e0ae41d4839f0b72099401882fd0da23022123caa10166091a17ec3e715421a545a88aa5026602741d98b3f050211a43528041087a2e0454d41438c6630e44a08aa1154e1e7c39185b70b7e24f4554803d05fa294445a8aa90286023c14c8aa70f3e1c8c1228aa1007a1b4457288df16ae033c2de85b70c36189c6fd8b4103021d7408c89d485fb15143768e0b076618f217bc6a5110d0a3e37186e10289050e550803d011e0a3c2af88cd0b7e0ae44a58aa70f3e1c8c6fd82451bd2021c0a142478766213a0a2c40b04ce11d43d840df810e0442067c6331182255c55380df126a0514067808f0b5e2ca4554879f0a162504550855f05321e7c5c2886302fe2c0a06fc1451552033c3198aa1154e307c460808f05321e7c46685bd0b5e16dc2df861b0c4e2ca40d281cd094e09145a480df12822bfc62d86a911820a644a08aff18b62b9417b8271007a2e5417e894b04ca036c39840df8f3e07340d28aa1155200f42af8b030da205fc0c28ae513961bec6a5813d01bd051631988c10831033e31988c1083218cc34a85b91542024c04788cd0b7a16bc2db85bf16522aa40a280cf05fa091c57283a0848f2a84554803d0abe2a9447386d1129609941de80bd0e6203541dc40cf954200f44608d7b154e230414c879f0c7a033c572829518b6294449f88df045637e41df8a070d360eda0a2c63315522a9c2dc8aa5100a1ff404989571182023c14c879f0b7a16bc5948935128205145728247165218cc55385af0b7a023c14c8aa50d2a16e44608957126a0514572894115420e8605c83a0848f18f43918b851076138c3a18247145a0a5446f822b120e0efc49f866a877304cc0f842fd807a157c55280bb05ee239c4a582650e6203540bf82fd03e10ede45189fc87432aa401e855f011e2a9c3cf88cd0b5e16dc2df861b0c4e2ca40bf839112ea06121c8caa50266045c1db894b016506161d98ba302321bb429884f882ff183c14883b2828b25045508aa9007a157c3cf88e702221b441de80bd162e2e14431860e82870ecc6248268812705140498aa711823562049c08f165215e4365814317d60ad4528814511822a8414c85bd0b6e186c3138465174605fc04983e3121601e41f588e5128204420bfc465119a2a9c31985b904d2046c023817f1645051655088cd0b6e0ad46c6814483030fec1d041458b72046e1718ce48117022c4db40e78ab21baa06fc1f9040e2a92061ca4f10d2290a058c0991c01023e553879f119a16f42d785b70b7e18cc30d862716522a8407385250a6202c445a8a511ba62c8c047863301ce02c42a285310a4a16f42d785b70b7e186c3138b290b722a8401e8aa7116a2c8c52883bd0186250456684a1172a026457280bb01de0f745f78d1101be0fec0b883a081872a8401e8a51116a2a9c5ca8ae500fe34440618911060a018c0a88269028e))) (q (q (ReplayFast.packedGroup 6 0x19a23ac50308e9067e0cf8dea8afb22a43c34551915e1b3a19ac3350a8318fc68240d58c7e035218bc1d1062d14a66238aac89bf25dc6b944dd85a6154224ec8291541110e2218b7c88431e24556441f90e22ab21abc357154d104650b8a98846f22ac11b4407915a35621dcc3b9154d0e861b583a087230b3c1c840b5810e02d2173c3730939014617380508807259455342e985d22a7a170c49705c10e5645786c286870684400432f98961cba191cbdd15590bce00e801903910846011801f0391083e30283d883fb36e44338db683e31a540f841ed850e35ba0f3ce871031051614c80c881d3282c5fa40e38c0a17ca058c6070bfa332a054c6f90161029e13a86130c1e09ac531821c8137301c5534055954e015416d8aa905da0bac21284210a6e152c29485411426232468e809b0dc61b8449582a513b6029c02a82db15522a9c1728a1305da109421082eb0a82232404d86e30dc20a944ed89e9180a1b7c04e89291256106c3218b8509ba37ac3058b830806138c55186a5112a03ac34a84a70fda1ebc62040a795461e7c0538271184a21345c28343056e298c4fb86ea814f0154176842508420bac464809d1256106c05388c516e9029e02a886f15421b7c494892b12460bb4212842105d6232416d8aa905ca106c44384e30d4a216c2ad8233168e019c4bc876d18b9026e02a82e5154e0b6c55482ed084a108417585411192284c29b841b013602a40e681bb0342263c4ed80a700aa1094210854101c5029e366850b0d2a027405380eb107a05143528a4a8153026c02a8aa705da109421082eb0a82232429b841b0152261405380e3911a2a8a054c05505ca0b6c55482ed084a108417585411192284c4ed80a9154e284c3668bb10f521e9c43286d681532a8404e805505b62aa4553809b05da109421082eb0a82232420d860515461e7c1dc8e0b116a1a5459f8ada814f027430286cd0a161a545a885a301de07ec099807b04d218d415584f8813701541728aa705b62aa4176842508420bac2a088c90a6e106c36d89670d9a142c3918aa30d2a20143fe87f3013a168c07780eb15421a9459d8067130a107c60284bb0bc210ba033c63503da128c02bc2ab02660eca02ac4250842026c55482dd05ae284c5538927090a23244c78991170a015436d8db50e462a8c3f88aa1080e019c57080a719dd0156210841b01362aa4553892705ba109416b8a13090a23244c78991170a027420880a903ce1084208841b01362aa41688aa7124e0b7421282d714261214464898f13222e144c28605015202744e9856916c6083c34a86af16a21a640fd85a301de03ac570813d026601ec074805504de1ddc0b8826900ae25840fe8177000a08440718aa2841f2a9c5c28ba5190e191c150875713020bcc3ba870f04960e520f3c6a50d4213745bd40e38f8a083a054c98f154e26445c28a130d9a11dc35188030f5209144b080a90f6a038c39940a9930233cc34e409b954e026c20d8411084a10842db8323155a3b842e485fd14c634ac5518ced0b8e22341a387f903b20cbc3668aa118461f9c50a8db718662ac415d8dcd066233e423986d91426094c3fd8c9f13a633d457d84e1105e1efc6d0880f13b2177458e8ad51c1237646368dc1127a15546ea8d991c2602a4495892903ce0adc1588ab50556138c464889310b630bc10e84de83cf284c5b18927175e143c74b892b127a38247438473193e02745508ab1184617f475b8bff07c6268c2b186ef121630dc4fd81e715da15f45728ca316be044433880f7196230344e78baf07b502a61918aad0b6e109421085fd15462234366809d08362dec01480a9021e120c5ff44df958e0eca241c8a915b50c8e2db809b0836108426f82b5142a120c1388a1d0646273c4c78b850b5e200c28585f48b5f0bc434a85e28907285417282e7090633f442644df99ba249c509898f1322274c5c285af1182255c49b84df0d4a1a8c3508a4709ba2b645bd45af8ad22e14509860517fe0adc55a82ab152216bc34a8ba50d1a1a84432888a8b5f02743b186050b4603bc0758b131ba21a94134888b116a3164307885b151d026e2128421001a00541378aa7015218142dc8aa7002a109400680a90836026c2d785f58f3e2a8a04dc421002a109400680a9083616dc67e82b5013616fe36f831f92be2f9204dc09b1b5a18142df8a1d063e273c34a898f13222e142f1c3b9154516fe5d5801500260604277807901021dbc0f48af08b73249c509898f13220a944e98b850d1a1a84432888b19660adc5ff45b78936249a2d7c6cd0b4b2cd455045a3813a2fca2cac97b19cd163655387f1111a1c8a2c1cc4d154d154e5ea8aac8a673ab476f8d3689eb13e457584f488eb2a8428083b308ea090c2c64525900a289228ac4870b0513fe03b806b03e501ce044807303e5136e1498ae2898f1ed418044759892212c31a4439941621aa20cc55f17310a6e454829a87f70ecc1028b2c87d71b7c4af81de87cb282c5d789ce87b718d42f843b98c8e2d3428543b78cde274a141c2b105050e8604188e687230abc14142fd8552300215cc01700220d9c2fe83d6853b11a422d893084a7333438f872e847b306c277422d8ada15dc596421f8bf62e2a106c2b710860f6a0c2c0fd08a603ba0c0cd3504d105fe15a8abe82e309a4148846282bb) (ReplayFast.packedGroup 6 0x4240d8812f1aca182c093872d0eaa1d64103410984ba02745838b3f08d22b346158aa910ea00f41de8b46804b067c3858a0d021228d40d28b69039a067c0948aa500fe09c404e8a330b660dcc4a5868f099a14fc3aa802509b21532084c10913b61a5425382c904ae08a4117824b0a56374c22d8b3910de109c30a8aa3128235b2084c1290ab2121c552809d13b6265c3aa81090ab22a9404e801102d200940c88aa3152e353404d86a5167e1ddc234845b04962d32084c265021211a422d8c2b126a2aa44a083bd051625aa084c2b9167e04246b284ca911f027456482b7013612ec2f0888e8f6f0ba43db4b4d878a24d25a4c46919b12d1e5fc82649227034c5c8485f95ca29bc1ba8a3314562da4303821913b630144f4885f0a56244c6014b438532028a012c3bd10de09945548025005230ac0c5829f09f502a60548aa296531c6c57fc12710f903d6552809d04ba2cbc52483b301ea09a2579c45b1bd92bc603f8cd686ef22d41bb4aeb853220ac1c5408795420ecc0438bca8c9717e432547dd95ca020c62d8aa283df07bc44344378fba36621d6c07f17410186556836f0c66174202dc05b00c2156a00bcaa30e8e1c9c3f98436801f005c0078013155a18c41d647d388da01fc24885d28bbf36642ef8cc70fa52b862198bc695b70ba4517456b888e090c2b544638532118a3dbc4650f6d0abe1578c00907310142178a190d3620e256cc2db0c6615324ffcaad19c62da4665426f8266140c279406593fe277c4ed401d803600741d9826f048a2c54572806515462d1421f8433116a250452888e10fe61fb449787cd116a250449786df0dc60a945668dd3126a2dd456880f112ba093c3528ab90a7e284c1258774959726444c78d5e958f116c0774ac39c66244c71a4abf955a22b45ed4abb852209a255ac1cb07e118e655285fb0c7103d602280f491bb23740514aaf84c2141a46ec29911b92a7e0ad855916e12a663d288e095232aa401e855f08660b6c37640c98282032250dccb10e3e286a547cafb1b41173602a8d4688db1734594846c951b1a941998886945b28b417b80ea8e07140428183b308b60a042b78702950f231c1e54a7588762c0a527c56d0aee2ada525c47d0c2113ee234895f01d512562bd8495056213ea3e1cd2d0f852926552809500de07da520ca0d13b50f861f084f8945f0ab446349d99086286461642a98552140427a480d959a0442405c80b101a331c6ec48838bf231923dbc26506ce220a156c465013a0ab415c42a38546315c0a0875c8b3b0d1c3db4361868e1cbc4ec8c9f06c232c43db859d154624c42d3461d8c3a18a455b4a2d80a6117c07543618e5e27640dc859d193e1b6c5508c230d9a0d82512c36f17fd169e6808ced1a56169a33ec67d15a9286e65c8ccc942f0a1c6154a159b4234aa4ecc9d915aa34aa508c59f0e311cf616c873c93ef01544a249ef95520b7c4fc46c391ca25043614637825218da337c021004600742ee866e8e371ccc376871a938325a46c049bf943a15ec3ba49b7955a18cc6e4445d886a11724c9c24d1b05064e399807503250eb65568633118e0eb24c5cb8505dd262645488e492f3284c5b149779a1a348a4bac9bf13822ae2499cdcd0db236c23cacaad06ba2aea037c06f01120f723c7ccc3198a1e3c3ca8ab88f2f1e643cb41b5928222d44994049809206d40d7432386462ab20f7c1ef111d21e65068d428ccf2a8c3cf86668a47126c2918cea8f9f33b45f146e999361ba45cd44459492299c35a4335955210fc01e8878865f1e6c4c48444800b20bc67687c3068e0cbc4ec8aa30f9e0cd465f8b9b000a07224b2cbd3154525865318a3c9033032427c41238246341a3adc491103114365e78bc10c021d6a284cba30a1214345964931998a330c68a8d17197e1f242d04923826613da490c86919450fce6ea8d9907e6378a434ccbf10d1246616d8b229223104c4a08934921715b427e84f4919b184c26d88bd8042037a45dc35d087a0f8a451c8030d2a0bc4552489f979209941b3862f851618ba200c5f9080122761438d968ee705a416f8772912313b474b487188fe26a4266486b86ca21da103c2070da921a65cd8aa50006326c1344237930e08da431caa70db6357420147978f2e33040e4471b80ea1c6c48f484d8db61e7c1e5484b8c9223d241dcaa101ee325a414ca130f01208e4548c2a85270a4c2808d0e9033157c1698ac2900300c442747e194261e223e0c5f906ba0f9a3d4caad1176349a3d3c2ed005d1e263248bf48f0f10c406f44db8c26136a3b7c04505011db616d8d3c8957298c51785d080e3157c1de85f4806f06d402280f9006e12ac038475784ca122c6294637851a18da39bcaa90abe00f43764729856e317a387c47d15191b3e55685dd08fe34e2361c8df15ca1b4233fc5fb08fe2eaa036c06d12d119e64c284c79416273a19fcaa9110e2244150833f098d0c8e5378323169e1ca21f9cd9907e622746f04677943a221a337c47f09b519ae15a846507c5136e134863509b5166647282170b31190e2ac861281bf2a841d980df04d110b655482db085918fe55482df113d182e09381b1032117fe15a884c8beb056c54a45e3856a083a2dccbef05320bfa2dbc07f0c490c361868cc305760af464f8af3198916be3038a748b472844553406781ee)) (q (ReplayFast.packedGroup 6 0x1a3c6808d888def159c37b488f803a31ca42fc39910bb00e448f4859837233323eec1b91b110fd62bc84f487df21ec6ef887b07de0fd40db417982f21f72420caa5118e3142417c0530ee102262fc82b51b1901de03b80891bf90f0e48385d7078518e60ec86388efb0d9c63b471d8e3a1df2408c62f15f5202e2338aae8ff311a44ab88828feb18cc01247e792ae230c49647dd84da30b42348afc8f9f255c4d944c9899a2c0426447c5916a30aa142c285199a1cd457a847a8f7f0f7465c87351436327c23d47bb8bea362c56044c58ff213123d5c6250c5e13123d4ca7515411e665b1854913ce276a198c3dd06611e066f88a6c8eb337c461a47579be22042397cdef18691cb65e8880a8e4b2f446ed46f3963a202a374cb1d1bb50d3e690834e8d1f348456a430d861a33e233dc30d19f5002e186800a85770aec67c462f857633ea312c2bb0015185641787be8beb20bc67b4347868e1eea24ac3470fcd0a1614287ba80cf03e4033428f961e0a3a00ac015092915062a087ce8ba72a1c55642d5954a359449141cd85aa227a0cfc1cd033d170e4c388408b2b0b4457043ad875a32aa012c35900490b3e167862e836b10cc0da431794ba27ca0ddc1bb0f5103a64b980e8839f073c18b45438b2a2ab229dc725155911b655685fd03b60dd42364507943a2a3226fc46d1559137626e8aa8893f2ab453e8a868657308c129834706561cbc3f8847686570d1c3f382bb1a560caa129cd2b068e1f9c15d831104a60cae195849e89ab18cc26a44d999720d5c66644cf88b63712039c073140913163fd84c4893f0afc24f8da0898b2a3c15f449f99f62bea235cbcd0817263c5c243dd850a1f9a1e2c4910be90d5e65f82f30f321ba21a8c2910d750cae0058cfb0ff50c466198ab106610c1623e82a8837f265c74341bd9b1e06f40df8da885ff091420142c59b262aa20f3ce87102a032c47481e685730974516428f92ce2a1212bc55912961532125c841170908e650c8781058a09aa117caa9052a27e2114c46b0afe141a0ccc3c5078e24d2049c5dd0c1605645e480928287182c1d940c38de61eac253401d803a1b84371840b16122a8a05bc94b0ead009621889f6803b2a840128b85016e050c06286df051e030c00e8aa8827f02bc5a840e1854e05041ec40c394662da4510401d8532000403f8aa314de2a945198a350c0e23c42ab801d05a61aec188831b16ce323445185b310a607ba00ec8f10aae121c519807f154a173414c883d00022a8c30380c3128210ec2238935003a16cc1ba8955182e07bc09f80a101c104fe1ba809d077a1aec4398228803b155c2438aa514de0eb403f8aa3013a28cc51a8a2b0c0e0f7408e8a8b143204fc0cc8b3f1472093413086a5156e222c1a886bb077a022c5ca826915ca000c00e822b04361afa061caa514de155c24382990002027451a8607045e155c14c85b30446030a117c11d12d600f4182805b027e0ef40458a4b04d108a634a815c83df121c05180e7077a34f20ccc01b024e13145d48d86827f0274009894b024a048c3fa87ef167d04260578b3e81c32d440ae40c386ea04241b340b7818a0094519846908b62e141478935159a0a6405b85b306ea255449e8aa9024a0ef44b540b78dbe116c0128465051e0a645198469126a2e1441e846708a6050c062807f1546181c05b8299107a01fc5518aa5013a28d45158607093e174c50c84e303de216411c8aa90ace23c446b8125151617643fa84c50e921f140fb81f501860934052898d032102de09f8b95127a121c54585d30bb228cc566846508ce11a4552809d14d6299450c84e3110e1a9405b869501c22a9c3cf83570136129c25d863d155102de0798d41016e0d44182413f88b628cc0128b850002031409f826482872a94062807f004a28cc5b48b85028617340cc4143804a29bc55286df018a2e1400088c716d228cc2e185b50b8a07640ed828f1432181c09f81430ad229020a1c199053202741eb82b7023a0f741de814309be217460b85431471050e019809d0d760bfc4a0844711e224d460b84cf10e601040b5824d028506665548a20828709841f8413f970a11a4232828f107a286449a84e3110e21643528773155104261de8ba6818b1b8405cc6e3142102a60a1853a80cb0dbc583404184d20ecc020855a804b181c5378a3304e22a9451a8b6914d629941f2807f004a0d743128aa307422b6c50589db01720ef44378aa900ca27a44478469015102e65378aa500fe0d74303862515b6282c5b48a3313b628d45518a6b14ca0cd403289e9111e11a422d80a9926a24ec04d852a804b181c5378a330dbe09c40e681a5154a28d45b48a6b14ca01fc2438559004a156424386df017228d455281db14de02741ba8b9515ca02a45518707011607340d28a3314562da45358a650c0e056c2a58a0d033e1c2c288809b0252217c554803d018a0a643ee88db123a0f144ed82490496300c3bc877712362454352826b11462672062c2ff0d76132c062813f1226062205cca35154a076c04e8375172a2b940548aa30ab2181c0e681a516d2067c3858a0d013604a40c88109154a0274551808b048a02e425386bf0d2a2d440fb80f303321f24352832a8213337c42f8aa8804b00945528a0d02120dbc1b3867b10ea2d22084caa502b609742ac809d13b6) (ReplayFast.packedGroup 6 0x328c36a843711863a1c0df864913a117460338aad154a17f403d813b04ba30745508c9f103e0af467682bb18660a1457d8a151a56131436d8d011dc2129c3b787ed0fe634cc10044b391722c8c2eb449f80ce2ab423f8aa5096619a401a849e8967019c552809d04ba2ab423f813b0bfa01ec2b3848f07d6175c2e883cb03b607cc55085d904ba11fc2fe807b091e12cc04c83df0562023a259c25d0276159c01e83b3011e271c6d2828b144612cc258845308ce26d4120887c8baf0dcc1ba8aa102aa050c047458793d60eda2b2c3e50e45148e2eb878c8a1b28cc49389870b810b5e16b81a883cf1cb410481e687cf159c41d84da841b1fc43918b5513ae1ac2104cdcd040b243c55a4201993e0fac619828514da3424704850f037237346768d8914521cb44878ab50aaa080421b8ca31a55080670f8e2b102e38247238eb71186384c42b8e871c4e14345b18e3b141e280436941a9807a159c1458d52807700ec554406780ce33f20cac20d1ac5053e30283e7154204ec4cd8677035202d612e8aa10ede02741348b3f032a02d4100820908ce053a0d4c52303520a5a0cacaa10ede037a033c067147a2d5a033c927131e264403381948133181409d899b01c60ecc1fd8587052d019e5528aa104ba027456f89810c0a04ec45a8df51336038c51e870301322b1c264814300ce08142b28587165928f637086e311d11c0e3cf8723048a2e7c61c8aa9128218f401e85670e051fbe24783668e072bfc1d9467784ba1dbc071809d0c0a03cc27d826904de0a5c15b86768d9711fc365409988b635ac528879f147a37d404c85f3008a1c0a21bcdc31baa10da381c1a9052e09a20f3c55503cd0c76386831c8b172a845548433007a015459445238c1615a4291858b052d147601180210cd5075e0eb81dd1821068e00c801b0cd502663cf8a511bea28f42f9809902aa271c38181a70346288a04cc45b0132147426481a7052d1dae3cf87f10d4a17e46fa807b0fde340c4c8898f170a1dac4864ac58d6a11f43038136956b103c38683f48fdf0a5c1d982810fdd0c5e4a18316821b362408687b894b70d7421e8b0493c71fcc4f18a5a910b27944e8897f12fa2e140ef888516c52abe046887a951f2aa401e843f052a0cd45858cd0915f15ec0ad81ae8fcf1b843f346b98d7222bc5764a8d970a120a543c57b0aae2b62040c28701011a3e1438d5a84b7096c3474a7783b20ef253ac5df1c2529ce65c885894df1e7c5564a059a022812536c1b91b1529ae0288a7c94d31e6c2534a6588d2257c523434f9b160d3a28ac2e50c66145212cc25914d129766cc875894972f7c0c0434f9a023424525834e86af31ac1ab868e87eb37041fa48ab88fe2ff43a445c39156170a502cd8b14091c966c5825a8ba317e423f85d087eb1c941fa4a4b99da36224f0ca0113c2274a51ac2d9118d28ce5058bac86a32aa414a863f06a128b655685f909221742515c3bd0a99106658b887c87bf140c23f81330bf613ca079c09101ee03ca08cc11902820f7a02fc4191551016602c805f0ab5288650e8579139d081e6ab8c9b197e19aa05fc0bf040d223e4478aa694371c7c6c5871f1a5628266808a059a121a3a3f4ce970e5e230c71583ed102a38fc3f449f99aae246c63449f79152158a4f9c2b709c5279e22d8a46860b15e418249c388d2116c615499d8dde387c7134997954e19124c6c43d06b20f8a4b3c01d0aa524762ac860a9177282c6df485d88d2255c65748359afa077c2348cae80f711fc2f9406d80f601b2417ccc3198a238c55a81c8883711a420d892c8dd3370437447d18bba172237fc6a5105d0f7e1ec8b1907bd16de34a8c0f15a5145e1ae84870b6e145a004ca0914e60022264c45b0fa1081e28182070dfe1322342cdc30d0910061b384008f7f22e445a85c6815b0d7c63340ab815a02ac0c747818c6624b23bec57b188519ae6388b108ae32aa413483990ae116961a38a1b193d15c6219885c85bb0a5416e89f889170ad4302846518dd115e65887be88471e5c6c443f5881e1e04339437188be2cd2029c09700a60ecc2b8436d813a010a1a8c2650916039a181caa90aae0252171caa9066e0d42163caa915ba0c0a04acaa9066e0a441814087976e355a040c83504cd01e615a847d07ea01e431a866b08ca169203cc66b00f21184043808108ae015404a847d0af20ad42f685ff1216040407883f1009a18841638bfb1541021e03c809508ae0ad430283e306da11f402a84230af20dc412b40798efa22a4553808700f20b8c47c887f97b62a8a171c77d1152021c553807905c61b843718cba85c722a44964087954e256c590407995421df44548087012a15e423e85ff056a119407b88bb06ce36b453b80791546239c17181cd10fe2aa4489c29905e91df65538605056a15e423e85ff012a19ac23285e301021df45568079166622e4088894115462b2c67148bb88ca22ea3bec77d117701342ad466b954e200c36f838387722a8a043c095003211f430282b504de10f44898be708fa181415a826f091202542bc85ff060a006421e82b508ca19ac45d835f0706255c55682650f8a021c554491388ca178a483c9c9138614fa474c2a5124d236e34a86468edf03e43b747358db6359a1a3c347199a1cd457a859c9187382474b8ac4913f183c0b8468f99da))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5c2358b5680e300d4550855f02b600543cf88b51996114423e8607153e0b6c5e6898f159617cc0a18b85128218f4391404b84d20aac1f04015954a00d45568015009607b40228035155a124420f842100e1012e01a8aad0922005455481ed154a012c426808f0fe21b7c391404b86de22e46784015954a2ab4550803504ba027400a88750d3204d442081db077a0d9c1414015955a17e401a857b154a03a44058aa1013a097409d8aa90e4204d407a8a2d006a04ec390809d04ba04d407a85f90af6176400a8173009603cc1f781ae802b027412e85f9027607cc01a8841056200543ae876f175103a6552809d04ba2ab4550803501d221d434c8135108216ec0ed83bd050503a655680350c66186c3138aa5013a0974047813b092217e42bd87f115422aa434c813503e61b6c0ed8b550402285c37c86d50ede06141018cb705560d0462a40bf9b722a0205ac4231945023e01a8aa1155a12440478875154a157c05a8035011e2ab45508875154a02744c088410b760b6414140b5878a0b643f785d2811f265c552808f155200d45508449155a17e42bd880b013a097409d849102b6195c612805501ea28b42f384210bb208040c281b7133e22bc3648c550d4a044a047caa9154a00d40ad8aad184a2a8448e8633092217e40f6825d013a0ae437086e301ea2cfc047846914c2285c37d8aa9105627940748649133214145c3408f806a056c550891d154a2ab455480bf03da0974319809d05721dbc6988e1f0db237346958db7193e0af43128c33050a18bc3fd84e1101e2ac461185f50dca368464888071026391c74380cb103e1b8c37085590a1e186c31384910bf206e47708b3f141211a46e08a1712661e6c0478bcf057617e42ee87c101be02d41cf877a857738247098e271c762f045f48e97175e1c1c41c819f04e604a41f7819081eb0dd445c80f4857324f42fc8bbd053a2cfa106c45303ff2b3c43841f78aba110a0f6c63307d503a655480e883cf2ab41ae8580837f11a416641b1918e0eb20d4c8931066222a087c10f118d054e0ff8398806b2a9401a80bf8892265a047ce1f011d024e7198e351a5e328c48a8868811f215c715872f0ce61d6203dc021003e00643c38aa080cf19445618522808b0dbc1f54035806a01145548472808b2a840228067155a2a9409d80350fe201ec23b872080f7019c556847f154a17f403d8aa102a600d43f883eb04ba0274049876f026a260456f86db03b616b465b80bf0daa0ecc37c8d69011d011601a8067155a054c50587850fe22a942fe8565076e131c1f284850b0e28cc36d879d130e191c2cf869504da01141b78055086610742e58af31492298c4af86d710121ffc34f842f0f6a1d4c48f8be10f8e2282022c5fd07d6077c234809d026a2cbc6e281f706ce0114037883504d1054e01a8067155a054c01a8067155a2a942fe81a907d6218c6e441a9984612545528067155a11fc67682bb0f2a382409d85fd00f62a8419580350fe234ac7708eb71c3e0c4412e809d0b9a21647238afb1b4204d43888adf0db6076c5aa820d0ede08046998cb70b4e1b540f386f91c6a06a47198a7f07760f6a0d4c2871156234c49a415394161fc42b284c7090a1e74446859f026a09b41b3412d9a02373470f8a051b1237041f98dd50eb238ac42b4099893204b2049cd13130100d604c850d006a2aa404c852f1542054c0338aad154a123c2fe825d013a0e840d8864f00ca116c59c8025024e03bc1f486290352024a0d8c153006a2aa45508067155a2a941d0809d04ba0264519848f0402053a0d4c5611659053e0ef86e3142d02666e6803515521b646958db7193e0af41a3862f00ce2ab40a9835d154a3b843678afb0db60d846d08dc1192237546cc86cd1c3e2aa436c8dcd1a5636dc64f82bd0c4a0d1c31787fb09c2203c403847f0a1e2a841ae8eb70132391c3f48e87110a053a0bec9210589054e01a8aa9037e282c0d48a3302a61b7c4af8d6f03da22dc136869f0c75054e5548a0b1542019c556836f154a17f4267806504ba02745c1845b0d4a012c0778185111603ec44d81b1155a2ce42fe8a2508b60dbc23f850302a63694274817d0ba6289c30e41bf80ce2ab455281a91542191404cc47f0c9e17f4032825d013a116c0a9809901dd06a67048dcd006a2aa436c8d2b1b6e327c15e862507d630cc142862f0ff61384407855515422ac461185f50dca3684648840f103e127c7238aa90db236dc03381b91b9a3b8428781a91b3237546e08a0883533adc4618e8712f103d61008c2a806b2a840df84b300ce2ab45528a33007a01541b78a0b0ace17f404e8b8308b600d408e80f50db6231c15c895f03521b7c32f868e8573132415c812712521062259c1bf093f2a9404e825d00ce2ab42478c7d03b608040ef8baf124d080623484fb00962bf20dfc067155a2a9409d848f037e19a462241bf8c8a019c556849f154a04ec60e85ad037e159c0338aad08fe0a542688aa5091e17f403d825d096604ec4cd80b4837f2a9409d8067155a307464f82bd0bfa01ec12e8ced057630cc1428afb142a0d8469584c50e5a38242aa82090db602740f98d011c8e143c6e68ee11d6e2a8440f87dd0ba206fc552809d04ba019c55685fd00f63b843f687f30f9a08040ef8d33008a13ea0dfc7230dc21b8c3b78d33196e) (q (ReplayFast.packedGroup 6 0x23d20d3cdcd02e70c741aa416d9d5e1f6409a838d14a5056e5e180c714fe1f5c3ec4159892a16920aac67b15f504ee13280ad19b504d62018532825f0b7455440e381c62ab205ac8690169038e460853a819f2ab44608985064502e61e182c0816306ec6354073915206aa038ceb70d0101b61a08eaf0d0d0146680881109b225da024c6dd125900de49f87f70425005600a8037072a256c36f8049115201b402480370dbe01441f5406d955a338c2df849b154a335c55f8aa90c0e155c48c81b517120adc61489c90d3e0cfa028c48700a2005201bc06d154a097401b8049002a22a44218a0b1a3211e40798aa91282159c039804900da005468c8aa910ea00dc1658baf154a097423b84870fe202c43cd86f900e21b02058c01504ba11dc6be8001118e027463e407382b600f43058b97070e19543418abb19a101b60248aa5002a00dc23b8515117602e2035c7070ac500de552806b009200dc09d825d0af600544548df50596346423c87e70dc62aa44a08c29007a1b242fd80730c6901ae0368049154a00dc09d825d0af600544548df500d6033c31980b0819f2ab46718abf14a218243b489c90652033c15b80f280db01242bd8015115237d403682cb0fce1b8c6148aa502761b242fd8459026e140c1d983d3059901b63f88015115237d4024806b0ab22a943918b550dc230a42478633026a21bc1e2406b8db61e7c5568aa50c6617ec426816d0e9501460ad8483150e2aa2024c04907d62a9400a804905362aa42b38433007a01ac23b80550dda092c53582d700a2231c2478265011a15c409786df07721a541d8406b802a012414d8aa9007a159c5528433115237d409d806d01c61b6c3cf8aad0bf6015403585cb1b3e1bb443d84bd095e063c2f884f702b2069c0db40e380da2a9400a804905362aa42b382ff0b1501b6552813b002a22a46fa804905362aa401e85670dbe01b436d879f155a01542fd8b7f0b96038c25783d50be101b6024806c81c71b7c0f883b88093012407b80151152038c02480f7154a024412e8ad10812044409d860509fd038e16584790fce1b8c4a08c2902222a9412e813b0bf613fa024c015115201245568ce319ae2f344c78aa501c608041b88d7c81c7005402488a919c62ab44c78bcd170a1e7c4ab89371282038c07c8b450e45038e00a804919c62ab44c788a9179a2e144ab82cb09362afc3038cd7154a04ec31a84f70be2287415b888701731a942674049802a0124552844911761a9426782cb0fce02e2029c2371519012600a88a91bea2a9412e813b0bf6038c2c481730cfe0bf40c0805302aa0122071c015154a255c4548df501c50a5e2b3889e81c70974071876f04d20f7c14b82b707a6287417b8dc488ef2ab43cf864c88d7007c45e44518fce307c152444386820b0221cc95707ca077a0dfce27186235da0dcc1b9037d108e287840287e73a2c1f944199b9a203c38686f2807f1b9c71e803e871b38ec1c64403971e211a1f9cb8f1d410fbe7168e4087d338ac40b43e19c563902005c00b0ff50f6e76f87de87873b7c3f143b79dc21f7a1cfcee10fc90d0677087e2847f24b411f892e86632b9432c43298aa62b12079cc0b01e5065658281948623200c2db42ed801a2cf2175ca69154d0af648183c2851f1244147406d80da2a9a0d2c5591035067e0d2819e83ef186c0fb42bb8c06202a15cc639154906ee1578614834306840dd42af868e17d2079cb3b01e611a417b4201955a00544568015157e37d43038200849700541ca84390b3e131a058c5fb08fe2e1c32b82ed05d61404058416d86f617ec23f8b8702da12a412542858fe627a4109400992c62014004424b89622a54440886e8403162452541ed98f223320dfc331199901b63f8840280d701b425f811100d625a20dbc3d50562231c34c407389fe12fc03941b38aaa20520d7c24109390196352806482e7125c15740bb817603ba058ca7d016100de0ad825d006d050e36f8c0a826b2a9409d8a1e82271b8c45f824a80e304f443a8271154a17e460e83670ede027446386d503e60b641458c57196d019650989fc806b2ab41b287d0802b00d423e8035154a01c400a8aa10226019409d857b0c0a04dc14b83b3116a0ca45c482b7011e241c166876b1aa9044e00a8bf100e102c623e815b0276231c54280b7155e267a038c0350ab200543cf8aa100e21b7c4af85bf155206d445a891902261c8a038c065154a00d42bd847d052e18142f98aa1013a13240588aa900e2005445a8065154a00d4302847d170e056c09d8aa100fe151c6718bcd131e2b2c3888b85184236d425a8cde80e300d40ad8aa10ab200f40d9887500ca2a94302847d0be6050c12e813b133615ec14b8493101601c43f788c7150a123c56784530ae902c60328aa50c0a00d423e85f3154215ec14b809d0992056c2ac8143002a06fc3e2406580ca00543cf89ff003a2d5a032c0350ab200543cf8aa100ca2aa405883eb08660b6c0b940b180ca005452880351542056c48e8aa5026a18143cf825d013a22d42648cd712ce123c05841738226100a09ac47d0c0a0aac280877c80cb00d4550815b123a00542df8064822700d40ad8245129d03d600587fb01d333b418640b1955221d41b3815b123a24b42348b3e80cb2a9455080150f3e27fc45a893d01620074032892e811f) (ReplayFast.packedGroup 6 0x239c04b80ba8ba31a8c62745cb8c2631d4589896118f507b650988c1129217940f645bb938a0a9443044f9955a1e7c586882717ad0ca6281892282fb1a943518a3a818f031c61e8bc2818f2f0c0638e331c6a34bc3ec891502f90c2e2868e348523159c45a8df5007a1e7c30680750e6618d407e80fb09f216142b98297159e2f345eb898f1b5e2e14185890d05220ca41d945b985220aac40c45b780ea1c4a2d3cb8511f2077a2d2c47f08ca1b2c3258635027a0b32207c5fb08fe2eac42f857481a704cc5b284f301a60622194c1270a06368c0c441c99922382470f8cb10392281419f8c311502124c082832887c31e8463c83ab07cd07460df81d10209072670f81551b423244207849303920ca60658bcf0b3d072670f89b907c229fc6978e2703920ca22cfce970a1e02e20c2c09d0309020e14a855f01060eac2a0c6eb077911564798e1e83bb0a6410e41d39306115205fc1dd03a618640eb8e091372042c70f8d770a8202fa076c09d01da06145674591857209922c7c5fd013a0bc46e586fe80931b7c3f5895b0f360124577458b96a62ebc56b458794a6110e25784c908850f0e1da89d512820f0a117c2fb0522275202ec5dd00ba08bc5e445238d7a148a17bc47105ee15a417144c79d2e143c2c4448d891a161a222c6a90e662504222419b9aee075c0cd42059c8e203c10284c6891b074424644c7892626e426343d389c60f4c44545899c8e06cc08584c6857f0afc2c4403981f200e22c4ce470e5a342c0658831076e0b041a08071195a2f3c4dc83f508e636e22c3ce870a1e0cf670f8e091c8e08145408493098e041670f8e0913720f84082871682bf0474647403980720cf40af44b585b212d22c0c7d906820e3c24f84c880af18d423e870f00ae13d22bdc9ed08fe269c2bd89d2891b38241fa81bf0926131a0dfce0907ea2a0470489b907c206fc30c435599621f0c651848d1c4e0fbc5e784e11786031c53f8d2f06aa1f622bdca1d0aeb2eac0c0456581f203dc26d45558b2e198a19bc15919621ee419b425b9962155412d45618dc21b8c152455d9866115c6588d95066f0cdc56089aa8aab2ac43e14541927a27da166c233059a15ba26ccd7709b2123229dc10b133a0fba299caad116a333a297c9a909e90d5e6e68357150202d21a7c80f0de614740eb8797069d148e2fe83af11bd14161df830689630d0428284b088d73734487846a86ab07241aa451b93f60fe46988c94816b06ec6bb851d03ae02d228ccced1a0226946e68aa5154619f4540851883e336840f845199aee2edc5dd81d7095a066e0dd8d770336328a0adce090376389c0ad41b599da06d4551444192ba077a036c38d00d90f0e1d784410a9907c610483c303e111063df88dc836b2f0c0da8440801719ec00544b3896619ea0adce0902b510464ac8410891f255c4ec446b9b9a11ac247870d150106e66e68d850371131620183f309891456676810c891b1a1453a42cf891a0dcc1674329865235da289c3eb187a125a286cdcd1c120e4c2ed8e3314fe27e43ec45058a1e3ab205cccad080602e2280c1bb1c4d110670f8bc3018e38cc71a8d2f0fb22454434817283ab38240dd8e2707c22f3c270815b888207540ad44e187e6108c1db84e10581139659581bb9b9a06ea1edcdcb0eed02e61ed8071017111067048bc30882056e6e6815a89c30d04287807087ab081c1ea8d5689b314740eb892089a317fc1b344cf800634c20dcca5d0e1a06e2036ca5300d9132675684b0898f032c5e78cad080613162578071088512d61b9828280db3ab403644b388ae0f74539439f9d620e7a258ceb10d0d12be757839e89533abc2c740719d5e01c224fce8d1d351266745881c876f3adc1db43db9d6e0f6a1f4c80707d1125e3ab83e8892715541f4448f900e204a235c75710251066403881487d71d5c40a42af855e1b920dcc5df0eb102c60dc80b0860f2bb41f54113975e044a176c307194101460288aa480330064235401380260bb201bc9eb006d0b5e16b8aa8837306e43dd438187021062242cda1098a106221ec6a5087911de5228a67148511664a5875a887b17e43fc8883087a11945c08886889337744c6444594c2346a0a0c14108dd10de6618cc511c6196a214cbb3138110262228aac840f37340b18207034d0fae2dc88de821b34045528d3304d2043465143e38efe1e0c38e41b983720562100c20102c50f561088dba87a71a9453243c58ffa2ae21e1cc9b18d50ec627484e50eb90e562ac84c303150d1e70f83ed1371040e2c88101049a040c0774005800a28fc2a042f3949a1c02083cc3305e6041a19fc40f07ea14740eb8bb91409035624a83470c5e0abc3728da107ea103c10080d4866f0abc6844329940a2a0218ec6ad0639096e651893102c502c612d871f1262327c058432394c6133218eca5f11c10bf6352888a8347113c17e41059c4e068c6bb41039d4e3aa4289851b0a32040c08243079552155c1698291066e0c1a17fcae707c50bf6214842685ef0c9c19080ea85bb20143fe86d2820b041455b42cd8d2a1bfa12ec6a50cc9092e4ef8a0313a506d653f81b4833714740cd4213844a09aa100c51d03ae2ee20f8cdcd1b42324455a840f18d630dc1fc41bb886e384a0dbc705059106d669781c8820f041c57441359d5e04d20d5ca1312f6))) (q (q (ReplayFast.packedGroup 6 0x5643cf847d14a218146e68e97003238246dc8aa91a5601fc3668ced1866365457d8ab11b4212140588c9115020824289813705b6391c065883102ee03b464f8e1f15520b6416f88c70fa6176454582db1c8e36e45538015196236546958ced18662ac40588a810a1e157c01e8e97003238242a58537184a28ac19482bb00fa022c3358ae51aee1bdc71381bd07de0e4c5e18cad14a63ab426484a9058202a41c787d91aae2ba4083843708a6012a076caa7116a1e7c23e807f0d9a027416c82df118e0b6c30287f102ba026c34a880517661abc1de81170d7e11a423387cb040624d40a880ec82ef2a9c3cf8aa9026e22d416d8dd312ae128460f87e7127e0a9404d8b750a7e12e412488fd09c505d603a87330c1a05ba09bcaa7155222d43cf86cd0abe00f4302828302ea02f4554813705062a9c00a88b50f3e11f4366809d0abe284c01e8a510c0a006437086e302ee2a9c45a879f09aa026c52887f102ba20142b08dd30a7e2dd44d7875504a2199a0bbc2a516ea05dc4a08447159a265408e88c5030601fc2af81db0b6a231c4a58d3d03de183c01780410ada15dc0808ae68307045c25389a1048a060c19485390165060e08e8aa7002a28e41da86a5060e08ec112861682ef2a9c3cf847d155201fc366855f007a181439b830102ee2a9c141809d00fe157c01e879f03b616d4463894b1a7a183c01783b302e22c0c08884bf0ec21a5427341778fa62a2c2ec8157094e2c0c5a580f702dd05d65ab80d707722c5c39b830102ae27540b488c6822f027434a811716a105be116805682af027434a8b51176604cc25f83b316da09a209bcaa70f3e22d455480bd0032157c01e8a5112ae04dc4ab807f1552157c5538a13116a11f401e80190dc21b8c087896b0e6e0c040848299076620dc6bc85bb0c1e0efc13585b50a4504de06b8b1706021b4457283071af2133c1df410f928210cc2504109954e1b8c37089571552157c01e88b514a225ac1808111053235e457285bb0a0902f655388b5017a150a06bc941086624ba05ecaa90abe00f4553879f116a11f45288605003201fc3668a13035625ec4f18a9d13b627740b3809d09aa374c05e82d905be152c29b88c705761f4c06b824516820424428850b0dc2043c4e5813d09ee04dc34e817502de27541268b9281af2a9c3cf809b094e20143578ab9077a094435f40bd954e1e7c04d897b1426276c45a8a51153a2aa423e807f0032059c26a8dd313ba278c0d5855f007a181405e824501ae091455388050f9a2ae461d824f0305035e428850b0dc2043c5c289c513961bec09e80d703b612d469e894b072a055a06bcaa7002a1e7c1228aa9116a11f403f803d14a2181400c87d30d3a07e4130824d02ee035c554855f007a14e42b680b317261cdc1e140d789ee13bc09b80d7056e0ed41d989a10e8e18f44a0821a817b2a9c55488b50f3e11f4366809d0136157c01e8a510c0a006463984a70dc21b8c34a8805157209ec1278251060e2b9447380bd0abe00f445a8a51060e2b945538c730dc611f403f85b50cce15ac4e6800116c2231c69e822d12dd02f65d98b51015e04f459f89cb101a02f408741838da22b941834167954e25ec50989db13ba1e7c04d89e3116a29442928477194a2bac0cc410f904a20fc3a184450d860fdc0874109954e1a543e68bb316a2106c084410f856e034c1d9408386160e4a02ec695013a17c42c84019955210fc553803d02ce00644938997093625cc4c28baf0ace2ab414a833519a2177464e8c150b92051c212843903be11a404e85fd1952371c020810f159100660418aad02ce2aa41d081831552157c21f8aa701b2006402e8295090e17742a0418383062ab42fe8aad1552157c1d583a909be2d6c4f78a34830737a4689853d155a0b2c0ef84690bfa17cc4ca4167955200f421f8167124e265c24d897908e215a414a8cd103062a9c4bc892709362aa43cf898f13222e1458b83e083072ab42fd8527193a13f42ee8295087e0f84466824304820d2c02d81831bed059e0418aad0742068424885fb155210fc0b382d905be0ef42988545118e04e404c8d39026e0ecc1d5811082cf2ab41d081a10c4e12442fd81f7155200f421f8b5b0e6e017c14483a7072e0ea44a584df118e00bc368811101be090407e8509026613dc0b38a4f07f611ba0d0caad09222aa42e4841f074e0ef45ad40839552157c01e843f154e1e7c302847d010622d4553879f034211f43028aa900fe0e8419a8a7710ed06860d081d3170a17d2041c643052a0cd42168cd1010637a45ac811101be379c14988d9094117d663988b5155237a41d4839d16b61d9420d809d0ec517ce1cd84de8a672a9c3cf888f0a651586553856116ad17c6553804d1145172e55385fb0fe223d44bf897d170a160c1dc8d130d5e29c21ecc949034a172a064c60505560f6406484f4839327ec4178405180504160e48211020917966dc8cb102b205546808aa5155207c455883368b3f284c554803d086610742128b3b066a0c04376830700b6229c3638268899f09d438d41059b9a32447048e1f1502082428980cb0b3e2f3c4dc84cf02090976506826d04ba2a5a2efcaa9086600f41688cd481c724f45568a51146e263c41080e311da26222edcaa9062a159c18045d78c321e346b844db98f201ec2ee84da8177) (ReplayFast.packedGroup 6 0xf404a83b3012d05465548aa70866117c2ef8b030d2a2cea085caa7002a32c46ca8ab118660542076caa908660c241804097955200f44cb810f0bb60c04045c31b0ab500e60028c77000a15e455482d3132e0ba40768aad092217ec18283911756174c46383b30c4e152426f8c250baa046c04b808b15a609a401c840e81db2aa401e8aa7132e22a4002879f14a2181423e830517560ecc076830517560ecc554839105d215e4169807f08b2231c04b8a8b01162b4c134840f04c200e2076c689179a263c5c28b1718761cca01cc24d0072071c5c940bf84822b7205ccd2b09662bec6d083f51436308c3dc40b58c661652002c019154e00546588d2b000a265c6198457096602e45538005002a25e42878cb1132e30cc259845715623a1c6e68e97003238246dc8d2b0dde308c6ca803f15f633b46d08485192202c454082090a2602d464f813702160dfc41883b705820d040388cad0726066205ccafb19da36842428aa9154e00546588e97132e30cc4bc850f013a181403a803d1b9a36e46488aad1c3e2ac423885691d0e38246958c231b2a02c454082090152144c1bf8831076e0b041a08071195a2f3c72384331672193c02a845b0d66351c180862900b620bc05c8aa7002a00dc4f080b505ba20a438b40b9993e04dc5748e27010501d655384710ad2249c24d879f116a15844c78991170a00f46398c3b162e0ee431e860d00ea1a5431a85b90766049c6a68188816b36e46e68c231a562a9c00a8997156232c46ca8c3301622a04554803d155a25e428784710ad23a1c493849b1d2e340405a87c30216131c1bf84330c9e20c41db82c1068201c465683930fb6015422d83010dda351c02d8d330c52328c6ab8bb71776024c24e807501f62b3c14b40938482061c0ff403f954e005465889971846365445486ef12f2143c61984b308ae2ac423885691d0e249c6e68e971c122aa41958db91a561e7c5288561131e26440878c9f170a262c01e82af162e0ee46d08d01108a1a5437983370bca167c33e81b319da2a0405f87c302ee0dfc26c87db0726173405c40059b9a36e46958aa7002a32c44cb8c330966115c0028afb1b42324467684850a1e2ab4554803f09aa391c70f8ab11d2e00647048c231b2a02c454082090152125c5e786011062024c64f815d1846024c64f8e970a1e00fc70f8dcd1b7234ac55380151962265c61984b308ae001457d8da1192233b424280191c122ac46ca80b104122a0424b80a9155a2aa426a8e47179e180441884b502ea157c01e85fb09220684313861b0a9214d4612832901da06ac55681bd1a62063c01784c1118e14a20d5cdbd1a0212bc0bb858105810686554855f007a2ab42fd84910b9210842f384a50bb2130412b894b16f215dc5ec415d9d0e32b425782c106821324529815b01da084457440ed9b7237345408c331c122aa40ad8ae9020e146a049ce970a1e00fc70f8dcd1b7234ac55380151962265c61984b308ae001457d8da1192233b424280191c122ac46ca80b104122a0424b80a9155a2aa426a8e47179e180441884b514261c7c3928d0101da1f0c7138093154e1fc44cb85fb11ea172c4bf897d03b62e1432381df08d2045a049ce87195a12bc16083410992294c0ad8093178500fe554800502ea2a9c00a8cb1132e30cc2598ab11426157c01e8dcd1d2e0064704832b1b7234ac37788a9184600fc64f815d055e2a046d086f3192208241f581a11552001426a8aac8343391c23c8941105a1cdc41b8bb903063a1c28780cb19da20c433884d902162f3c65684af05820d042648a53178606663ed8d0102ed060e454847912820b2c37187e714c2135c32480511afa3224382872a82eb2ab424882d905be151c2e9405192ae22a450983011af220dc1df826b0d7a0c1a01fcaa7002a32c44cb8c231b2a22a43778c330966115c1ee8a131552157c01e8005155a17ec2488dcd1d2e0064704832b1b7234ac38f87f100a2286c1a7803f1a0236845408e871922082428783eb19da362405a810b06fe20c40c18e4708f22f3c4a08cad095e0b041a084c914a62f0c3ed81750c4e186c2a38535105a1cdc19488370e3621a412081871946355c5db8bbb03fd05d655684b5007a124455385c9083e108442685e70bb20ef412b885302ea15b42bb8695048206145674183955a1244554843305b618cc21382d70c9e10842f3844f1a7a08b40d78a4e826f35dc26c851d026d05de6e68db915522a9c00a8cb11a56096c1ea40bf9502382405f810b1aee136428e8b2482bb327c55380151962308c2ce8ab102a334ac67680b0826f075c59240ed9a0202f667683568097127c221403f94262ab426b88f512fe35f45c286331a260ffa002caa9154e1e7c52888b50c0a11f40258689000a0b6c48c8bcd0a6e263c1948b851316106c1dc8695013a2cfa002c019017a012c03e8c9f14a22a9c3cf88b50d6a1a242878e871552157c01e80151962308c0748dcd1d2e38241958db91a56265c5e6898f013630cc5c28ab1055e31cc06b8b1707722dfc6d087f30e6e3404368880505321bcc648800515ca03546768a81060e316c3e1825b0a261154127893909b235243c78e2707de14341bf8cad026a294c01f860d1a6502a65408e1f03a101f65288aa7116a1e7c2b08688809702f42878e87154e00546588c2301d2)) (q (ReplayFast.packedGroup 6 0x137c2a4861b0baa0b1c14c84bd08962de412282ea805702d44cb8aa909aa391c2fe85571c3e001400c803d019e33b40818c9f017e322c26f85470a92018c5ae802b11662a9c00a8cb1132e30cc23d8dcd1b7234ac259845715f6368464884851562283470480d9124a2e146118e870e161c1c058803901aa08540df84930c322f3c1bf81a080570ee40ef829d0d2a2d4442e8a47149202ac134802b097a3202031c0b50bfa001455484d5019e02fc64585490a8e137c081803d0aae018c00c8e09154e00544cb8c3308ae32c425980b5000a2aa426a80cf19da2bec69584851c3e2ac46dc8dcd1b4232440818c9f18460354249847b016202a47238bcf0c0200e42fe80bf09be1754645861b0c4e152401e8557175e0364743806f0f36067c61f80e5037a2f1468081ab04b6355a037caa7000a03645d780b50bfa265c55484d5019e02fc64585490a8e040c243803d0aae02745068b85107a1d0c14c896b0d7605944888acd00b621cc42e8a3904d21a54352806f1381018e1dc81df16fe24bc34a8b5108d2217425e882d1492018c0c840bf82062a9c00a80b5000a2aa426a80cf0032391c2fe809d1c3e283436d81d903b6026c09688b316ba22dc05f812d116600647048aa7002a265c6198457196212cc05a8005155213540678ced15f634ac2428e1f1b42040c1b08209092636e46e680a91c8e2f3c3008ab11846327c5408137141a03644928b851d0e1c2c38382150c32068205fc4410772077c6898735053a254c06887f309f60f5c4dd86a5056e222c0a380bf1d0e14440bc8266828f38d403382dd122a246c384896c825b2aa408184d5007a17f42ab81890a92064c0c485ad0c36189c2a480051552155c05a85fd154e00546588019132e2ac4619845709aa121c01e80cf03b2076c1de812d1d0e38242598ced15f634ac2428e1f1b42040c1b08209092636e46e680a91c8e2f3c30086db1846327c5408137141a2ebc0d78aa903b2076c1de85fd013a000441e8743118e0a64017803312d61aec5718c170d4a2b340a3816b167e09a40ca824d07e106be5c2819f187e06f40d0419383be035c6da885d0325068668081770355062655481d903b60ef40818005016a13540678487007a155c2e48189090e001405a8aa71552135406785c90bb207640ed83bd0db6040c3708baf02b62e140cf81d903b60ef401e84870bfa155c04e8aa7002a0a0c463894b04ae00bc12e8c3f01ca028c2bb83b10ada1a546a68ae683132dfc6da828b097a252c5bc415b890e000441e87431686095a096caa7141a25cc06c8b7f1b6a12942618798820700145538015155213542fe8557013a28343f8832f01e6040c4598287170a1a8434688db0e9e0f6a081c0b50bfa0014553899715521354067855701e6322c2a387f1013a062455380b5002a265c55484d51ba617f400280cf0aae32c400c8ab11866115c24380f31916186c31385471c1212cc6768afb1a56121470f8db91a0226940f8849310f23a1c38f8dcd1b4232446118d95025a0dfc7238bcf01621f0c01b832f013a28345d78b85192620f43a1829912d61aec21d8911159a016c081895d10ba0f5c20186751946056c1f984af05820d042648a53112218440fc806f04d106260ef88db194e2ed4497846910ba291c52480af05f220b2079caa7065e1fc44cb8a0d15521b6c0ec81db012e344c04d84a716aa0ef40198baf170a1a5440282870d4a14fc649883d0e8603cc6e9875514be222c14c897117c21aea067c5fd154e265c04e8a0d0f3e22d44c2853316ea007404d8dd3125a14fc3f9852b077211a4124869507ae291c15b82fc817f38246dc8aa715520cac6958015132e30cc22b8cb102aa36843798d0b0196327c23d8dcd19220cfc4dc8bcf08063404558836119da308c0bb825b0fb2056c1c783f30932110a05ac005019e17f400280cf038e186c3138549154e062455480b50aae0b4c1718407017e001406781c70c36189c553818905d22aa405a8557080e025c26f85d5034102fe0d784df0baa00f416988a908f2250441680bf13a9071e5538005019e101c65a81af9552062400280cf05d207640ed81cc812f1fc419780968357389c5e183f308461f641c78499073e12c416041a1954e0cbc55482d3132e0b2c089829909ba1aec04e8b2d062a0c6c078402d82d200b20c4c005019e121c5538407155222ec352877303120b642a388c88313001445d86a515522a9c45489570ee600f41c3848f019e121c2ab8411080e00640c488c90c661e0423c8dd303332504610882d053222942e1811319121c1c04d8a5f00a106264548aa905160b5c6ba40979a2635a44634033806605a4398409588ca027434a8bb316a20bc452480af16ed022e2fe8aa7111a171c2c6885303b2076c5c285f113e900e623d80b1150204da002caa7000a265c63b88a900722ab46fa867f01160c8419283270552353a045caa90ace00f4553899700722ab4002867f18ee22a46fa80950766025c23c8941123e0c5404540978cfe2aa42b3803d012a0ecc219859508be177c327862901da247c2ad810106720c3c29740399552001404b82d100722a9c0ae8c7682a32a9c55489970f3e29444548689131e2f3435a86051bea2eac2b3803d012a0ecc0a885a682bb11444934097954e2aa40028c771152159c3028df51756) (ReplayFast.packedGroup 6 0x1bcc6e68c91005622e4024816b0012387c249803d0abe1cdc4ea8ced007214ec7138d0104b6020c300817712d60a641808b191c8e0064248805101b21b8c5d78e870f6206ac6128c8914fe0d9c01d802f0b620a5a028c3b91b6a055a004caa71ba62aa42af803d059611e4004848f03320e1a00ccaa7000a22e4554803d111e00741228b4101ae0062024c00515520124025c2df0a9630941b3404980a200141b98375129601242488037006600141b78e471c1236e4553832b1a56327c00a8997156230cc65884b318460abc6d086f31b9a32440158e1f0926207c2fd8e9719da02c401c80a91c4e2f3c3008c2506ce143c0178d011062040c0bb81b50fb236f41c7804a80a3001445c8aa900a210cc6bd4051954e00544cb8005006e38246dc8aa9065634ac0198c9f156230cc65884b318460abc6d086f31b9a324401586ef036601242af803d14261cdc1808837114e2ee40328aa90abe00f41808737154e00544cb8005006e00cc5098a610306014463f841704ea275402d83b3048a09a4088855b16762b9435286950c8101967438ced007214ec096837f00ca2efc1e483cd00b60f7c1d982690ab603bc13986a50d2a084a032cc9f132e30cc6118d2b1c12389c680806c80932a9c4cb80050bf6124401b88b900662aa42af803d0f3e16f41b98a510b66171404d8049154e1e7c554855f007a043c0b387370c1e1c6c1d98109162d01261ba836f013a252c69e8dd301460a6401d8941159a2b2c49a88e5023214fc584895d049e2bdc30783b3078603bc14f4045926a239412785e08077265c554855f007a1cdc18089d502ae302201bc35d000900ce019807d155900ce5538015006e00141b7803b10f23a1c0b287f10a6638240228c3308ae37346dc8aa9065632c42598afb18462ac43dc834f1c3e34ac680855d03e2124c6d0871f140a02a47238bcf0c02121c1b983751296157c5098c25077a0d9c019802f0d4a19b402485ab0c36189c3078297019e2dcc1fc8021035614546ab4049955200141b78aa700760dd458c8373129630941de836700661a943f884870abe153407984eb194e2d445d789bf0ea214fa01dc1651c122a9c00a8005006e011461984571b9a36e4554832b196212cc1b78afb18462ac43dc834f1c3e34ac680855d03e2124c6d0871f140a02a47238bcf0c022c64243837306ea252c5098e970b96309428788311d0e0ef41b38cad005e040c01d8aa7000a02741b9837512961fc4554855f0f3e129c2de85b30b8a1a542a6856b052e07ec0c2856d0aee01da01dc147178602f47134037954e1fc400288b1006e01241b784f8806f00144588aa7011e00144588aa70fe22aa42af803d002a05ac1658479128200dc45d832f175e0e1c35281131afa14fc3b9829911ae235400087510eaa231c668803b0bfa027432e8727069232dc3ea8a8903e900de0b58aa714260b2c37186e11096001445884791282121c554855f007a00dc2d585470c36189c307873706021c6c1d98241030e21c40a6834d00ca156a01bc16b154e0054509816505961b8c370884b1d0e391c7048db915520cac6958cb1186612cc22b8afb1b421bcc3778dcd1922308c6ca833f0366032c74b850f1062001445884791272021c01b8aa70f3e29442b0809b1486324c25c40878e3e2ac4680855d1282121c2af803d017a33b429d8bcf195a051c5e187db06ea0dcc1e6894b07be242c6128367077a28ac01787370e3615dc0868243010e024a047caad011d05ae1b7800482cb0014554843f11722a9c1ae835b06be2ab42a183510f3e158447b41479d2e143c2c3406d9d2e143c656883119da12bc10382c10fb201b209fcced04b5017e1748aa90abe00f4169836b087e0da45ad83a300be252c1c2837d06720cec6fe81210c5504de553879f00ba129a096cbcf06de391a081ce331a620eec13740d589b2066c4988d8881a335dc1008a74817b2a946808db90179033e6dc8aa7002a30cc22b8c231a5632c46ca8518817f09644d840b5831a36a2002c005154902ae6768dcd1a56308c01c402b9a56308c06a4019816616da002caa7000a34ec0158997000a006404e85fd08ca02ac002802b00de0062055c11d01562a9c1f240ab877217c404aca2f0129022e55383b90d2a28343f88723012e1e746e589d314221ddc3a682a080df2a9c4cb84650bfa02745068aa907ca10e41dc82d10d2a17c445182cf05ee15bc35288c70ae204fc2144019954e00ac4cb800507ca0ee434a808b1a562a9c00a8005005628344cb83e508e2249c4c380631b9a36e46198457196205546d08c910032382464f847b067e2aa401e832b0de60ee440287fd0d2a34044bc8e870cf22ac457c83611a2633b454087f3184604dc0bb851304b61f6c1f7837f00de387c3ec808303aa1384723838d08662e0c02a8651123e22841e9408b813a17f45a8806f176602bc4de81df08d213b41eb406f917610e435289e680c70ee434a8aa70fe2160c68986a10d1a1d3404e85fd07b500ae0028aa71a762aa42ab80b5154e265c0028a0d0bfa121c01582d3059e2d9c17182b700c602d4553899700562d9c15b8aa90aae0b4c17184870bfa001450687f1065e14cc016808b145e189c30d809509be0ee42c785d5175e112c12682991831018e01e82e9145e02541dc858f003a2ebc130824d1192)))) (q (q (q (ReplayFast.packedGroup 6 0x20b418d8315148d00ee1dc8baf007601240898b8505320004051837506ce095c2d5822280932834553879b0e161c1c0cf844d094e1de43d687af03c6141201dc5110af900ce1748379118e00ca015c2e906d60da40fb8631118e017c2bf802a805b2a9c00a899700160024002803b154e002c00489970fe2223c00282e9012e00cc1e7802c807703141dc8ce907a20f3c34a85f1148e1a940454033890e2aa41698567007a2c6c1bd83790c9e31fc3b685eb0a9e15fc59680ec805b2a9c0058aa910f200243f88005005a025c2ab848705a60cbc01d8aa70016025c00288b9154e00540058033001100ee01d811305321aec1cc8c171a3e16ac2ea85d903f2054c13082288077001445c8009125e250417683670256329a019caa7065e09cc0488311077208e45d783531709002e552800b001201e4552400b8066002c5568aa9007500ce553800b155a2aa40048aa500920024553800b000a2ab445a8aa90aae0b4c171879f08fa00f45eb8abf179a263c3038b85175630ec1dc8b1707662fe436882ed0d2a00cc09c84fe80930544168815c80172a944cb8005117200242fd867f08fe018c032809d08ca01a400480490cfe0194553801502d6265c2328b351a62387c028806319622a3c6118d951c12143c7438c3308ae002c2598e971a562bec50d8da1057d01a602583b30ab6013419984d080cb0144031816b154e005400288b9001201245478c231c12143c7438aa9007a32c44cb8c3309662ac47238e970de20cac6dc8d2b0dde01a40048049151e1bbc0288063154e0054658816b132e001445c8c231b2a38242878e87155200f461984b308ae2ac47238e970de20cac6dc8d2b15f602e450d8da10dd21bcc0324069993e0abc6d086f302161ba41fa80658832032c41883b7142611e41608341128201c46568bcf13720f2459a85a5064a0c6448f405180c605ac5538005117200240248a8f08fe2aa42b3867f007a17ec4cb879f06e616cc5288051154e018c0b5815c80a3022404e82b508ca017409b8b3510a609140b8804b076a0144148406380f20022024c04912f101466ce8bee809706b40644049800a00242bc849105d2134201fcc9f154e0054695813e8067046c03486a680570ba455482d306d60da40fb8d3d118e189c02f4009801200cc556867900562a940198aad00122aa401d8033155a002401f8aa908662a9c0198005155a22d42a180151426159c004803d066a0a540978363124e252420a8cd1024a168c355861100b6037a01dc09d0c0a01d2015caa700662ab445a85431552284c2b380091c8e273c4a4815d184626444c78b8518e600ac5538015196200cc55688b5179a2f5c4c785c11b2a05642a18e87156200246e6832b1b7234ac68081550aba368433e86f3020900ce0198aa4806f34046e689a50cfa2a0406a4033954e0054611815900662ac40048a131b9a0014554832b1b7232c46958d0102aa3684379816b1c8e10e445c899707ca273c4bc84710cf2387c619855d1b2a0ee4497823f130e3a1c1ae867d0ffa201412a89bb00c6382454083f50152327c2498bcf06fe034426281d51c4e058c5e186510f1d00ce5528aa7002a32c44cb800518463654619800912f22ac45548dcd065636e469585fb006e00cc01b8e0900122a9c00a89790a1e32c44cb8c231b2a3a1c6198e97007e1bbc0b58aa7002a115c55880091b9a2aa41958db9196234ac6808155066e368433e81f10de62a042c484d919da1f0a019c36f013a01d47238e1f0a1e115c7438e97196234040aa83371b4219f4379848c80130024552402b848a2aa401e80051bd2213c1c4856480132a9c0048aad116a335c5538009155a22d45e68bd7131e2e1401d8e091b722a9c554832b1a5600cc64f8ab100122ab400a8005116a2f5c6118cb101d22f344c785c118660abc6d086f31b9a32440ac802b0092387c249859d0f3e150c2878e971d0e035c58b8d010aba19f454080a901a20dfc713804b1c8e2f3c6568135036a294a025caa90abe00f4548871513a901265538015196236e46e68d2b0066327c5588009155a22d401d8bd7184603a45e6898f0b8230cc1578da1192238240158aa906561bcc5ed860714a2150c2878e971d0e157c01e810f0dde35f40d98d0115220e2c16d8299060233b401c81770a761f6c1c9837f195a04d4529838d0fb22e1422a80510d8500ee5538009000a2ab445a85430f3e00cc554803d087e0cd431f81150a960d7c056835104e2047c67088f7081636d2004c005155200240254019996233b41868dcd1a56115c0558afb090a389c6d08d0b1786324401580cb14a626e44188bcf195a110a004c005001205a40b0836680132a9c0248005117200cc55483750076035c5d7806502d6391c6dc8d2b0066327c5588aa7002a265c6198cb10966001461182af1b4200dc45c8049001237346488e0900562aa401d80d701b200f42af809d159a042c0548bcf19da00e419586f31c3e124c74380cb0dc200643b9802f0d4a01b46958aa7002a32c46dc8dcd132e30cc01c832b09660abc6d086f3192200ac24980cb142603040778d010d2a05dc12e8225035620f44d0861880db02cc69881a080cb0d9c1388125170a056c3d885ab12a900ee01b8e091b722a9c554832b1a5600cc64f8ab1002a265c6198cb10966001461182af1b42) (ReplayFast.packedGroup 6 0xdc1368049193e11ec680800b0022005c0b48ced134a19f448780f50702387c704820907d21a540c2803100261564743893d092202742fe8ab1001a18cc30d86270a8e391c032802f019626e45e78c2304b6018c55380151a0234ac4018c3304b60b142fe8aa7002a28646e688031866340434a8005196234ac01082970b5a175408b8dcb086e11a410a820b02e5018e0dd81aa801b001436c8d2b154e005465888031866115c0aa8da11b9a002450c803704da012464f847b1a02002c008801702d233b44d2867d121e03d41c08e1f1c1208241f48695030a00c400680130ab23a1c49e809d057212442fe8ab1145a17a42ec8c2304b606ec29d837f00d212442fe805500c62892034ce47179e01a464f8559154e00544018c331a0232c4695856d0aee12b405a843702e606aa034c2bb1456019416281aa804300841398cbf0392069a032caa71432200c34a80051c6638d40de891b16822e3423489c3053a20e446888cf0faa08aa01bc0130012002c00880171d0e001449e8e090d2a2a9c00a809d0572387c50c86d9196203d469588031866115c0aa8da1070237346808ab1007611a422d829d19da053c72387d50f9a26943858c231b2a19f4487820907d2032c03284b51b6e02a401b832f0e0e08545e78c9f0c3206ac12d82c480cb0d9c04e85fd000a0994463846d11ce2ecc5318ae50e9208ac3e48838802700240058559000a24f4248809d0bfa1a54553807f003a004c5cf829d09f60154512803b004e018e274854c80932a9c5498baf130e160a00bc005127a1a54553809d057217f450c851112e6245c06c882b14c223c4133826d0d221a343508367007606542348abd085e20e447f88650df9004600b800b154e200c248835d0bba17f4008852707421a5404e82b9001228642ac86430aca151c2a4848100920992014c005154e0a74031889c8023002c3e08491154e002400e888f16ae09142ac8011002f00145fb80088023190c00881691b66091a008c24507421a5404e82b90bfa05ec09d400b800a2a9c4ab80091086138c44b88950b2e1a6c3b38a19100a1ff400880170016346200bc93d1152014c52f806a802700745f2401192e60c5c29680be80131a54004809d0572004463b85f106cd004600484910bf62a9c4018695000a0194009816900620614028846908ce270c00888b90a8e186c29a802f152e1a9454d82b7121617b427a8ab70c6a09043af4011954e005468088031866115c2fd8065005233b44d286950012004c0c2803102d20044136800d000a01a449e8e090ab2143c7438a13196203d469581551b420e0470f84911d2e2014558846908b6270c14e8a171c8e22e46bf84ab0faa308c2f485d91b2a1f0c33e82090926032c418806d02ea358469e86a501ba293c444824101ca1aa400b4051830a156404e849101de0db42b780fb00ae15b42bb8acf00a1004e0028069127a382403285590a1e3a1c0148aa7002a32c407a8d2b100630cc22b81551b420e0434a8009013a0ae470f84910bf63a5c6808ab106ce00ec234845b08ce114c14e8ced1c8e053c3ea87cd134a308c6ca87c30cfa082424980cb106201b401e84b51192231c132861b0a9214d43c8808d00260b5453185d515ca02144b287450252070c6f2406d9c1234044d2867d0412373470f8e971b6e02a401b8bcf1c4e32b4063814680d301940148009154e284c24885fb10061a541ae87c10c86079c1d683b30a8e15242408049118d01960148009154e284c04e84910bf61a540028bf512fe25f45c280650f82079c1d685470a6a36d424082d5118e0ecc4004065954e00145098bf512fe25f45c28917127a1e2414e806384da00ea019ccad00650126017843d050100a6004809d09222a9c4018695000a01fc68e805f0ab222d44e18a47007600a4006801104ae0614077856f0ada15dc05180fb159e012202fc9ed0ac214fa028c3450093183c08c804080771a54553809d057217ec401836715fa076c08b4025813a2532004c079000a346404e895709222a9c4018695000a0dbc319805513ce116c2308945004a06142b78ac717e610d407d88a917fa00ec4548b27100a1ff418b80088077015c2b685071bee23bc489403389ca051a015cdbd028d002e2308633092217ec1d085dd08620d94435828f034611d42ac8c61119a0a344a587a7118d002641588a912ae295c64284bb194a240c15e8a0713e21d044ba89b2800b2a9c0058d3b154a2a9c0058033009200cc553801519620014015836f132e0d746118d951866115c04e8ab11c8e382458c837306ea387c554803d00162834004832b1b7234ac34a85f105e234040aa8a2f04ca1a94023855d1b422d446e580a50eee19f437983f5014204ac2498d3113722f3c300803b1d0e159c0288033154e002c1f240518116327c670818f048a33b43c9888f04160d52024c3e5077100ee0058a0d16c500ce0158009000a265c232837306ea2aa401e800b141a0b4c174894b023628bc318830318a6048c09e83b300660014015899715520024169803d06060dcc1ba894b05d218c408d8a2f02460ecc04e869515a500ce37f855a805b0b34134402b80160024037802d154e005400288b9155200f4005800905a60ba42af802b090e00ec0028009154e265c005840700661a54554800905a6265c00288b908f2)) (q (ReplayFast.packedGroup 6 0x387c6958c3308ae32c40aa8da1156234042ae8d95127a208433e82090926032c41889c30002121c509888d075e0dd442a821d19da252c5728ab30f86309401286a50ee601b2006caa7002a00241dc86e30dc200143f08a13132e002c04e85fd10a6156401788b911660a1c006861b0c4e152400b8baf0cca1c2c0cf86a5059204a40c881c1039607141068a38802f003429a85490c4e186c0048aa7077200bc4958e47002a1b8c37080050fc23a1c45a88b3050e005c70489971846094c36c8dcd101e002c70f8d2b156230cc65884b310a6327c1578da11b2a121c67680b10412124c0658559094e09142fe8e970652143c4188a7b137200645e78db7195a00f411781471786389c0dd8ae9198a238c3498df7068a1ea2006c009154e0ee4017892b1c8e005437186e1000a1f8474388b511660a1c00b8e09132e308c12986d91b9a203c0058e1f1a562ac46198cb10966214c64f82af1b4236542438ced0162082424980cb1426249433088b90ab2129c12285fd0f7e076c0108baf0e161c1c0cf8a41018618640948d1713722f3c019800d05161cf443389f2801b36dc01c81ab001a0b12019c8c912961a2a010caa7002a00241dc86e30dc200143f0802f1172121c45a8bfd11660a1c00b8e0914262494330892b1c8e214c64f84a71d0e265c619800b0bfa387c5588e970a1e00cc01082b11b6e0f7c00c8037036e2dca019caa7002a00241dc86e30dc200143f0850f005e24ac7238e87116a22cc14380171c12265c61182530db23734407800b1c3e34ac5588c33196212cc4298c9f055e36846ca848719da02c4104849301963a5c41885fd0f7e076c45c85c90bb217a42ac84a7048a0274464894b00622d0405980451d2e12cc1578da10412119c22981bd086e26e45748bcf006501160248a7f0261005e553801500120ee437085fd0bba145c0f380170a8e15245d7825d033e18dc463402f954e005400483b90dc61b8400287e10ab2129c122809b090e265c00589c3008e382402b837506e60dbc4a58e47005e01fc30d86270a8e14d40228cbd170a09746924045954e0054429894b193e121c7438c33013a17f470f8ab11d2e0ca42878c2515fa29ec0288a970032093402780db1b6e04f43d48a82805f002c553809b00120ee437186e1000a1f8424384a7048a214c2ac89c3008e015c1b78e4706ea0dcc4a580450012002c5538a1307721b8c37080050fc2121c253824510a615644e1804700c229442e2802e80c3076c0ec8e09132e0dcc1b783671296391c0188b410166062c02c8d310252012465e8baf033e2e12022ce09132e01842fe83af154e00141b78c2b127a0a1437186e10fc20a942d98c051612309430784010bc20114018824f0532212454c406180c232f45d78b8504e2067c3d981290d1501862fe84870e96176455380051386156464f82451d0e30cc70f8ab1002a3a5c2878c25074a00c40288b41031609840de84bd0032028c5158db680af2a9c002800b00120ee44e1893d050a121c5098997013a17f401783d700ae296415b86330a6a30ac2f08c051a8a2ebc35283291471015e5fe802e809334ac5588aa7002a265c6198cb1096600241dc8c23193e0abc6d083610412002c70f89b9179e094c00286d91b9a203c24986e30dc21f8474380cb19da3a5c2878cad1062051c6808bc304b61402023c09d0bfa0d742ee8c791b8e265408e8269072e305201bce350c32234437a83c0805f00145538015132e02742fe89c307ae265415b8dcf039e2acc352809d0bfa00144e18995147209d40a54021856209145538005007a157c16c873d0ebe034c15182fb169609a200bcaa70012001400587f50f8212440fb835d074202742fe84a710a6091463c80210c4e005c017827103b205840a780990ff100be09d8265072e05ec1588b9d0a6208f2010c09d0b92107c69f839b07562cdc09d401782d200c442782470766142428f81330945004e00583a1013a17f417482ad08ca1edc51786311296048452d8011932e2cd2005c00b1152001449e8009154e00442088285046e0ee45c28baf0f3630140cf84a701361ab46b6401180f217ec243800b115200240028aa7002a255c68c863308c2193c04e89c306de284c4268bfd094e2c9c3f882350f9e1744352827513ce08cc078824d01f20ecc02b82ab0ada0bfc051400f986e00366958ca31a021f0a005c0050fea3462004c005154e005434a88030012002c0088017000a0024553800d080e003c0094017855a17f404e84650be20bc446386a5008e2d445d98dcb015e057c45c836f06ce09c405280a1141a162c56b877702862e142ac82691042064415382f50f161e4c30f4013801a002c2f88487002222a40028aa705ea0a64410822705ce231c1b3852900262422007c8a9127a23ac49a400d801617c4232809d0bfa121c00888a9000a24f434a800d00122a9c40182e50c660dbc4a280ef030a02ec07d8407050a003c0308909159e09e414c8df905e9004e4738a630431004600585f1091206c2006c6270afe17da005c0090022001449e809d154e005450c88050ffa200c34a8559006e05a4018800b11720dbc5de8dd31856134c4e18cbd0f9a2ebc27d856f170a30140cf86a50e16297c61f8777120a1682005c0050db234ac55380151962200c619845702aa36846e680091432) (ReplayFast.packedGroup 6 0x13cc01881391b5500a608e8c99090626f2013caad0f3e00964288c288043116c03d8448803b2ab445a401980262ab43d240178db62ab4460800519962f340718607170a15d439a8b3a802b15e423e8aad11821a24304898f132215d45c280910622142a009caa100230004551400f80aa2a92003c0071545003625b84cd0996298c0ee400b91822ab2003c0071541002622d835918f20f62003c015154d00065528005154e00044cb80090bfa027400384650016001c00485fd056a2892005c00b0e322ebc56b83b9117217c408e8094801700044cb8009000e1194156809d0bfa0014245808918ee178c02e88b9166a11fc33f800b154e0ee437185fd0af6214c1fe83131911002e02583b304d203c41fe804d05ea05142684007954e00040048005127a249c509800d000e2eb44c38baf00520ee2003c00d000a0004553847308e215a44cb8009013a17f449e8011000a0004553801512f2143c74b8d2b132e2ac42398c9f196230cc259800d18460abc6d086d91b9a094c4078e47124e126c7438a1308e2002470f86e10dc623a40058e09001e001c45c8287124a2cc4110810b0e5208540fe833c800f2a9c6958015000a00044cb8c331562002470f800d1846094c37086e311d232c436c897908e6249c24d8e471b9a203c64f84b3055e36840058e09001e143c74b8e87142624f4142824b18562574003810b0409004656b83b9053a2ef44598695005200ec523879b0062009c58b8c62800f2a9c00a86d305ba019c2eb87ed0f7a1dd458f8006801f25e42878e9708e6327c65884b3055e368423d89271d0e284c36c8dcd127a0a1412584691386053c3cd822119da085405882051c6a0b7446780370591002e2878e971846327c7438dcd1c3e17741f68ca906c233b4487846b019620c41db82c1068201c46568bcf068e06e452e810700162a02006c005000200242fe8997144a0adc44c845b06de11cc2388569124e126c5098979013a24f400682b7000a24a44958729110e224c42d80a702f900361dc8695022e00ec4de8a471b6a00c401380b28013001468c8aa7000a00040048a0d175a014a004caa70002265c007837108be0034004800508fe22a449e8285049617ec32780111ab60ee44ac89510d2a1ff46fc8ab918160c7417a827b0aea18d42bd8ae5053215cc2c28a55019a2cb4009840d0221004e1e585e703d207ac6c1401180262a9c000800f132e0dc42fd864f0cfe117c23f89271426069400b86e30dc2117c04880f7028603c434a8333065a004437f40178aea18d41348573066629542ad81e50b0a03f407d8345165a2b3c0a04011827a3322006c8a9154e0014000893d050a092c0088001154e101c2fd8005001e19fc3cf809b14a2002423f88a9127a0a144cb824b08be0dc43278017154e00544cb837108be101c3cf809b14a222a4002893d050a092c37086e312520a9400689d116ea288412f827704c6240c0c08ca502860404410885b0d2a09844d489c50e7226b40f08562802f356c1dc8951078e1a546fc827b18160bd435c85750c6a0a6400685730b0a087c170826d0d2e360a008cad710461b8437189510019003e0048e09154e00540028001002611fc74388a90dde24f46588997186612cc5588d2b1b9a268c36c847114261544241847312ae15a461185550dc6327c6ca8253055e3a5c474880f1b42143c67680b1041206cc0078ced134638244cb8c33196206ec00880aa801f14ec1bf8831076e0b041a08071195a0e4c3ed800f12ae219c43684e311de0bd2007c2c5001e041c4d9856300e609cc53184628023003c6db886d00e50036553879f054a026c25c8b7480130014000847f115224f468c8957001200341b28d91084a0042009c00112f1004600084710ad225e423f85dd132e01ec367866f0c1e1594020855b118e1a9414682b2801b2a9c0028cdd0f3e249c2388991131e15a45c28b1709b5002e1f38db6801311fc01a836508622a9c00080050f3e33742fd847f10ee249c2388991131e28c42b48b851b6a07b2000c009000a2a9c1dc86e3000201e45d7800b191220f41a1400b954e00241dc80010016005437086e300f22ebc506848708ca265c04e85fd10a60ba45178559001a22e4459828706ee1994385819f0a921a943bc8129147207040c8400d80160004553800910a60ba4156800507721b8437187e1090e01e45178a0d08ca00444cb809d0bfa00342a48c7706ea16ac1b380b701ce048409e80e1005900365538015000a002c00483b90dc21b8c2ac8001002624f41748a2f00f22ebc00e8a0d090e17f41d787b304e205840928c53170a02040c8813d10421de410e8cfe80032a9c00a8cb1132e00241dc8c231b2a094c61984570dc61b84002800b0bfa387c5588d2b1b9a1b643f0880f1d0e003436d879f0f36322465589b71a0205541438cbd1c12391c2ae8da11d2e143c33e82090926032c4188017001602742fe8aa7000a005400483b90dc600343cd82871386322465e879f0db632ac41082f50b5226dc0a7895d127a0a142438a13132e27b429f8231000214d419483b301e21a943ba81a907c5005e64f803f037614ec7138bcf036a00aa000caa7002a00241dc86e30dc200143f0800d0f360a1c6448cbd0a1e3a5c3cf800b0bfa1b6c4db8e471d0e32ac70489971846094c36c8dcd101e))) (q (q (ReplayFast.packedGroup 5 0x345504005800a2a8200dc31f155900662928aac802f34745564015973e2ab2009c98f155900461778aac801f2644556400180022a82006c00114dd001e553800395420044010800700062bc455140039546005c552800d000e107459882ab0c0a006404f87630c4218b42098aa1004200143cf8a510d9a24f401380030c0a31dc23e8559013e006c00f8503065228742b6827f0051000e1d989bd02221a545728dd7073a21441348003168a1e8a006caa300261e7c00c89011995001e55280070026008466b8aa2800f116c0078007142611f423080171542008400c809f084e250421a859b004e003422e80f900b6010c02c80f10d2a13c43528bfb0ee217bc09e84f309ee0adc28389290705003600a8aa1001e005c2138433155200844a0859b085610d455580071426118400c809f0046003434a802b04e603dc07886a51566089415b87cf166100ae00a800f0ab2284c00b8aa11556109c4a0843508662aa4230842b0042166c011847d003200a400980210032240443f4029813e2cc43b182b70556073c1348c5904ea049c17983230b310036010859b08fa156400b80131542006404f80ef01d62cec352816f0bde00a44de8b8d024e1484006402992ae221c47d887e804f06740cb89928047188c31a4015801e005c0098aa108be31dc6cd859515520a6c1b88aa30af211f43cf8a510029005e6958ced000e32c41868aa31846056457d8da1092a004c3cf8ccb0f562a945508ab100422f5c01189971b2a30cc058872d19ae143c7438d0109363a5c3038a51000a105c00c8359120201e470482171c3e373410486c500be2f344c784930b26327c5c28a7904b6142c0dd8695100a009429d8e270ade16bc081837f07262fb43298cad02e605b200ac0170029008e0098aa30a86008655088b500232ab40084019954a006422d8aa100262ab4551879f0042009401186e111960cc439f8b14804700a434486b680432a8c009801d0586008434a802680432a8455180050032004c556879f003a154c344849b0d6a181c010817f0b7e24f4099802304ea118404e82d5158e279c6b281f3143a15b407f86a509e60fec15b827d1a8a141c4458929080a026c2e78d2880531e7c22d802510a20a92012c69510060db2010c01315460074550845b058600840138695100615ba010caa300262ab43cf801d0586008434a8024804300640098aad15461e7c00e8269013a1ad43038021058600a43718c2880532a8c0098aad0f3e006435a86071542001404e845b0052004c5568aa30f3e1c8c12280190aa60aac35a86070d12126c5508005013a116c20684830b52083c5768149108a) (ReplayFast.packedGroup 2 0x142c391849b1426092c012809b0d2a09140d28d29158e15bc004824f0c6a008c06482990c220eca005c0211545001e4ab800b126e001449d89430022001c5518a6f0812142c00c824b078900160028aa28057251c1424029801a00044ff4027800229bc665402385ea0012010cb571559007e0008ce2801b)) (q (ReplayFast.packedGroup 1 0x2a9c39d400195460004553801f0026003c5c28005000600345514003800e2a8400a80170016000c00e89c3127a006c552809d15462f5c014802b004e) (ReplayFast.packedGroup 0 0x7))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x4000800082084000040840010000000000000a0008000000410200084000000, 0x80000000000000088000000000000000000000000000400000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000800082084000040840010000000000000a0008000000410200084000000, 0x80000000000000088000000000000000000000000000400000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800082084000040840010000000000000a0008000000410200084000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000800082084000040840010000000000000a0008000000410200084000000 (by simp)
  refine peel_all [26, 31, 45, 52, 58, 87, 101, 103, 156, 170, 175, 182, 202, 207, 213, 219, 235, 250] 0x4000800082084000040840010000000000000a0008000000410200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j10.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000000000000088000000000000000000000000000400000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x80000000000000088000000000000000000000000000400000000000000 (by simp)
  refine peel_all [58, 171, 175, 235] 0x80000000000000088000000000000000000000000000400000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
