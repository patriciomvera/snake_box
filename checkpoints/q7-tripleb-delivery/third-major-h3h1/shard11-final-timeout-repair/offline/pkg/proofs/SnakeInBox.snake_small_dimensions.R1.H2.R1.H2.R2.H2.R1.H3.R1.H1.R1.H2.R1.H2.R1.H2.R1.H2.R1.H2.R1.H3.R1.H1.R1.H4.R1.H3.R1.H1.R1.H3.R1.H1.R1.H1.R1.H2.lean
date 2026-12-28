import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d452895)) (.fork (leaf 0xea1742a853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc29833) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f87d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de33c5788f)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43a839) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10613d) (leaf 0x110a1f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5563234)) (leaf 0x17e2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc53837)) (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c71867)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1a433827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be36c678cb)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b21642b849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4688b1)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x1c61ac33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11d80a)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xba1642a815) (leaf 0x120890))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239462865)) (.fork (leaf 0xfa1d432855) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17e2dc578a7)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc70881)) (.fork (leaf 0x16224446889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ae1642b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x1c629451883) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10aa13) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13623c45883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb155b2b4)) (leaf 0x17e2c4578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61742d84b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43a83d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61b435863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a452889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639471863)) (.fork (leaf 0x1e61dc39853) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xea15429815) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043e879) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be36c4f89b)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc54839)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1d239464869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619c32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x12223c46889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11b806)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c145) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x10c17b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1b235c2c857)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5d03a)) (.fork (leaf 0x13e2644b893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1aa1742a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xd219c31827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x420740c815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xc217c2b81f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec578ab)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b21642b855) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xe619431823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5)) (.fork (leaf 0x1a626c49883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c437869) (leaf 0x126e46274))) (.fork (.fork (leaf 0x104151) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a85308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x107131) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x132834))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842e859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2444688b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x15e2ac5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1a432825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10f1e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2d452895)) (.fork (leaf 0xaa14c22815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d439865) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043f861) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee35c5b897)) (leaf 0x15e2b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e434839) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc35867) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6565234)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc4b837)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0xd219c23827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x103145) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15226444809) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x104a07) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x1101a7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d232462889)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc3a873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbf57723a)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1aa1642a845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0xee1a433863) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14622c41803) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc568ab)) (leaf 0x1da2f4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1c61ac32863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f478881)) (.fork (leaf 0x1a22c448889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1642b817) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1962ac45883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb255d2b8)) (leaf 0x1de2fc588af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61b43584b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa213425845) (leaf 0xf61cc35863)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1aa15429815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xea1cc32855) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043e841) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da394568a5)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822e45a899)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898))) (.fork (.fork (leaf 0x108133) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d452825) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19e31c61847)) (.fork (leaf 0xce19431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1a224447889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1dc33857) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13623445883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43282d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21642a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021f43d85d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61bc3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1a432845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6a054)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc53897)) (.fork (leaf 0x1aa1d42a845) (leaf 0x121812))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10e1d1)) (.fork (leaf 0xde1a433827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be35c678c7)) (leaf 0x1622b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b21842c857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0xf61cc3583b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b232463889)) (.fork (leaf 0xd619c31843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x116a2b)) (.fork (leaf 0x1021c434851) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbd5732e4)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e27c4888f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b616c2984b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3783f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca1b432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10d197) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1e61cc31853) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x101153) (leaf 0xc4d82302)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1aa1742a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1722644b889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2d45683d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043f879) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3545a895)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc5a899)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e434859) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5d64234)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x102145) (leaf 0xee15c1b817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b819) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x102a03) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x10d1a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b232462889)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11d88a)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xb215422815) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda1341680d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de39c578a7)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xb215c2a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba35462895)) (.fork (leaf 0xe21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc60881)) (.fork (leaf 0x1a224446889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb9d6c236)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee17c2c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee39c53867)) (.fork (leaf 0xee19c2b837) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0xde19c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c629c51883) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1181f7)) (.fork (leaf 0x15626c45883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb1d5c2b6)) (leaf 0x17e2c45788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1722a452889) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de344678cb)) (.fork (leaf 0xea1a432825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043e861) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d4568a5)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc4c839)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818))) (.fork (.fork (leaf 0x105133) (leaf 0x1d239454869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462895)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b452825) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16224447889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb7d68236)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21b43284d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728e3)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021f43d875) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a432829) (leaf 0x110619268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238440861)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d236464889)) (.fork (leaf 0x1ca19431825) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6704e)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2e45b837)) (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc39857) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2781f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ea3946a8c5)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc21642b819) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0xf61cc3585b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x85)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x13b846))) (.fork (.fork (leaf 0x107151) (leaf 0xbcd722e2)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ae15c29847) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842e851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e2444788b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a804)) (leaf 0x1de2bc558a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x108139) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1de33c6384f)) (.fork (leaf 0xda19422825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0xe618c29833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xc4581300)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1aa15429845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439855) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f841) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec4f89b)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a472869)) (.fork (leaf 0x1021e42c839) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6d66234)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2e45b837)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642b819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10617b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1161a7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5b036)) (.fork (leaf 0x10e195) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b897)) (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x108175) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0xd219c31847) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ba1742681d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235464859)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2ec568ab)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f22e45a839)) (.fork (leaf 0xb215c2a819) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1151c7)) (.fork (leaf 0xe619431843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023f470881)) (.fork (leaf 0x13625449883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x108a0f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xbbd702de)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c29847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33827) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f821) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023c440871)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba1642a845) (leaf 0x120810))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0xf21d432855) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba1542681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043c861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b899)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822e45a839)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10a133) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b23544a855)) (.fork (leaf 0xd219c32829) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc78881)) (.fork (leaf 0x14224446889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1dc33837) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda19416825)) (.fork (leaf 0x14e29451883) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19623445883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b42682d) (leaf 0x138840))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d83d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63857)) (.fork (leaf 0xde1b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1a432825) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1aa15422815) (leaf 0x121892))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3746d89b)) (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de39c678c7)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf21642b849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4768e9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232463889)) (.fork (leaf 0xd619c31823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x87)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021c434831) (leaf 0x128649276))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbdd742e6)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ae15c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc3582f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d62234)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12789e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61bc3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2bc4f88f)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea19422825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11620c05803)) (.fork (leaf 0x117197) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x11f80e)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20ea13cc745029909d62148b53085509c63ee87e115f9099e0b0826684db3bdc2a88ef884cf16542a485bb0bc5099679d86131e79098e52d858684c3241c5c0890484bf263c57e41639e96058c7a6425d841629ca129c93b04a509665508afc84af2ba411f823884a724e40a342518f9a2e543e7424f95c61e9c5ca87a4849b232447e424b8a1a2d4c28742499aca09b46b3424385462ba211cc29f15d108de2a08b590a8508d649a89cf138508ce5528832846324f40a3422f82c61922116cae905aa0aa2115c2a915d108a6263858c844f0d6c1aa81448117022c3718aec844b2bbc2848511007215340a541fb86c607ea111ca8b15d9087e5538832843b056439e873484372a2c53a421985522d24151421788ae114c0a542158012295454e8aca842721fc4408afc84232a2c5478424841727cc4fa8146840b2ba432e824503aa0a7a101c4c90c0507f64c181fc840327244e38afc83ff0fdc1fc814483fb261c0a641fb86be0512043c087101507e63ac89f50e6907de3eb8b930fa107d609d813d029507ce45d8a3d142d07c61fa83f3028907be26a89f115dd07b64818aea821f2bb44af810f12c507ae570848f011603fa0f4c3bf078a052a0f3cf6d1ef905e60bc8dc883cb05e46e341e382f237120f0c1791b85077e0bc8dc08243048466f41dd824233720edc12119b507660908cd8838f048466b416d82da33420e2c16d199d070e0b68ccc838305b466541bf82da33220b8c171196506f60b88cb0837705c465741b982e232b20dbc171195506d60c18c548367060c62941b1830631420d7c183189d06b60498c3282fb05f461141ab82fa30820bfc17f182906260bf8c1282e730140c4817317ed06a60c48bf283332b740cc408f95b2023a0d3c31f117a2bba0d2c9bb174226fa0d1c3590b21068649a89cf1371067e3eb8b810fa9067638b8870832f0fbc0a2418195d6171c19d83b082f71cac3968afc82f336f40008dbe82eb32d43a58cb6804304b40108132804b0e24012839082e3329c0ac8ca882db3314663875e82d3338467181678f0a2b8a090ccd302ba3352086c10d18fd002e0058c8f18fe059c00581770306323c0908c4518aa319c0058c9118de31e20b3cc591656316a090cc7f18762c8461e400b832e04840c18c5702ee31240c08c3902fa30a40b6816902e205d40bc816700163dec7bc8bb88017002c5e3416782ce2f520bcc17917bd05d60ba8bec82e305c45fe416982d230320b6c17b183504860c18177012605f40bf8c6b18da316462d8c55188a311c61d8c3518463054090817302da2fd45fb8bf117ca025c5f14121980a04845ff419798de31f20c4c18917c2053c5f1418982da2f920c1cc4b02b631320bbc093030230da049c183031205dc0b9816d180e30246008bf517ee2fc45f2809317c506260bf8c16830705f46124181830205fc0bd8c18830305f4613417f981e000c608417d983a054c60f417b82d205dc605416982e205a45fd417182ea05c45f5417582f205d45ee417982f205ec7bc8f77176d05ee0058bc482f3059c5e9417782d205cc5fc416982e205a45f4417182ea05c45ed417582ea05dc7bb8f75176905de0058bc282eb059c5e8417382d205b45f3416982e205a45ec417182e205cc7ba8f73176505ce0058bc082e3059c5e7416d82d22f5c0b681711ee23dbc5d7417180162ef20b6c167179505a60b4816d1ee63dc45d8416d80162efa0b4cbcd02cf2b745e4400b95b22eea004c00916fa002a0b2c00916f6002a0b1c00916f2002a0b0c00916ee002a0afc00916d6002a003c009169a002a002c005161a001a0aec0051616001a0adc0051612001a001c005160e001a000c001160a000a0acc0011606000a0a9c0011602000a0a7c00115fe000a0a6cadf15b62be20a5cadd15b22bda0a3cadb15be2bd20a2cad915ba2bca095c00b15ae0022092c00b15aa0022091cac50015047e561800a823b2984005411b94ba002a08bc8eb000d045647480068227239c003411191ca001a087c8e3000d03ee470800681f3237c00340f791b6001a07ac8d9000d03ce455800281e3229c00140ed8ef2001a075c777000d039e3b7800681c71db400340df8ed6001a06ec769000d0356385800681a31c2400340c18e0e001a05fc703000d02f6380800681771b5c00140b98daa001a05bc6d1000d02d6366800681671b2c00340b18d92001a057c6b500050296359800281371ac400140998d5e000a04bc6ad0005024e35580028107001c354800480fb001c353800480f7001c352800480f3001c351800480ef001c350800480eb001c34f800480e7000c34e800080e3000c34d800080df000c34c800080d7000c34b800080d3000c34a800080cf000c349800080cb0024343800a80c70024342800a80c30024341800a80bf0024340800a80bb18fc004405b869e001202cc3490009011e1a38004808b0cfc002404185de002201fc2e7001100ee0d68004807306a4002403583460012019c161000100be05c8004805b02dc002402b80ea0002014c0730001009e0388000804b0194002402380c20012010c05b0009007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x369a0d7c0071b6906ae0d581db02fe32f40e141ab82d233a20d4c1a903b207040dc8cba835305a46734189835e0c9419f81ab031206a41a544a580862b8224fcf1d0b963c7a1c6c9ef0e820ffa0c7cea71d4a063c75284911d4d063e4e58aec82d705640e5818f02d50bfe7408e8305fe0e3224ec00111da232c458436d95122bbc5478a8b06da144224dc62706ed0c86000832086bb2a241ae42a982b20aa224bc153015201fa185c0010622132c185448d82a602141f1807e84f708fc13d400980122b2a1b2c36106b20d940d08aea89172a244f68a7483f305640fc435186a22bc2225c44916b2112a226c44d163e111a240c9bb1712270a23fcae510262e0c408447d913e002452c89db15950a4614881348497092c577427d93ea09f2130c26115d5030e0ad80c288ef203c5724475901a2b92239c81315c911c63d78ae2884b1094576446d800222c2234ca1715dd118e47e8aea82cb0594339410382062b8222fc86b15d1116e4338ae888b3056c386443f92c22bb210ac9d5042906663af8198887b0004185443992c62bb221bc90715d510c64828aea885b23fc575442b92022baa214c50915dd109e0ac816a8847108c5764421884e2bb220fc42915d910762168aec8837057c262441988562bb220bc15d0ef910560a9807e81fb03f45704107820e2b8207fc0ff15c104060808ae0820b04145704411829e00c2207c51115dd10362868aee8817143c577440982c2178a036c00300d9101e2c78af0880b162457844038b1a2bc2200c58b15e10ffe0ac873487670ecc57543fd8b222bc21fdca1b15dd0fe63d58ae287ef1eb457143e98f4e2b8a1f3ca1d15dd0eee1dd8aea87630ec457543db80122b2a1ecc86d15d10f5e4058ae48793284c57742a5854a2ba2153c2a715d1086610c8ae88787054c36d43c190ca2ba20ddc0090cfd06c62a9855915f505fe0dd817f193a3254649814315c105fe0d88ae118de31cc0bf8c59019a316a1dcc2d105550afe74082bf1d050ede5748867173221aa090c633032a04821bccaf10b1e16345b08378876b0b74027812c875734543f18d168753134c0a243a78012196433f43a59326266457e434b8696300a132c2651e810e861328f3e836306c4644433f867e30ba192c325187d0e7e2e985c115f50e7671783c71c610e666b288471acd0e5e74089891d050e566d181b31b410e4e6b98d651ace2d2a1c6c99515f90dfe449886486fb21dc433437985da26e21bbc33b0a890dbe1c88b1107190db618d8aec86d317241a84367950a2a0c57e435d95de2a2c5478aed063614221a9c25915fa2a0c53c43518b1e2d742c3434f95de0c5c2a6850c869b1b8c17ecae1020e2c4408142db8dee087a0d9c89705b62ba20d6c247048a05120c1c75d0f9905de234898915d905c61db8aea82db2bbc267859d0a1104862ea82fc821b053c35b410b82622c7c09b40e988aa114457d4093937a2e8c4dc400b869a0d3c090816d02fa330c0b881b3035a002c04981770306328c6498ca518b231bc0858c59192630ac0748ae0821730cc623810d18b2324c0858c3a821b31546218c5318d231e40868c8a835b06b46318c6f18ed06ce63781b318f232340058ca4869f05a4676434d99fe33ba0dec16919d505f60de834d036232340be81b318f50d3665081b1190e31fc64f8c95165a324a0d8c17d18de31da0bfc17318bd05f60b981ad18c905ce0d8834d069e05f40bf834b02e50d3e19f8c30869b0c94620434b97fe015c60040079b5e001c6d843499bd200146f543479bee0bb46fc43459d6612b4758434395c60d0c5778f1314a23c521a1cf1305be3c52132c2651e7a0be479d426584ca2bba1a0cf5d02ca3d7a0dacf6500123d9a0d9c1ad18d206d41928177188906b60d98341067e06b21a0c32518850cfe6158ae5185a022c57043319bba0cf46ed432f8462051c47689b8865b2b9454483298e92202a193c23114e50c9661d80ad187908ce3ae888d04650c8e0a6815b02950c8619a8369061503d657780f901ea284a18fcae50e922b94544888310210c564088ae4861b1d24408430995de045407d8a16860f2b94545880c81bf3bdc2ab8ef881731f4406f80b902990c165778a191736286a06fc7cd01be1f42181c3d50796052a180c8990eae1f3217fce811d060a5c4cd8aec832f0fac0cb41a395e2171c0d142fd867614ea17dc7a915c50be65498ae480b70e440128aef0a22142402d803902950bde2cb85a315f50bd643b8ae285e715342a7814a85e3033c069814485df13a4273814485db2bc4478836f15d50bae4af8aec85d31834267860285cf285457742e590ee2b92171cef714823be2170c997133a053216fc5a115e10b4e199854d059b151459a853e80af015c3638aea83df07bc2c442779aca09dc6b342cb8fee1fec57e4231927e08c2132cf3b1e7a09945468aec856f171c15b42c38b8e163215fc991131a053215dc3b515d50ae668d8d2e856f0cec1de42b195e2136c2e382a2855b259c576425995360962150c2a115d10aa639f87348547161c578429f9e4e05847944299968e0a8214bce8108b23a0a149c899113a04c2148cb1d02610a2e7298e6885133af40af8ebe84ff3d1c13f428385aa04c2140c8c70299058e0b18f5084ff058c7a7427584ea2bb213ec77f0eb2087213dcae51082)) (q (ReplayFast.packedGroup 6 0x18065448ae48bb7176c57245fd9c1a388a2fdcef714963be2011c103004603fa2fccaed0112115c13a45f79d02119c74145f58a7e2d5c2a145f39db63baa2f7c0ab025902ce0c1875d016517ae69d8d428bcf1d4441c80eb0fa910e616a824285d735944258d6685c31d7c51a833d0bcd035674082e11d05030606a80c10871034615680d105d517a619c853a8bcf187c2a5853e8bcb08ec11e81448bc7027c061415795ca21040ab45e1862605122ccc54b0b31177e15982af15f5177655386f705b6038c41b40b381661f522ebc83f0bad162e420858a8bb71d24571430d95c60ad41868ae482af2b9415a83150e862b8a0a8cc95192605440ab814a88130ffc0a34221844210222ecc14d03fa23144bf45d7908a2bf22e9ce791d19170604084148b73372c0d38dcc8b6f2ba416a85b5839e08e22d9c5c707f9095e1688256816f0fa405b83f68b5f3b7c7778efe82ef05dc0a545998a922bea13dc23f0b322e1413d45ad9086053216bc2d715f5169e3bf8783028d16966a18d588aa7154c57845a1908620da2cfc5490b86150a2ccc751108220e22cacaf1039e174415142c595d20abc16282a484f71d4413d42f9952a0be4576459187ae030418a458f922e244c57e431d90ee15d443841a7834e0c74576458d8b961744231458b8eaa20e22c4c8770b0f1e0443845598c1a15622c2caed0632114c20e45818b96171c231457f83aa075c0cb445f87822e5c22f457d94ae060a2bdc78f0f1a051a2bcc8b5117e11b22bbc4a10196120a07bca530fc21f4205cc463085603dc05c45758f121e1c0a344cb899a132c0a245718322109a088c3fb02220b9a2b7c59d0aa5155e4f485568adb0be43068a7882d708ec0b5456b947a28fc0a6456989c2131c26d8aef151229d22acc2f914e9155e45b849c8aa7101459f83fc875313441d4430f861e10f22a3c3390879138e27284e30289039607284a109050be617c861315dd07be4f381ef0b3a2bba29cc03703a210421b9c70f07850dc61b88373028914de4f689ef028d14d64f688c908d912464e5849115d914ce7468e8f052e39d472b8e608a632ba43c0887707b114be2ce8af1098e068a296c54b0c3e1512083cae1020e2c6c080452b8b3a0d6420145298c66064c29d45278112040a292ced91dd9148e76c8ee883c73b3475481e289933a1474b44c3866239da260ce5d1ced12fe72e8e70897b38d472544bb9c12387a1a3ce091c49077e0ef8346897335ac6c044b79ad6361a25ac3411aa912ce69f8d54896334fc6ad41c7838e34ba0b4c1691a1912be67a8d0c879705a4683439599ea341a1bec34909863a1a1a4c331098239ca198c331097e397a198c1c3097a39320e1c1af072a38da0d7c00706923882003c331035e070c0038dd286630cc470541af869606bc25d8d9886970d2c25c8d8286970d0c25b8d6c86870d0425a8d5686830d042598d408683071c2578d30838f06fc0e38d1c837f05a40df8d0882d306dc0b48cf683a7073c57481d306fa2b8a018c00f001a053c0288227006101fe0a980cf010a08f403f432387aa243c48c83cb064506a63c689eb02b21d643a08734812b12c404a40918c7602420b9c173190606a41a18c9a836f05cc0db8341190909961a58264853f0a7c26445218696132228ecef31e09146e77a8f028a333bcc78145159da63b92289ced31dc5144675083248a1f39fc749450d9cfa3a4a285ce7f1d21142673e8e908a0f394c73545059c563902280ce2d1c8113fe7158e4289fb38b472144fb83c238520bccd8d02f113de6c7817889e3358c6bb44ef9ac235da276cd631af1077669b8d4a8017002c694417383ba05cc63041dd98ba31d20dacf55036907167a981b4837b3d547ac41ab9ea63d620bec17d1a21002e0be800b1a2505fe0d58cf882fb13b40de81dd038a05fc0be8cc089db06ac67e44d5835633ea0dacf570369058e7a4816284cb3ce413244c99e6e09921d0cf350741131679983a0853f3c4414f434b9e1e0a7a1a2cf0b06950cfe784833e864b3abc19241e59d5a0792144ceab05120d1475b428985123b0a261ce6f0983396c25fce49097b38cc1cace1d06930cc470341e19bb207820edcdd703b507666ea81d8868f37440e14331800e0d1c1a48dcf0662377a1a4c3491bd90d1e1a38dfa82f3367c0bc41c19b3a07020dccd9b0371077e6cb81ae800f12ec0ef80071b2a0e546d24007800e36ca25dcd7f097335a425bcd53096b34f4259cd2d095f34640e3cd05037f05a467941b7993206a20b4c34302d2071c0df8cb9192e06da0b4c16919c90d0e640834198ba31c20c4cbf10311079e5f78188836b079c0da83411ec506d60da8f6a83cf079c1a183411ec10d0e0da8f68853f0a7c79283431e350a7e14f8f2e86970d2c79183431e310d2e14f8f2c867f0cfc79083431e2d0cfe14f8f2a864b0c941a28eba864b0a2476341e583ca0d1475c41e585123b120f1c1e3068a3ad20f1c2891d8107860f081e30662379a0f1c3491be907861a38e0283b7076c0f083311bc907861a48df283b70d1c70041d983b2076c1988de283b70d246f841d9868e37fa0e1c1c303b20cc46f041d9869237ba0e1c3471bf905e60bc81c3072a36b20e1c0071b7507060f281c1072a36aa0e0c0071b7106e60f181b9072a36a20dcc0071b6d06be0f081af072a) (ReplayFast.packedGroup 6 0x7861448e851d35076e0ed85b903c2385a3a3c1db1c251a6e0ed8e1085130a2434d41e59d3e0792342cae311062b922f1ca870d09036636d8ae901b20b541214337802a0cda00fc01f0bc51a0e3418aee8dcb24a436846018dca2bc22edc2f90c01117e16a845e856b0ad42ed83f68e8b2bc452d84c707f91cee15a85db07d114d649c853486e71b7c1b9452b8a562bc229cc3630a7115be57883610add07ce0f98aee861f0d7c26e830e8dfb243c181891904c9134677b8ef901be1bf2189c4d107be0c4c19042a7854e2ba22b8c4df0ae11a463488af08e731cf43c383fe8aaf249c2ab452f8a5e2bc2046c68915b20232047c689011d12be26a84ae8a4f149c5704737871e2bc239ac09f026504be09a8b29025d1cce5458a788e632a9c53c472f89ba137c0a2472d954629ea395caf103f61ca62ce840488233a740f2405380a61042393cae1006e041219bc4e3066d136636180b889471f7c3e940fd820a2c9c07e448389ae13640a240e18946120a06dc0db01c20512066c0cd15c11c960998b1502691c8e0c785128e3f0f3c1e98afa8e3b04cc58b81368e2b3a24389c69b1d320a22387ca451df10b2e68a82cb1a2d0a0e02a82828c7b1f7c31e470d81da05321e9ce2f07a638c2385c8b708d90f3e71883cf1c5d1c267178b631c61132626481e28e0f12a402a81348e0b2ba43c0888d07b11c0e41b8b9110690be617c8ae48e03353c1cc86ff9ab235ba2d7c5c90a822d642a141b795c231bc0db4277868a1a642d7424984ee092457d45e383ea178a31bcae51082184a10fc6f5043d0e4e0eb800d06c600dc31b4389806e0e220d8c13f028206c40fa42e99aea0e4c6a78d5885770f8431582e8854f0a9c593823882e32bac0b88b55057518de0a282f10821008625689d700410bae31b82eb02991bf62ae8afa8df7036c37846f98e962b8a378c0a708291bae06280c702891b9e34c8ede883f2d3c20f46e58ba214aa371c5c90a75150e2e485428db71c6c38c81468db304b4592812e8ae3072c2b846d395d21c6c36946d7954e29fa20ecaed083a2c6c210460195da1b5c18d860115dd057e0af8afc8daf2bb4247841c8da701ac03386d315d111a62348aee8523012c14846898d122b8236ac6630006052a369c8770aea116a368ca8b14fd11a62348b8d07cd1b3e5528a7e8d9b000c230814a8d9702b405582328d932bbc18d805a865f2a2453f41a18342273c477832e8d6f1c7435b8ae1007a123c08246a7891e1a9a363c16708050ede5748877076d117e57481b308bd1ad635a8ae88d77279c5518a7e8d6f04f457046b5911a14c2359c71b04611ac670c8e3b1c0a12ea357c13b014204ca356c4a90d5702ac221421195120844354c31b15dd1a9e18d859d071114fe3af875d0a7d1a9609f814115f5061e0c38426861f0f7c19c830e8d472b8c2ce8aef0e9229441f446a19126162234fc0a909191a76528835908010e3e32e8a7484bb2a9412e41b7828606da1c3c38716ba0e3a288caed08462d94212449f93ae1c5c4dc446f892212b423789c284cb05740a641e783ce09920c7c18f0a21078e24f818f03c50cfe0f3833e8513063c14444d582ea13520efc5b903bd001e0ba85b90312001c71241d98b7207620edc5b903b513ee2dc84fa82ff05d40bf4169831205d40b4417d82ea05f2198c1890b7205d41988e70835f05d42dc8189035d12d60ba818909690d0e0ba818906850d260c485b902ea0d220e1c18902ea16e40e18e4a879706240ba83ca869705d40c4834a838f05d40c481c6837f05d40c481be836f05d40c481b682e705d40c48172868305d40c483411ab5077600581dc898705d42dc8189098514860f38520853f079c14f434583ce0d1228ac49f0a29144e24f851283cb063c0f24325831e3a8c192469b893e3b3a34cc49f1da11a5e0c984268d2b1c4449f89b8839b0ce422141c9839207340a2437f86fe2ba2349c1d503ae0512348c40316820ff2347c85510a2053231fc4a9026604c40538051028911c65528a870c7d0bee5718471171a0bea13acaed07ba085c13a43239c5e0c8c718468d95d61b1452b84628d170f1401e838e8d13022c5724687954a1d7441c46858a6e051c45b8a1e8d0714dc33681468d033bdc3318ef88cff2ba416880c9054919f60c48175037e0eac15c467b880a2dcc2004679892212244e046778d761ae4086467582c6131413f866e8ce712b44eb83b08ce321dc572466d95de2a1c45b82e6801705d4677866d0015127e5788ec909c23b2a0bacae302ea2b920f3c49f15e106260c484a503cd19be7ad81b48cdb05fc0be466b8e221bc41e146698676199e2e3853a8ccb0ad42ed83d68cc7292c524814c8cc32b944218613017a20da32bc7150d8204320a1cc950286324a329c4870905168605d8097028d10fe3888715028d044e37685a081f7044c07d843e8c9f2b94420874706290b7e16f8aee866f0cdc21e464b85e608da2e0c09d0b81186e30d86468c93211c30946478c0a180a322c7290e4e2bf2321c7db0ea21f5a320c7db0ea2067a31fc9e714ed10ae2e5842a8b6b2ba416785b488ef2a2c23b463d8fb6053231dc8b308d918e60c5854f046d18de6b288491acd18be307822e8c2f2b9442186e10c251856572887f107e11fa309cae508ea2e2c23b417398de05ca305c4f90a85))) (q (q (ReplayFast.packedGroup 6 0x2012063c0c70f6921261ff8696906f15942b381f4852304f414848359ade12da418c2b9096120b61d284588fd738ec3f5482b83660f62414c4ad0125208e1cc8d6e902705142f28696888712a422144b9938e27344e141df9026077a124c1df049212e240ec2891ddd205e71789131c61204e1d084b8902338145758e1b073a1d8a2dcce2f1c621e242dc468d91961a32384c9c70bad1ac63f587090d610f067118802853b033414e83c088bb3a04741845d08ca2bea407cd890381203677b855f1df106de0db8394839b189c0a281f10399202e68f87e690130b441154807844e0cda233c5350991110e1fa8442888b02842338444900b1b7c335433783e20cdc0a248039c721faa400ca8b14e91ffe1ca82b888f712b423d89c28887029c22144179082105a3e5c2b91a890e8615c84b284cb3a0474185f704c909fe1d0827e897b1f2c25e47fd89761bf425e47fb9c1e388a132c99d04c91fe63898e0d1d12388c3fbce750feb38e43f58e608fe739d438a41b99b0a06e221ec2b91a8a35621dac0ab07690cd619a843c86970d2c0ef47f1911a19023f7cef70cc63be23f6c0a10e4914e602780c70a711f763a1847e86430c840a247b5806e00c2379c87715c90dce37983728ec712ec25e46cd81621f4a194cae515220ca201fc239007e0a820bac175069239b41cb84c88c7722fc31d46999c5e163c718440d87da12242bb41c3881e103417c81c28c8f1b0c08644618bee052c74084611d0514d67408e830bee1b3406a43e795de22ec1f3410f916e14d2060c10f0182053230ec61d0c8d1816740845d1d050c0636283008b73243c0a64533899205d414b8e56898b210c42085d7121a0532190c1f106410df6262827e83c718143048afa836f1ed40db41898fba14ca0bac7630f6a34ac34c81e30b7206240ba837d1d2d19f669587b50cf912f63b184bc800f34ac3da8699000d141e3b1850685171d8c14541698f6a05a2198c7630f6a34ac34c8330896b1ed469584b486871ed4695834286931d8c69587b50d320d221e5c7b507950d2e3da8d2b0695071e3da8d2b038d05ce3da8172857334ac15c43419a561ed41a041dd9a560772005cd2b001634dc6a644c38ec634ac3da86990985058e3ee816284ff1f7413f47eb8ec6393a3f4cd2b1a691f9e6958d328b5b1d8c7284427908216b20e1c3ff07ad06160c28426835f34ac3b187b5035e12f43f081c28ceb1f7414f86748cc7157c0ad86628ed31d7c334471d8c661c7225bc4b7037110665448a7487cb0f944948418894f29e45d587688377129c0dd47e592521cca3f0ce190e12386a3eecf430c6a3d12174cd5f05d1156630682f90ab22eb453c47a99dd63a243d447db9366269c15642779d1a09da3eac6e71ddd1f3e47688ef028d1efe03e80790ad6290c577859d0f7d0e26247838887cf2bbc51e83e682db2bbc18d816c8f9712ec3e3c4b903bd01fe05483e300fd125e0a282f103e2125a3e2c31b07211f0e1d4869308091f0625f84c88f7f183418d84cf081d10be10b83e1085d06fe3da8c7f028606fa3dec5a908011eee57884cf0cb615ba3dcc1b70f6b31640668c5a88371a6c7134277882209da1e6caf10b3a133c348414982920f3420d426588c2265c13247b395de052c18c82248d5718cc35546ad867618cc35647b188ae028422547af87fe11ca181ce2f060638c23d6c0ab0f4d1eae0dc8d6f1b091bf671786fd1c610f7e1ef81448f531c4c76d47a788862d9422247a585e614fa0dcc6990371077e34c81de83831a640e044f78d3213da0bcc69902f106be34c81ae83871a640e147a3954e29ca132c26502951e862ce8af08857171c215479f865610f23cec3a90b3a164a3cdc33b093600d429d479995d6275c05c47978eae0e321f2c3e5125a2bb23c9c9350dad1e46313863514f519be545892314ed086e494821a8a67398473d850f0e46146429081630cde09fc26283451dfe3bbc37384111d1a14cc3c7c3971cd917ae6b982e9073217aa3c5caa114f1157e2af8561029513862708af089471afc251468f8d1e2b92182c5a90b3a0c1226cc8ef09b11e2671789191c611e163c08ae28ee316a42ce83c88dab158436a470d816e1c341fb46f991de1b0c231451f8a3e3b9a1d8c7d70faa015c2e583b087ff1be457241f983f21dc41ff477d8fbe067a3bdcae50dbe0f5a3bcc6bf0fbe1f420d0c06900ce1c6c0d046d58abe1b52333c6670b8e00d42a2477795de05b42ce87758072103a3b9c7df0d720fe23b8c75f0ccd1cfe034806f0efe1cfc3ab8408855327bc154471d832a1b8a04fc09f0e391dbe3a188410fb6105a3b6caeb0baa01541d8476b8eb60ffa3b4c74f14e51d9e54886648d33364c3428d9082fb1a640be87651a1505f60be8d228ecb345468b8b451a051d8e723874f1c891d865728a8907ad102629b84088eb30f24173cba905cd16ce26d85b28eab2b9454586128ea706b4241842685332ba414c824287b7226c4ea8aab07b5095e12b8ae88b172a942c585ad1071097e4c5825e8e9f0f944948aec8e9b250417344f1925213c23a5c93513a626e2278ca8714e913b627884ed1aca359c6ae8b4b1a9d19fe5778a8905cd14565728a890b21144e11f867e831f063c28a4325864a14520ecc3250a2506e60dc81d88d3305f469245158d321452144c6991dc1) (ReplayFast.packedGroup 6 0x2b9211cc23915d1071e0e3859280a70044029428380d20a0a363c1c70d8d17d62fa8af081d703ac5714671900a2b92272c6710ed505c60b88aea802f003c00b424189ca090434b485394f62e9c53a40c38112030a067c3f5048e033c2e0484d927e19aa096c1b30259116e22d8ae886e724941b9417782ee3a02324c68915161922104c75f04121f4a411c36115e103fe02180fe8b6b2ba42f285b48fff18cc169462b8c6a18ac3f24327954a0c9a012c59d00491fb62ce86908f872bc42ce87c2857f057415f4545975629ca2a0c69305450eee17687a10aa50e061c083ba894b151459b854082ef3a0c2fb817687232bac462842d121e0e421c5c4a507151f16577868901120bcc0e145278276149a11cc2d10bca08e23b6c0850df50c2e19c830a85832bac2ea805503921db215ecaef0e922a240884091857a0244160479d951229da3bacae50e9221dc28a476b8d120cb23adc82706291d362ce87c485af0b5c57242df94a20b7a39ccaf10b521012390c80b07562b8a38ec16708091c3e6818ae319de0eac3ff470d8b7617143524707954a29ea371c141093204ca36cc9e715dd1b4e1cb8e588da319745718ae50d690c5e577814b062e0892080cae1007a04f408046c78b2606e2355c14b05e61c3a126c9cf04991a7674587128cff2bbc18d8776883b24a457683190839013e3758145009e042a33ac19505ba09a224ec7490cfd1086105814704621272139ca890a6e29fa135ca890841007e00f826b04e62bea210c9350d750ece5728a910ef614da0e4cb5b0765014e0e48052883f2bb420f84208bd7350c6af85ea820f2b842ef81068187115c050813b018517d60228ae28ba3197453c459589c21e422c9c7b909aa342c4058d450682208c572456b8672137438e456586721aaa1a2ceff068a19d225bc343096d158e09d87ec879731fc0a183ca88eb2bc426385c9080d117e26d86e288530eac571412d815a1c84096441d8e9e114c20e4217842e10721eccae5151211d21dfc85b15e1083e47686da808b0d64022413195162132022c20f15ca0114270821a808b083c57280451252072a022cae507b2174402281d30a55011657080cd041e2b9443b83d9008a17442ce86c706de0efc38b87e50c6a17d40fa84a902610fee2b185650d49083e1ec859d0ba2133c572820f15ca073c35a420f8b26197435a403b8eea10a201ac03b006a083a141c20b0ed504c602a8283105604c21eccaef15ca21dc3a48a9107b21dec10d84e113da15d45778ae507b217441fd85a90806074c10d89ed13de1b6a1fdcaef15ca0f6443b832d15221d243bd83fb0a6e117c3db83f688bf1c6c43843fb8e9a29d21ecc78109b62b9457788770e9211fc548877b07f60f6436989290a6e1b4440c43fb8cba16521f3c28b0a110ca634e868285af1b7c19442c790ee1d241fb42a9858e0b5a0e2c6e103890a762d483fc81d72b943a183f701d611fa13cc75b0e710746577856b07f60f9c13c404586b21b6402284e104362b920e5ca8b0e6901163c08044833b2a1c4294045833a1b6449480450e6a2a2c57240458ba212a402a80450db20cec57081cb00aa12a4570833b0ba22a1c15484f114f227b431a86db0cce117c0e8870c83972bbc31c831103ea03140e585390e1a1e74050888d053a1c1a0cec88f033a21dc57242a98eae0aa22a1c1950a8521a60e7865f0b251dc638987f71d111b661ac86d90cba2b9435a42e785ce1dc23acc9d70f9e024a386c14b03d201341de46d989b6069c36c85d116a20ff236cc5d110d22b9443b8aef0db221ac548874909360f2452486170e191b66577886b15221d243ac41d181421b620e5c1d103951e6e313879a90db3c1c1a2470f8316150a37fc70f1ded19de33b81468c4b189c33441bb8c4a06ea023c6ff0371011602280470779027e09d809e90d729441fe45f58316153c2fa486982ce0a8a0b8c04d078a05c20e5c1cb0289219e26783fc8e6b29e45d68a7489ff04ec39a445b88b62e1c1ec42eb9c322bac28284ff1c5e38c43c48e27121e1a6c17588659ade070242ec7b910b9172e2e58af090c72b8463781be90c338f428345338f8e0e645724331866214ca42fcae5096a0e643e3485d895e202a42dc4cf0e55131648584c490b30d84206485780ea0352380cd430e0121565758e1b073a0f02429c53714e9112e053844a836b1bb441d416382c606d2428c1f5026d213e31581f10c05213610586ce810302040a244b7896e0e62183c689060d032e06580e08de31d1c71341e59d160792190c1f10de10bbe1778320900b109c23f40c5818a20120e2c427102906ae0d581c485730ae425984bc909705cc1ca47979c7a11da224c3e101d211222bdc7190db615ec3cb4805814e04d23f4c04b00d91f4673d8e8c8f530124179472581561c923a9c7a91df51cfe77b86d51df116b635e87d0802f005c009875289ef01cc39f43938022003c1c941db89ee076a0bcc17903b513ee27b84fa837b05e427d416382c606f20d5c1630355141e2d685068fcf16b473344778b5a39920bec17d0fd107066c581c0882b34843f3408b95ca1054246808b08ee2bb224bc5e5092d1f0e3e18af089b3136457543b1833e0ec22d9c5b315e11be637c8aea8d431c5c35045138a262ba21edca5907b5007e00e801e857b1a1415e47b59256)) (q (ReplayFast.packedGroup 6 0x3524276416998fe050c0b4420b8b9617243e641f78f1a0dfa0d4c4e30a8d060e2b084668303189c0914135868614ca098ca57094502c617d80b103ed02fe37983ff08fd02ce34487ae80672bc40198ae080d31544207403395ca2b8c034853902622bb438c871b04161c5c24783e10da22a9406682790db61acc00086cf04e60be42ed821115de16140b680850826133c2ce8145007600cc10b81f50c0601242198435026901a60988aed01662bac1ac80cd0d9602fc38c871b04161b440c085cb075a0ff4034418181662bac3c28359095222340c040bf8bfe13a4273848d028a031c571869305ca1c12059caa50166133c57781a915c902ce3ae888d02622bb438c871b04162a943c2857d00ae060c1e38a57111a02fc2f380b30f7e05320c1c6cb02622bb438d87190e2e123c1f08aa5019a2b940d48aef0e0208cc2c2867f04aa21420c0c18300ae0602098c71915ca1c6c09841a98e321c6c10581a90d660cba2f8c4870be11ac636881ca813f0324168809e85230324148421795da0f8410b43e980860fa2343cae10dd607d40448726886f172c2e38436816b02d423142bb89c20d42140c8550d62200a119c6d1057502fe52b82330d0e2a943ae80b3017e179c1408a368a832bc432e854088e324a4238476f8da2136c30144bb90061fac3f084ba81971224065474195e2075c158473191321d5c16d409d813a111a394c17d0f721352389c75f0eba189626d8624826324a4098470f84362eb43f2470185f2183410587068df31de45c884a28dd31a1443b82a4843b1d5c10e468f81061a3a36ec75b14ed1b664918732868b1b9c1a246bb9a060eac32546ad8bd6203a076cd390bd5039e07680e70fa502be16f81a28133026405783f8881b208c206454d8a9a153c0fa84a102161abc3d446a98b76171457d46a393ae1a521e1c93f0785140638784b2894f129c3d342bf8f7a2bc20bbc2bf02ed13f657588d314ae1be2226c9350e9e1ab21cac3e1028a06b43b6432b89fa14043f08e2680b30cac3cf805908990e2e3dc8394866703cc23142cd83ea038c19982cc827304ec050813883732ba46be838b03711a363468aea8c97342c40541c1901e07041c58d7a8be3208c2bb4587911a161a1c4c3630711129e31a874f0be2129a2dbc78115c516366ae8d728ab71d443b742bd8dfa200a0f4c1e9077901a657185a915ca0af403440b5816a10da2aac9350ad1107e344841e88d7032457041878c1a080a0b7c16f030d108e576860f08d6108a092c20b024906c63948af0830b05bc0c240e3836215542ad86a481bb0374071452f82ce0a8a071c0e3062914ae1788298893b0b540e780c905660aaa24dc6d10db9120e57682f915121aa4288445387321f1a218c35915d60bb41b0849e868b3bbc28d834484531674114411b88c6046c21842c389c20b0a20bc8ed04990f6e2e384db09350cd6241814503e20c4618883348407189c10143c7907202fc41943af832208da1d6caf10b3a219a173c2df05cd0e7e35e87df03ed034e3a1841680a7034c01b8052837716745784065926a0492031c06500c60e7c0dd43a3906e1a921c5c23f15ca34e4380424d849a2baa0b2c2b302c90d9e1998453088d09d6576848704e909ae0d9888d0485097e29b841884a7094c36b4235884e2b920ffc71b0e3214dc2bd893d083104b629b8a8910a504ae17c860d0e61048e26385c90c720b4c35581f5023f0124085411d86c221a2081cae515121d04081838c821b12ac1d34103903e0c52070c5bf0b9e2bea06cc7e3033d0296263864a81372b84081810500861cea034cae30f022b9443b859d0b522bbc3ba87490c7a0fda033c8ef139e01a449a89c5014a019c4f38aef0d86026a052c067154624d4361809b15de0cbc572406780ce01ac2d38ae2813701a44778af106ca124446989cf0b3a295c2318909021a0f1c1c54097893a2bba034c8ef0e36026c0528069012e2ba4578865d1682124406688d3139e2a8c49a8a7914e603641ac8a5708c5036657889e715de167427088d301b2279c57784e111a62a8c0708af109c2279c577874d074614aa070caed0a5618044a383af075a15f4096897e81b304743484097829e23bc38d809b00d2124457888d3139e24d404b812306be295c37c80d912120f1c4e4811f15da1aec070412395e22ba446989cf154606b45728a5704d61f94484846315de2bb41ac83c70e99025e47780cd0e36026c052806909222bc45748ae1012e234c4e785b714ae1be44848359078e15f406c81b31392048c1528aed0e760382092caa314e504762e5846281c31d3457740d995e20f6c06c4069813623bc4e788d3126a2bc408e83610e362ba432f806914ae1be45708489019a03840528aa3029e15f41ed81b311120364092812b15ca0d9c53c820503fd0476477823481b3029404d88ef11a6273c551893514ae2424231835900d215f43ae88890fa60474571825f0c7a045451b852f0db101a6034806b0e362ba45708097014a026c0e7858d01b2100457286850d45097e377825f12fd194e38982971d11143e1ee865284ef143c39185191cae2bb40c485211006058c3c4837d01aa09da36ecaf10b92136c20344df95e2137c15143c38dba1ba41e14529867614a2387c7b90e1d19f633e8ae28ed717142cc459382fa05fc67744b7896e) (q (ReplayFast.packedGroup 6 0x2b8c00f893f127a0c74446401f95de01cc22c8af115c20b3c235811f01561b8c32c8651003e0a6c146865f00fe023457581cf034a1564248835b021a2bbc2ce8af0821b043423c86c8821b2bbc1da8725021a07d401d81850bc10436577831907f6103a00fc7ff0c660654355859f0112115c00f407395e2062408683991a9e116413a871718fe2b846378143050605cc311846709063564277825510ca076c0398af10b3a2bba039caef08d6172431c8ae105aa047c0398e951dce073c736847518de2b840a18c7f02e6188c6ac8aef04da2bb414b8e591dae1b447988f0704ee20d469c850684eb2b8c43b858680e70b542e48aed0cbe0f74243854d04ea15dc1d7807283132b8c11941518c5a0e9a09cc4a900aa04e208ec1ad030d043622c8aef15e2073c2e4810d05da1e84348410d86a2116414a828d021a1c3c3f28635023a2bc4571804515d631bc1738aef0b9218e41698ae102a23a541368a9b12522a2c3c58f310732353c2358ed7093e12e463f812302e6158c241847b08de09544e4835b1c0a0b2c67782e51a72218c1ab8f070a0e20c441a8188823b2bbc57885c908b2167408e410d92521164577846b15e2073c36883bb15c213ac2a98ae3008a2bac24f82d5093a0aac26682af06be172431383cf021a18e409182cd019e158c02784990b320eba2a9caf10da215bc57744eb95e21164122824703f6133657886d115de16742a942dd85ba15320bdc6ff0a8e05ec31844cb846209ca22cc6b515c50f4e31a86270fc90f3e552833f0fc90ede1db87c684930f3c1e9824887e31bfc2a38afc84ef0cac339828b0b6d062672b839910ca128c1458aed10ee3b9c70c8aeb1cda19cc0c48e0d1cf219fc3478e230ce21d0c13b43a5874a191422c43ed89d6182a1e0c4cb0bd10ebe26683ae85d70fb41f88a748503383c71182808313386473682eb08360a2c70683c103110ae669c82b88683359c1a08d648d1f01d403b85328cff01f404185328033006400d83028cfb2bc454481d314ea122c4f786da8ce738141bf465b95da396414b87c08c633bdc77c86ff0d02291c32241b5908606d20e4caeb095a072433940b591a602d2273c71909cd18be25d8e608c470d5c677460395de2a4445b846881bb03742c8814c8bdf12b44eb85ee8be30e6443245e7900612da2edc60f081d0d16191834486ff38341bf45b98f9620c21bfc4af06fd121632f856e86d30d8424280e4867f2bc426d836884ff09fc783833e85832bac19d84a905811096576831b0c1a109225ecae5108e11fa258c92914fd0d161cc84bc83133b9c25881891cf20a5c1a245b79cf20d162858e8d0e4610441a245938c46186457d44ed8b92029224dca790e6a18d4091447985da12b423c89b88843095469d85ea86e3383424d434780ae13b217cc5cb0a75080e3c087f08377091c34940f19c1e0d1a039c08506e101c60f8820280d301cc07881a709b62bac52b89f311962a943ae8a3700d22a9457280f100d601c4139406980d20be453f406995de06ec034407395d601ac038807308411636247835487bf0f8c1ef45858cb626e22bec4e106a21724578443995d2032421c422b95d208ac5a082a48acf18c4086410795c21a9406481068a8f3bdc5238ef88a6716e41ce8aea89c70cd435d8cf088ef0cec31984a90f590ef668184e2876f10a41d0437f8f2e11dc3f08e2284df18f43eb40918e2e1d2a029c0530289023657280a315c608ca020c26f0ace18ba016c02d0082024404642f58d0a21dc15040a38676131c25280a305e6171c254804b06b20f141de40a3814604cc57487170b6e0dfa099c4c70b8e0d643f640a386b2171c263859d0d222b8457485b7014612a409d8ae5026603341db8ae282672ba409982f510551056044851082db0ffc3a48aef0c1a05b208fc13d023d0cd619a880b082a1d941c541899cae2bb477381888a4f2b943d5839882e733bc0b9450799de10ca252c5c7094913b602a87cc8887189c19d8442858f0b1c57144e987160e82262c4c5084d139e4e78937137102d6176835915d6273c05a40478f96011a0b9c173101610543b2884a89c70a0c68584150d7633c442544d595c633bc1d5885c837b07740de44779c7e11da25bce3f0fcd12ce71f8506896338f43f3432b8e8e0caa257c7471c51128e34d832a89371a6c714448d8b263522005c593001505f60be8d46890705f46a4446782fa002a21ac67d096110ce33e84b286af19f46a243358f7212ba173c7b909a905ce0b984ae835316a42e583fc80c70b9c5774015802a06a202fc05f00c5089e1138334838f071c25b41f783ee2ba210ec77f0439032e1ab80ca82df134c0ea816e87871c441e1441387ba17c21f5c49b15e10d56545848286230d54188418787c2061a1adc52715c1043616c810c80a70d6c02943c787c61db207ec0fd15c10d0603b868e865f31fc0a1834085f7196c42c42e59c0a05a2108c9e70e0d06f627681bc82f31ca46be82111a9205e44078d390bd506f6356817882d32b8c0b4817d0f7213520b4c00b1a72351c27681bd09f617ac6be8ae502d235f457286a118fd05a60b984d50e421a846378168850705cc26a427987d615da12acd4f07321632084c13b01120422037c06f0f0e1cf4141423390ee161c13e86b3154a1b6c01989f314e5085e0be82118016) (ReplayFast.packedGroup 6 0x149224dce0f095d0a56783829483cf3c1c0f342ab90c20aaa249c4b305550a2e14582aa89232184284448789661422174c4b30a15083610682e8890b1f2c174447d897612da1e0c4bb1cc50cbe4018e6281ff03fc570403380662b9202fc65500bd004e1e08af0801b004c0064015865e31fc0a1820c8023004400a41db83b60b3a0dec80f037a0b3a02fc2d900bd0f4634983be8443170c1e882208897071c2fe440183ae075418783df0bca1bec349438395160d1215bc6f90ab605320e2caa70895036e77b8ef90bf60712018c3590b8e12a434983c10802036c0a2805100620e0c15b447b803a006c0c584ec83d312a402a835903d111e657885c9039e131c1a84475951214dc53d446f80561e9a235c9e70e59119e73682970ba5117e736865a8897112c539445b926a2a9c2a2837288b302ac319867488972eac53c444180321a3c3f74435841a35621f1c3e308950846544821088630cec2ea853c88471c5436983fa883b0c7c57744138dde210c381440d8c0e18643b742e385c62bba205c3eb0821101e1368ed487f7130432943eb852e1f421eec48515e108862a485ab04410f4e57884c70c0101260248410879f340c1e740e781ce053205ac693016a06c21a0ce1915d6203c20d86730f2e1eac1a08322879f2b8c67783ab09d10a061408e608663295c3ae825082ab39b470c8aeb0992055419843c183aa137a1b4c3dd0cbe0da21ddcaa108f90b2e76e82ca877338140d743b7858e14741718ee6876b1de40a643a78e2a1a742fb87fd097d0e8e3ae8a570d8a2264128438985ce138a1bec93d09150de649a87a286e724d45538a78868b2a9c1a2433f93ce0cfa1b6caa70cdd0d5e1e08144868b248c53c433f95162a942584321810a0d5216ec1c902c500ce7178e31122e205c019853284eb0e641db426598fe050c13a42078a661d8a0b2c60902c907de214864a83a7074c26d8af083a7007c5748af1039e19742e48350830329c44f789ed087e26e20bbc45d02c20bfa0aac5f70df900ce1098032821b33bc19a40cd8fde05dc3a940bf901a05542684091887e19da024c2650ba50116306842e806721043ee401f8092007c57585f4803f012400f80330e2e2bc448f80bf15de0114024801f00660dcc4e9871715e2247c04885850cba07dc3e74091817e2bbc57884cf0776007c01987bb0121011610d84e103a6167421885c9080500ce578804900662bac0228ae28067007c024891f019a072c57880490066007c48f86b1019900ce00f8049019a273c05f8aef0f76247c57884cf077600cc4dc40cd95c603340d982d50a61033657885c9017e2bbc2638049003e1674066810d07d60f4c0c0813b0ac6042c220820708bd033600f89cf15e2012448f80cd03a60b72024c04915c50b760668378809302fc5778049098e2bc2024c049017e2bbc57887a10b9221dc16e801f13a61c5c49a8378809302fc5778af1098e167405f8aef15da0c6c00f893502561ad4247887700921f14288404985aa11ac024431d8b3a0db218cce750d1e1fd216fc1c903550af676d82bc85bb073c0b3845a859f381425141e19d120782166c5231df90a26144851a85970a2477842c78dce146a15ec6e71de10aee73d8e8e855739e4286429f9cf23a3a14dc46709dd002e00584ee83bb077427742959e621482146cf31053d0726798837c82bf0044343407d80ea01f2006c00d0641018e2ce806282a317140a840ef82be2bba030c9d7039100b6077802c802b0fcc00a405f80c2017a0c4c651031109de33d8af0826704cc5784275841a10d212ec1670575083619a8356809304f4024810a83ff0a2c28541ed857a39820e2c5610689057e45d8a49079103ae05b859101d60532086caa70db101f603e81c48207022421140e18dfe151c0af84d0817f2bc400f85c901c22a2449a855510a6122c33e89ef0db60d942018ae30b5216243c080be81c3038432e86b515c503e616f840281c30cfc57181cf0d6902fe3db82c6811b03e4130401f803e2bc42638aef15c61d2443b84db1512138453d8569127e24f42ba83150206206436d831c80e70c6c1c4406f806e07aa00fcaf10b92007c22c81cf06a1013e575842d174207b200fcae3003e2bc422c865d10ee07fc2c3404181c6013a017c77b028d007e22c8073059e2bbc2358af1003e1c5c57080ab0506047c3718539008215ac3ff8633032a179435585430b3e19d409d854b005e177c17e4041803e00cc38c871b15c60974359806e803f007c3508ae2803f116403982cf15de11ac5788ae1003e2bb4315804107760384578845915de01041dd8073003e2bb43158283059e02ac2358ae10dc6023457581cf0e1e08fc1dc849d15c60abc206859d012612b42f78725021a16fc10681e3074609a42058847017d04365788459039e0d42070c1230a8613fc16e8828808301cc00f8aed12522a2c578845915c22bbc167846b0da20a342e88ae3093604ec1a688270ea9007e578845915de2b8400f807308260eec167846b091e0c6c02084ff0112115c25683e51371010602085cf04ed01065708af1003e01cc22c8aef0312123c2ce807f059e02ac23586e3023e073c13a83b9055e09dc2df80e101d21884020860f0296107408642838b9e159a13bc59d039e101a13acaef039e08ec39541898b3618442498164803f))))) (q (q (q (ReplayFast.packedGroup 6 0x39641578287078e07ec0b7834108ce1044163829502c6072425782bd0e2a39d408187f4817b19cc2338411058e0a540b181c9095e0af438a8e750fea1a3c33f8109084e05742a787030a660c7405e86128113123c044845706aa0f9453c41038e3e040c1814055954e1e7201cc3e7042d00d601c805515e2172406482d5039e04e419d83d303d22bbc0c5803502922a242ca8430829317240c580350b5d00e60e9803902922bbc22d4195882214c20a4caf1003a069423c86590192073c00f8539098e17242ce840306be179411682af098e06240ca85390b9218cc03f8357029205aa10bc7230ba60b8a0d2caf1091e00e40e98935003a39640648aa708b62bbc263859d063615b401d8d39034a2bc40e9845b15de062400f8d7d055e353c1cc81dd19de05fc0be8255101e076c70c8af11dce131c136847907ba196422d83731d2a3b5c18e854b0e3e13542d287ab0de219cc2058e050bf906961ad8101062d00e6571801d01922bc40e7801f007215ac141807f0a7216d42f2872f028a1944116845902d60abc4238149083900e60e982971cda3b9c00e8e5901922bc400f8d7d1a9e0e640d2865f1d2a00e427084c70ad2087476a8231029e1cbc17383c71a720a6c0be828704aa203c0ed83e70e46123c10b403995e2069432f8e950732353c0e982971cda3b9c00e8e590192007c6be8039091e34e40ee823b15e2073c00f80c91a72074c00e81a50072197c2e48ee71cb235f431c859d0806381408481be84773b54173817d04aa203c0ed83e70e46085e1ad810109aa20342d2828d041b1eac29241bf8732353c0ee8e95052e39b470c8cef02fe05f412a880f03b6106c1f382dd0bfa1eac26a85a48213123c717830306f6042201ccaf10cbe3a5432886590732353c0e982971cda38645758ee71cb2007c6be8685050e0abc67783c71a7205fc0ee817d04aa203c0ed83e70a720c3c0a281910ae20ffc0a485af15de3b5401c8a89061a193c28a8723108e0c8c061873f051a104423387971c0a106a0a4c48f0b9218e42ce831b075e166427984f9093211440a484150f6506961cc8d4f03a60a5c7368e191dce007472c8af1039e007c6be84390d0a34e467781dd02fe05f412a880f03b60f9c0d284c715de3b543a48a89061a193c2c888470a66030c39f8e0506d2106c74a8526834b2bc40e785c906a100760e9892915161cd400e4041887e1d6200ec4350a9a2a2c4948af10ba2074c545892915e229d427085c901920b5431a801d0cd204e419d818b03d100760e98a8b12522bc453a865f1d2a0a5c7368cef02fe31bc26a84831dce2b8c1d5801f1afa2bac70c801d138e27244ab8e0507322a8454d8d390c2e00cc3aa82710bd606f44138819103e175c4078d4f14a6106c2d284910f5617f42f3846708220c9420387151cea0cbc3b187c7074206fc362884d13ae1f643bf85a70f9e0cca00ecaeb03a62a2c4948af114ea18d4270865f19de05fc26a821709062b8c06482d5039e007c0d2843315de122c4f7825903a624a45758af10cbe06945458a750c6a1384328865918de0b540a1801f1afa122c4f7843f18fe083440781db003a08ec11e85430ad6010212cc22d0d0a199418682d70b4220fc3e785a70e7612e45268a4f04b1153657881cf0b9224a42b48350886b074c1c1443395e2172408f82ed0f42100a08fc4811386048c25686ae803b032416a81d3151624a45788a7513de2bac32f81a5091610fc08f8c7f050e386431a8e95052e39b46378ee70286007c6be8d4f073210d43d586f10a8a123c1ad8123101a34e476a84330e461f1c00e828c8a9317f4205c30b0e461fd4205828c8a8f28fc2ad450b899e06c2146c7d5058e0a32214c29f1cea10a428542dd852e39b42f3846708220c943fa82dc8a8b386437884d6803b12ec00e45318ff2101a293c7970a131c8c28442e38a320b8a16fc2bd05bd142628c846705c70a54208850902c50b7673a8715080d09d6140827485130a24146c4af051a0b7216fc2df04da0b8a0f0c1e103551496339801c842b226c10a452388221dc40d54407903a147414a840702c509263fa82490501148638a81aa85bf0a2416f44939cae0a0473a82bb0822063c28d81ab903a147414a81ab080f072425784b3080e17ca0f6ce19083617f433984930e46146414a81ab039212bc3ea81ed0821142628481c88a37395c1408e7509bd0b7e14a84af05bd13a669c84e915c9143677d840705990e0657584a908860cec1c088068a171fd41a587fa8a131f5425744e9885213a2086c10d091905ce0b9848c83db174c14f8e811d0617dc73a899d03d913fe191877089fb16e429344ef9cda0a5c26b839d0921137e72b84de89db1a643fa44eb95d6273c27e44d79c32121c70285fc897738643fd84ba87e703c4317431189ae0fcc18842e985d21e3c24944e99cda1a7425f83990771089e1228247044d137e26f807b074d0a0670c828089c71b143ae87d289bf395c576871510ae0e9e70c83a715d513362f981631df609fa06dc5f30966079c0b1827f1df60b3406d87c08977381423e44b79c0a0f02185c29705d101362ea804c80c3109c0a6875110790136026806082bf0fcc185401d88ce1042003c1c7026a383c003400f803a003c0af44b39e0221b2146ceff051912be77f886c893f3b74775449d9db6) (ReplayFast.packedGroup 6 0x203c1678e570732353c03d8673051633bc0a18e951dae1c8c72b83990756353c4258d3907421f1c1408aef04da3b5c552817304aa203c3398e6d1c322bb45458e95096228842ad853318de10a41dc841109820b1c577826d1dae39b472b8d3909d20ee415e84bf095e079c0b1827f1df61274702815480a301441c940b1829a18f40584165892a16c43268164827b1f7c2d640d981de18f2036c13d03b9012e69c81b70b7100f601e83c5009604f4036829301b107d637a85d883d30bc432e851304ae1d9c0eb8689092d077601e83c50fd1076e1cd84a482d331fc0a184b4818f0c440638226805b06cc44c863f005a08aa01ace1902d20b3c00e8cef02fe1aec1cc8e5715d639b46be8e951a060d442e285bb054200fc159845d1a720f9c2d280350e461eac2e983cf08221f1c3ea851b0a3a036a0afc35f02bd031e0dd80c6805b00b400641d38ebe029200cc0190d1e04e20e7ce5706fe17f40e5ce5715da174c14f831901a905be5788d7d101e34e420d84fd02dd0726736841b052e17f42438ed515de057422082dc82932bbc76b826d003d0316270872f0f2211bc1e340ad89520324406873f027a012c4218293018a04bc39780ad02921c0a0dac0a1094e1ec2092c1b5024a044a0e2ce59052e39b42fe87f51cea1c5415e84af03ce058c13f8efb093a0ae422f41918ebe0be203dcd7d032101de041807b00ee226403041af8b8e0dda0cac0470bf906463d5808080932264320401985d239b409c801f003201220bec45308f905c62e5825082df3b9c051826d027238642fe41619516185a09cce6d0bce0aac00f841108ce0a7c72b87f682433b5c577826d0e460b1c7368d7d1a0633bc0bf8ae30756192c3ea84af03ce058c13f8efb0be61c5473a87f50bfa1eac69c85a480170e646a7800b02fe192c241842109f6203c25184870e46146442583a10f8e11f42e984110faa12bc0f3816304fe3bec2f98715024239d2091c3991a9e002c0bf864b0906108427d880f0946121c00f84110ba611f4637885e82430f0463781ae823f39b414b87f2823710441fd81aa8217075c0ea839481030ef46818ae319de0eac425843c809b05fc3258d390b4900e62e98411003f1c8c146401d83a600745768af1039e05f400f865f0afa13c200fcae3019205f400e8aed18de34e40e9821115e2116c0e58a8b0c2e24a408585d115362a8431a873713de15a40408ed51cda0b947738e950732395c00f8d7d00720bb467783350bd6203c70284a3023e062c01987cf18fe099436f814305aa1eac3aa804d06fe209c70c828b1a9e17f439185070fea1f1c73a851b053e048201cccef03a600740be821115e2116c040810b15da2a2c49485d10e9218547028c6f1a72072c30b8a9b154218d42b48ed51cda0b947738e950732395c00f8d7d066a17ac40784a30072099416a82c10f5600cc1bf828b0e46013470c85fd0fea046a090c411080d047e57885c91dce2bac70d8171073a0cec090841b0cce353c3cb84610b4a0a2c2e987ab0e46065208dce75053e1044203828d0e2a17dc39f404d8b920cec09c866703d100e65788a8b1252174455086350e6e27bc108856906fa116c7368ee71d2a12040c5843f138e27245758e1b01260fc41ce833b009a106c3cb866708c200e2085caf1039e17241a8801d15da24a42b4408183a62bc40e7817d0422172400e8aed12522a2c263847907a605bc23d86590e6e174457582ed06c60d7c5028635154212e406482d303160b540fa811f0246042c4e486af00ae12b424c81c502c2046c19e852d0a76177c0c8808105f907162eb830d069a0f620becaf115de05f432f84c70add05f657180c919de34e40bf817d15e2073c57781d3003a2bb454584c70c0238641728929038a174454d8aeb0c2e2a8401985050b3a01942e4840305da0dcc31a8e0504da3b9c73686511d2a3b5c72b801f1afa07241f38723051a10442e987970836203c19a85ea83970b9c0be41c988f63a04741853508c21814232863704420aa44a4811e838b11e457741a5882217dc290418b8f6a24a4544873706fa27bc020409d88ae02720b7c22915e105ae49a81c482bb39b41f3837f0a11052641d81258c6a1da205ec6a3028e169c32340b3857a09b414440659252072a029c7491c5e38c440b86fd122e014a027c35501660d7201accef02fe19cc3d581f70b4900765718035003a2bc400f804f03a6032403f806509c2123c29c80bc82132a24235404f803a00d40e9821115de1d7449a8735150a2a0c02781d3006a0194270821115de2bc40e78600809f2bac2758a57139e08544698125043e1f244448463009e163c17687a106360dba00ec03503a6007410840538426145200ecaef15e20074189803503a6042427084d30e0e123c190805282132bbc00e8af1039e180200ecaef15e2007403f810916de01cc1d4410995e2007c00e807f0192123c29c80bd839e0c3c2f28145045a11640b58685108e0ffc23983150d120d5200ecaef006a074c13e8af1003a13843838327029e0ea4042858c803b2bc40e78aef0b3a1724201847904da0e646a7801d1a7207741b48e9503a600d45528e191dae0a5c7368e590192007c6be8cef02fe05f412a880f03b60f9c3918e0509aa16943d585fd017a2bc432c8aef04da0da474a831b091e062476b82971cda)) (q (ReplayFast.packedGroup 6 0xa740b3830507f2289436640278266171c15885b30026059c2d485a309b6171c3a4835901922bb400e84a90e2618941ed833b00be1e6c0cc80e301de066c31e809507620fdc15a81b305fa1ba43578027011d00f6055884f0dc6078a014c05d02662bba003cae31afa00746818c7f02e60ef402e8029007a001c69c85eb101e12a4148809f101a0eac1ce814305ca3a54677884b09fa0cac69c83ab15da2bc42388ee7014631bc76a8135093604e470280f0800f2bb44948a8b15e201642e88a9b154218d41c782e5003a340c63f817304aa203c1cc8d4f08e202043d5832b19de212c0998ed506763b9c3a483ab095201441ce81431d2a34e430a83a118de1f1c003849b0bce006477c86ff015a27ec100844505590166172801d1a0631fc0b98255101e0e646a78aed15e211c404087ab065633bc42581331daa3b9c1d58e6d00a20e740a18e571d2a34e41d08c6f0f8e001c24d85e705d21fd400c87231cea02b415d81a4807b01740998aee8053017400e8aed15162b8c0148aef0e9200b657887130cba12a402883590192171c2d9833b09b6110c31380130a5e15041c081cd066e07c402c803d0142069c0a580630ccd00a657887130cba12a41ac80c9099e167418880c702ca0f340d8871d0d2600342e585bd0b9a07540538029005a186c1a386a5025d01765718aed00ba0e0c6be8af1017e0174064865d04ae144c0b3806715da24a457589cf0211019e5768397003a31fc1de8d0302e634e42f581bd1cae203c1d58af119de212c27e867303fe3a5476b872315de059c0a18a8b0c2e055c0688aa715d6273c494875d04fa01a4033813103ea051a068cee701a231bc09a410995160074553861702ae0c7c410882510361df42ec40d18a6609b470c82810fa2104416387d5095e079c0b1827f1df617cc38a84c11c0a1d8a05fc2e51afa00746818c7f02e6095440782cf15da24a45458af100ba2a9c2e883991a9e0eac1cb83bd0286395c74a8d390b4a1eac33981ff017e2bb402e839705ca35f400e8d0318fe05cc12a880f059e395c1cc83bd1a9e34e42d287ab0ce607fc5538413075638640a18e9519de212c1d087c705021f44208832501a20e6469c8d4f0756340c63783b881a3130438a80d118de0cfc77380b5103a147408483ab1c32395c5768e951a0617ec2998e0502e9042625781e702c609fc77d85f31daa2bb46378aa708260e646a783ab1516395c74a8d030f2638144fe81750ab614ca068caef1dae09b4163807a817f31bc28087c7050202fc3e8810908220c9477381ab0e2a13041dc8cee817f3b5c3918aed06da24a45458af1154e174420983971c32395c14087d10822052477382df14421c54702855b040e130205ac2cb093e147425981e702c6143413f407b84da2bc426d8aed12522a2c55385d108262bac4e783971cae130438a82bd095e079c0b1827f1df617cc7738a5704fa01a4033814702a61b7c37a815f0c6e02d42ec405d95c635f400e8d0318fe05cc1de807b1a7217ac40781bd1cda395c1d5805d02aa31bc1e584fd0ce60a2c0db8af10ca219643a480c915da24a4545861509e217445508a9b104e1d6c3aa830d11020d3409d813f017e05dc06841b79cda35f40aa805d19de007463f83bd1a0605cc69c85eb037a395c40783ab109613f4339828b02862bb474a84711dce31bc09a8e05092505560aa8ed715de017400e83ab1afa340c63f8173077a2bc403d8d390bd606f470c8aeb15da24a45458e950c2e17440328aa1153600cc63783cb1c0a05ba0aac05d003a35f463f81431d2a33bc70c8d0302e60ef469c85eb101e0eac42584fd0de2395c33981bd02aa31bc09a41839dce05220aaced71cda395c145872315de09b470c8aed0ff60a0400c8e751dce0aec20882df1c0a137a02ec07b0156032416886e315e22bac576865d04ae08fc289820502ce075c162815515e22a2c32e82d1019208fc37487490ef6136c102825703ae213c0f882c502ce02ac31984f703d211fc000835f06721594410881b028e111c25586c300ba0bdc10583fc82ab007457884db047e197442781f105660b4406486e901561b8c5758aed15de057c30e84970d521a241d685670b32078c577859d0eaa070c410881b06ea067c3f1826680f701ec57140d195da11c477387491c322bac4948a8b1cae3a542e98411064a101c38a8e75003e3b5450181550dc2210c0688e05102a27242fe887f09d9055670c8aeb1cae1bf43fa8e050bf901ee0ee81b71dce39b41728d7d003a340c63f817304aa203c1678e570732353c03d8673051633bc42583ab02862bb474a8d39074231bc3e383b90502130425f82bb09d20794192881d0a3a060c0db8ee71cae00741cc8d4f18fe01ec6be83ab1a0633bc4258d3907421f1c140817304aa203c339814315da31bc1dc84c1057639b425f81e505ca0b3c14583251d2a13a440e851d1516185c13684af03ce058c13f8efb093e38140aa41839daa17cc25981e702c609fc77d82cd1dee3be42fd818283bb06dc7738e6d05ca35f400e8d0318fe05cc12a880f059e395c1cc8d4f00f619cc1458cef10960eac5768a8b1d2a2bbc76b826d0e46146469c861707421f1c1408e75057610443ea84af03ce058c13f8efb0be638141d341b795da0cfc5768a8b003a185c73682e51afa340c63f817304aa) (q (ReplayFast.packedGroup 6 0xe2c407843d09461eac1bf803d0f6a13dc3e789d70e922bc42d981810b5219b4020403d806a012407b803d01aa07fc02386ed0dc2044c421881515422a6c43f88810749006670d8505009a0164677813302fe3b5435d8e05091a0954407841b0f2e01742468255101e106c2388ee70732353c2ee85fb00320e2c0ca405d80ba1f7c02f837d028e02642b480ae80bf13dc3da837d0121017676a84711dce1d2454580d5007207fc37686e10226210c40a8aa7154221fc4408e6d0ba6104400f86ff02f620b200bc01b000e2bb45788aeb002e1b440c540178192005a01cced508e23b9c3a48929151603540a681ff007239b44e986f7154e0db40fe84e112fe02bc07a405995161ed43a4804d15e20d6427b8899026601643a488991516279c3ae839f03e6162a02cc5b309b616a434186c10c8601643b981250299016607783da809b2bc427b81330b8e00d2023c0391cda00fe37b8aa70bb100f63e78929027a024447d89ed0e1500e606a8681007100d60b38783065100a600e862709b6000430188b70af21a4c236863d019e0cf43eb86d50a7d005e1728d7d003a340c5768007003613dc575810d04aa203c167838911321b141988ee70f6a1f3c4eb83991a9e0eac4948e95002e3b54702803f002e001c57687b5003a006c27b8aeb0f9e275c4948035009200a400e8aeb000e005c01a804900362bb43da84f70f9e275c0c086c50e9222645458af1007a2a2c30b403d8f32011c2d4866d022200f2023c007003a226457586c506623b9c00b8ed51d2a395c6be8d0315da006c0868255101e0e641d583891a9e33bc1c5843d0f5619cc17282cf1c321d245458e05083617f41748723006a012473681cf08221f5428e80f715e2136c2e58a590d220d441af86930376003469c8615010e0f3c44087c705fe146c06d403f807e0124677838b087a1eac0148e190bfa395c3398aeb15da39b40f681cf05163bdc77c8411064a15840d5853509fd00fe00d8aed000e1ed400e8e051daa0b946be8d0309ee2bac0868255101e0b3c44c86c506623b9c3e78e190732353c1d58e571d2a1e0c2d38537021e180c7368cef009a1eac33985fd03da0a2c77b85fb0e4615840e785350646148a01ec091029900d65788007003a226457586c50662136c00d874915da1ed47028ed51afa13dc0868255101e3b9c3e78d4f02ce1e0c2d386830002043c39c803506c606b200bc007003a226457586c515da1ed400d84f70f9e275c4948017007a012401f80291cd900fe6be8399003a0eac0038aeb0712353c6818cef071610f43d588990d8a0cc400b8e051cae043412a880f0ce60b941678ee71d2a0a2c24987c71a720e8201ecaf1098e007427b87491516059c3c1835108ea172c2c0863504a20cf440f853f0aa2178c3ca8314802f001c57687b5003a006c27b8aeb0f9e275c4948017009200a400e800711322bac3628aed0f6a006c4eb84f70f9e005c07b80491cae35f4681810d04aa203c1cc83ab0712353c677838b087a1eac3398af10662131c17282cf1dce38643a48a8b1d2a39b40af828b1a72185c30a83cf0f3214cc3e385cb14b238141a881cf0a361d8c34981bb08220c9405a84bf001a1324043888105fd00a637b8aa70826043c04885d8802f2bc444c86c5098e16740b3871d06a20d8c1af85cb0b0206b43138251067a1d7c29f84f909ea005c038401b95de04cc0648aef1afa00746818cef02fe1aec2468255101e0e646a78aed1516001c1d58ed711322bac36283311dce09b417282cf00362bc474a86d106e638141c58047004d006e1728d7d003a340c677817f0d76123412a880f059e001c44c8aeb0d8a0cc47738aed0732353c1d58a8b00520b946be801d19de05fc35d848d04aa203c1678af115de001c44c8aeb0d8a0cc426389d715da1ed41cc8d4f12522a2c72b8e9500362bbc0b28cef15e2226457586c50662131c77389d71c3216741d58d7d1a06059c3bf871d0b4e0d443e7836306be172c2dd85c50b0201340d68251049a0b843d5803f1cda19cc38f845d0516174c70284110241006e024801b0e621bdc553841305b61f3c2ec875f0f32000c04885cb00020d4405280cf0d25006e575804919de05fc35d8af115de226436283311dce38646a78e5715da35f474a8e6d1a72185c2d285330f5619cc1458e05039e104409085f70a6a035400d813d0fbe172c0e987d680530e2c21e87ab068a123412a880f15de09b476b8e951c0a009e70c841b1cae2bb433985fd0031001e5718aed000e0e0c6be801d1a0631fc0b983bd15e2009c69c85eb101e0b4402e809f00521d241d58aed000e0e5c1ac80c9028624a472b82e51d2a197412b823f0a2633bc0b386e9109613f4195803d1daa016401e8af1004e032432e82d1047e1ba412b81670a2600a43a48aed1516279c0f98a8b003a05840ab831f103602c202ccee70b6616a415a80b718de1f8c09a806d1c0a126c07883f3101a0dfc17487d10e46104428c87d5095e079c0b1827f019a130440889cf021100f6578802701921974168823f058a081402e805106b2133c1e685bd0b9a00f2013caed000e0e0c0038aa7003a104c576892915162bc42e8802900ba0d640138af106b201642e383cc80b31d742a38aed1516279c553841312522bc42e8874903e618f40a68af106b2171c15885b309b6) (ReplayFast.packedGroup 6 0xc1ac8aed12522a2c2ce82c30e6d006e001813315dd006657680191516185a00cc01d000e006c00181331c0a00d46818cef02fe1aec246839d05ca006470d850507562bb472b8d7d1d2a009c041807907161214407841b0f2e00e2013c0070036000c0138133006a2bb400b8af106b200a42e3801312522a2c02385a9015e0afc01e84dd03ae0bc42f2801d0c7a22643ce8635105e209c19d87d7061a1af4152814d04b6034c525853c808f007431e80070036000c0998aed002e2bc41ac80290e920fe401fc7490f6a226427b86830d821ae4321814c806b009c001813315da2bc400d84db015e00fc01a80170dc22a2c3328512807f1d2454580ef07b500d60018017003604cc578835915da00a426d80af0c7a0ad4289402995e2171c00987491516059c3bf80350a5e1b7c26e86650a55009e00d8aed1516279c3838aed004e006c4f38a8b0e92000c00b800715e208fc014803f0b52018c0d38161151607cc00e827d0c7a07441fc839f0d7206cc34182a702a6075c0ea82ee807f000c57883590b6500a60018af106b2059c15840278266000a00dc00302662bba00ccaed0032086c578803f0b522bb4001801b004e04cc47788f50e92001c3628017151613844f385370786171c014825d0c6619a40d780d9041100fe57680030032006c01388ed11de1d245788017151600f453d80290346059c0eb872f02a61024417403d89c2068a013c01b0e92001c5788003002e2bb44948027026600a40b3803d0b5215cc0238305012e19b40d3803f00ea0f0c0258633067607e201fc00315e2006c0138029007a16a42b98167008e04cc57687491516044431e803e8097275c1ac843f028e19e432b868b0086198c0ed8386808f2bb400389d713de27b421f8092807f005c00e8af1000e000c44c819f0ebe18cc334403d802e2bc400183590b8e004c0d184dd05e200a40eb85e500362bb42708749003224a454582d10dd21b72014caf100060d642e380130266006c3a4801715da2a2c15f835109c21374088866d05e20a64342877b0b4e03aa013c01b000e275c576827d0aae10fc049401b800604cc5774019800e2bc40018359026600642e384db056216cc3a08013015e14bc577874913ae1b145768a8b0c4a0f6c3af80ef071a006c47a87cf04120f0c31e401b95de1d241ac892903020c1404b866d034e10fc4038679019e1a2c2af401995da001c001813315de1d2454589e703e6007413e8a5715e20d6400c87cf078618f427181670561006613e8aed15de155c21f89d70125000e0038aed15e22bac00186d10316001c5758aed00062bc4368801d0d8a005c4948a8b15de167400c82ed043613842e886910b96006a00cc01d000e2bb400183891a0604346be8af11a7217ac0de880f15de00641368ee71c0a3b5c36883ab1d2a0e0c01384fd071633ba00dc899105e094200ccaeb13ae1a5413e868d0081000e0038aeb13ae00743628e19002e0eac57689291516395c6be82e51d2a340c3da83a31dce000c27b87cf0712043402e8029003a001c00b8aeb0d8a2bb43da800309ee1f3c00d83a3003201640248389073238641d58e571afa0b9474a8d030a6600f42828cef1c0a14cc7738aeb13ae38644948d7d01aa00fc0ff8e6d0ba6104419281ab0e2a39d43fa85fd00961eaa014ced51c0a00a45788aed000e005c27b87b50e92059c3c185a70d0600042d4827706c6179416882a68053012429985050052016406a803f1cda0f9c023879719de106c1c58485101d00a600e88990f6a2bac27b87cf0d8a1e642e580490e92275c4948a8b15e2060426d835100be0534014809080bf22ec184808d08d1017630b8aec80b322643ef80910fae01ac417847480072bb45458617003a340c5788aed000e2bbc57580170d8a1ed444c83a3003204341c480490036131c2ce8ed71c320eac6be82e51d2a14cc2828059000604f43ef85cb0e8a1f5c1a88cef06c60d7c3af81d5071605142f282f1046e121417986330b8214ec21d8e0502dd016670c82e5003a2bac02485330a0a340c576810d07120e8c77389d7075624a472b8e9501aa00fc73683e7029210442e9879719de0e2c242880f1c0a106a026c87f11020d4a01ec01d1cae340c0868389075633bc1c58485101e19cc69c84fc80332bc4263859d0b4e1c7400c800106c6179200dcaf115d6007400383a3098e167444c8aed0f6a1b1400b8a8b047e006402480f70c2e006c5c5873d0f9e1e642e58a590e8a0d441b1835f03aa051401e82f1028a08fc57689291516125c0f880a90d12022c02680c08037007457586c5113203dc0248af10b3a01640ac87570602067c52c87450fbe0d8c1af801b03f5016657687b515d61f3c00e86c5113203dc0248af10746131c2ce87990b9629643a2835106c60d7c0ea8693007a006a026c83f108a080201ec0030fbe1f5c3af80cf0149006e57689291516125c3448087060e030444087088033059c16882a6802f001c57689291516395c5788d7d05ca00743da889900361d2400b835900321b445a0838f0ba20cfc0ce84e1058618d43c186c10b3a16a409281af0cd203bc3af826e80330e7427b874911321ed41d5892915e23a54681801915e20d6427b874911321ed41cc8d4f075624a45458e951a061b144eb83311dce04cc2e38389021a3b5467782551c0a)))) (q (q (ReplayFast.packedGroup 6 0x2a9c16783bf080a0a8c13186f11a72198476a85a30b8a00242998e050bfa179c1858723008e07ac01b8385002206b2023c32d07b2220443f8c6f079e1f1c3b184b707d6104402586bf0df20cc477387d5076e011c2d38143059219ac0708c7f095e130c0f384230999012e57589cf046a1314462842d061e015c1c981ac808f105c575403f80fe0c3c349403995c61d245448935000e000c57882b3055e2a9c332830d0ba2211c0b5803515e2136c3448685091e09dc15187390b2e17141278043020a050438680e30b26181c22a822e806b0c3c085402795de1dac2ed86a880172bc414c807f061a1cbc410817106a1001e0058aeb05da001c35189d715e20d7c1b1801d1a0633bc0bf8ae30756192c0018d7d09ee0eec1c58039006a059c0ea869300920f7c03f803f05da001c57589d7001600e40138034807f0df40208e05003100e6544816b03021e4a01ac2e51afa007457183ab1a0633bc0bf864b091a001c0058aeb0716121440782cf07463b9c1dd84f705da1a8c4eb86c515e20d7c1b18e1900063a5401a8aeb09ee22643a48a890d8a2bc41af836305da19740d684db06a20a8417a831f0b22172c3cc82510f06207c265403586fa10fc05e80410b4e26e40218e051cb201243a780190bca18cc03f80ab03f61cbc1b380350d2e064c247831b0bf206141f6838702960f542154035839234e427e40199cda0b9400e83ab091a121440782cf052e39641f38e1908362bac1d18ee711320e642478e951a9e10f43d585fd03920b742fc853300a62a6c089400b800e2bc41af80031afa002c5a08693010a2bbc18d8af106be0d8c2478035126a2a9c2b6811d07061442005c01d00062b8c0038aef00160c6c76b8aeb15e22d7470c8d0319de05fc1d5864b091a35f417283a31dce131c1368019126a0e0c55386f71cb215b403b803b06460e2c2828485101e386457183ab1afa3a5469c84fd0de219cc702854880332bc45778007098e000c005835f06c62d742478d7d0032179403f863303f6064c34b83ff005100d65778af106be0d8c08e807f003100a62f282d1003602ac1348685108e013c18a4019803a2b8c6818cef02fe0eac325848d05ca353c12a880f059e0a5c7368aeb15c60e8c77383991c32340c677817f0756192c74a8d390b4a1eac37885450292381420885fd08ce0f3c0be400b95e20d7c1b1865d0239001e6778ae3000635f4003800b004e2bc41af8693010a0b9400e83ab1a0605fc325848d18fe212c242880f059e050c74a8399042205ac7738e6d18de0a5c20086c70a8a353c00c400b8016001c1728d7d003a2b8c1d58d0319de05fc325848d18fe212c242880f059e050c578835f06c6000c74a8399042205ac7738e6d18de0a5c36385450032353c2f282d10c66006c03f80ab063e07ec423819304d1009e0018af106be042a00cce1902fe192c2468c7f10961214407814318de1b1c378885f09761fec2338411031e101c08f84b71a720ee2005cae3000e1d245448c7f15e20d7c1b18aeb000635f400e865d035a095c15082a705ea14543b08157063e06cc2998847001624d44e783650dae15a405d89ed06a214dc2d38018801700746818cef10962b8c1d5817f0c9634e427e8e19091a121440786f11a9e0e841cc87c709760b9416787fb06162bc432e835f06c606b417a87490ec21a2428a848f1d2a39b423383e10186104439f818f004e0a5c00e8d0310960eac0bf864b1a7213f46a783a107321f1c3fd848d090a203c3788af106be0d8c32e81431d2a0cfc773811d1daa38140054027884a3b541638e05038900662e584d8800f35f4578835f0006001c3498029010a123c00c8935154e0d5453c401980fe009a003caf10032160c32c800700062bbc0c4831b1dae0b946be801d15c60eac6818cef02fe192c2468c7f1096121440782cf02862d7470c848f1d2a00d415782871a7213f43788039126a0e0c553856d1cb231bc01d8673026a1fec140830b07d61c8c20880b307f6381408187628073386400e8ae30756340c677817f0c96123463f884b090a203c69c84fd0de21a1417282cf02862bc401384ef0d3e07ec01c8a8b0fca21243ad40399cb219cc00b8c6f026900d657880190b06001c0018aef063635f41af836316ba123c00d8027126a2a9c2b6835b02020892014c35f0215009e70c801d15c60eac6818cef02fe192c2468c7f1096121440783991a9e02043d586f105ca0b3c0a18e951cda0a5c70285450bfa009c7368ed715de0194773826d0245009e72c86731a72077c00b401b8bca202200cc00700062bbc18d8ed705ca35f400e8ae30756340c677817f0c96123463f884b090a203c167814315e20d7c1b18b5d1c323a5411c8d4f073202043d586f11a720e843e384bb0ff60c2c3918017126a0e0c55383791cb215b42708c6f0502103c1a883b907d6147c08d40179dae3a543918aef08ce1044059811f050239640328182800f2bc40018aef06be0d8c32e811c80072b8c57680031516185a001c01b15e200645a08003002e2bb44948a8b004e00a4003873715da171c3a483591516138407c80ef06761292003c01915da24a4545873715e2000c2e3801d000e006c013801916820d6457684e101f21ed44f6863d0e92169c1fc803e8053006c57880190da22bb449489e71001009e57880191682) (ReplayFast.packedGroup 6 0x171c1ac801300a203240998aef091e12a419d830f00620f7c04283c7014e026c14786e3027e054417b80e90c3e113a00dc4a906760c3c0188085014e0f8c3d384550c6a18b453d84e1007a097405785a30b2e1a9404d4019800e2bc40288143073204cc5778ed51dce0e7400e8d0319de05fc57183ab0c9612340018d7d05ca3a5422d847709520cec6a78255036a203c00d8af1000e000c0998aef08b601442548a89067603146be801d1a0633bc0bf8ae30756192c246847704aa203c0da8d4f07323b54773839d05ca2264092873f0032340c0bf83ab0c9634e42d240198f560cac7028018803731fc05680810f560cac70283ab06e204e40788c6f10bd006614b83711d2a04e40ae85fd1cb2062c70d40118b8e0c3c03f85290289001e064800680171a4c11c8299029e1a1401740098ff604e2003c009000e2b8c001848f15e20c3c005865d02da0f8431384db00222bbc544810b04ee0a8c39c85a30b2e171400c85ed035a053c1c9801b15de2a241578665007203a420f401b84320b2409381290891006632e8ae305420bd42068665049e1c34344804301f9004657884db0cba0c3c0c381bb0361002e1cc8009000600746778ae31afa002c63f801915de3b54011801d15c6006457784f70e922a240018af1061e001c575803f004a000c00482971cda0b946be801d15c60eac6818cef02fe192c246800b18fe212c242880f059e38645788d3909fa1bc426b82d1002200fc00c8aef04223b9c76a8143061e3a5432c865118de04d425d84670822007c77b8ef901be13442ae82af020e00dc00d402584720a640a783930d0a0c3411880570dba206c41084e104c60942011cd4f01021eac74a82971cda0b9400e83ab1a0605fc325848d1096121440782cf1c321bc426b872304223b9c0a1839918de217c3fd84bb08ce1044203811f096e34e41dc401985ca35f400e8ae30756340c677817f0c9612340058c7f1096121440782cf0732002400182971cda386400c8af10b3a001c26386910006062418d800b061e00fc16880110046000c00482971cda0b946be801d15c60eac6818cef02fe192c246800b18fe212c242880f059e38645788d3909fa1bc426b80070b3a00fc26386910b8a06240a1830f1d2a2a243a482111dce31bc1a181350ff612ec2338411031e101c08f82491cb21f943ad88270d0a0f64037801a8047009c1578047003500666a780810f561bc426b801904223b9c14b8e6d05ca00741d58d0302fe192c246884b090a203c1678e190de2135c0a183991d2a31bc42f87fb0976119c208818f080e047c25b8d390771006669c83a10f8e12ec00b400b87320024001801d1a0633bc0bf8ae30756192c2468d7d0032008c0148af115c600645778a89003a226457586c50006123c01f800b003a2b8c5778aeb07463b9c0048e191a0633bc0bf83ab0c9612340018d7d05ca3a54012400b8532002c332803707261a2408c80fc8053353c12a880f00521eac69c85a480530b941678af10b5200745718aef09ee1d2457583a31dce00a472c87b5005500a670c8e951c0a0722011c01915d6007457183a31dce0e640048003000e340c677817f0756192c2468d7d05ca008c00e8ae300322bbc57583a31dce00240038e191a0633bc0bf83ab0c9612340018af11afa0b9474a803f004a09da011cd4f04aa203c167802904ee008c3d58d390b49008e70c8aef15122b8c3a4801d15e20c3c34981531c0a106c27b8aeb0f9e02140eb81d507be059c02482e5059e3b541d18ee71132275c362848f1d2a07242fe8e59078e0a1407f80230c2e195c29980b908ea1a0c09c863503523bdc4068517013900a657783991c322bac0bf83ab0c963a540c58e590716381421e87ab039100960c58e5907163814242880f059e072469c84fc80332bac00e8ae30746226436283990012001c6818cef02fe0eac325848d00062bc46be82e51d2a167426386910b9609443ab8019003a2bac362889915c62bc42ce8007098e1a442e582510ebe000c023830f091e00fc319807f0bca051434b83ff005100666a78255101e0b3c020801d15d61b1444c8ae315e2167426386910b9609443ab89d7008e0c6c187848f004a2b8c3a48a89003a1d4457583a31dce340c677817f0756192c2478af103160eec72c8d39071638143a681bf003238c4347867f102e1d3c48b804d01b900963e1871d02a61f3c2c08799067a056c0898635004a1e92020c04f13ae1ed410d80410f9e012a027c2971cda39641f38d3903061694106404b81e6160201cc68515de1d241d98039012d011e2ce807280732bbc544895b0cc900ae341806b0081002600e8ae315e20024577859d000e2bac01c8b410e8a059c37c8aa700060c6c4e7848f098e1a44023802b15e2000c01f80388057104c025805715de131c2ce818906360c3c34983c700560a3c09b86e3027e009a025caeb0df20e4407382b6808f2a9c57589cf091e1b1437b88990722018401f811280730024577800715e200e432e850a807300245778aa7000624d42b6800715e22bbc2ce84c700060c6c247808900b5004605586e28013000c578816b006a2bc40b5865d00722b8c3a48a8915d6273c49a80071c3200746818cef02fe0eac325848d000635f41728e950532090c1508d4f04aa06cc0e0827b048e09142ff81b90732)) (q (ReplayFast.packedGroup 6 0x197c244836101c9002657883610361000e0008af106c22b8c57787490002035c578865f0942143c576800904ee16a4006801d1a0633bc0bf83ab0c9605e46be848d01da203c1678e5702862a2427b8ee71c320e6424485970b46039413c83ef0016353c30b800f0b4e1b7c3da8e050cca31fc20d824301020b2416c87ab08ba17f433982e91c32212c5778a891daa0e6469c863704ea31bc29987d109860d240ec8002801f2b8c577874915122bb430b8af10002197c13b85a912522bac00e801109c2098c15186f9002a2bbc544800115e2197c06b800f0fc90056320814d117603d41e48115022e0ab43ed89a1086d00460008aef15120baa007c819061a09aa006caef13da19b2004c00109120012003c65f019601440cb40058cbe15fc072400383ca0782000c001000608cc5714001803a000c5718877000a00040998aef15121d242c3801909ee00b438d89ed04a50006578800509b600746818cef02fe2b8c1d5864b091a000c3508c7f109612140a188771dce0b9474a8aeb1c3200045458c6f002a17c4167800915de3b5c13680071a9e0e642c3820302d220d4378800d1c3200746818cef02fe2b8c1d5864b091a000c3508c7f10961214575800118de00542f880070732353c0b488350de2080c578800915de09b476b82e5059e00140a18ee71d2a0e5c5538e05082617f429985e705d21c8c28c8d39001e0d2c0b68763096e1f44208807a801f0024577826d1dce3b5c74a800105ca00746818cef02fe2b8c1d5864b091a000c3508c7f109612145758c6f002a17c41678e19000e0e646a78169106a1bc41018aa7082614cc70285fd0bce0ba43918519072e21dc2c38a8b15e2001426d81431a720f5c1a586890ec612dc3e8841100f6123c306831b0d6e1ddc022400d9cda34e430b834b0a6612ec3fd800d055605b439181cb0a3210443ea84af03ce058c13f8efb0be6381428d400d9dae38645788ae3075633bc69c83d706961a2425d87fb05561c8c28c800d039610443ea84af03ce058c13f8efb0be6381428d400d95de123c306831b0d6e1ddc217400795e20024577859d000224a45458aeb000a136c00e800315c6032443b8781047e18a41688007111a161c055815f0c2e003c1ff873d069e083c36d8011019e00341fa86890c92022c1348821104e06340cf86e5029618f4079802101f60982008caf109b6197434982410e55003e578815f05a218a411f865d07ae12f43448269001a064c1e84009800224a45458aeb15e2001426d800315c621dc00e87810e922234101801900fa27b447688b70c761e44236863d029a0cf40cf81910df1000670c8aeb15e2001426d801d1a0633bc0bf8ae30756192c24680030d4231fc425848502863b9c1728e9515da39640038d4f0732080c0408c6f0be205a416788350de219cc004800310ee00742c387190e36080c4468af109b619743c080190a6e000449e88ed0af2042c1a887750b960ed2004caef1dae09b4306831b0eee0c8c69c834b0ff60a0418583eb0e46104428c87d5095e079c0b1827f1df617cc1fd8e050ec5001e578865d047e001c0018ae315e205b443b8a89062a161c41380190e361c6449e8272800f061c577400580062b8c002813315de0df400c40058006001c4948733151600746818cef02fe2b8c1d5864b091a1a8463f884b090a050c43b8ee705ca3a545758e1918de00542f882cf002200240088e6d05ca00746818cef02fe2b8c1d5864b091a000c3508c7f109612140038aeb18de00542f882cf12521ccc57881430f023a5400b888d040620bc0cf87df01aa006c413800310ee161c577859d125215a4545848f061e01fc01f86170eb61d540a683ff0d12001412588130d6e003c179401b9cae0f9c0c184110ba619cc69c81c68013353c1cc85870f162a6c0b4871b0e3220d40ce86f115de3b5c1368d390c2e00cc1a58008802f000c571837d003100461c1800780062b8c003813315de0df400c400780222bac4768ae30006001c5778018800f000c57180111c0a0bb45768af10f02005c3538935000e21dc3a4841914020fa2008c00315c600440998aef06fa0062008c01100062b8c00b8aef06fa006643b857b0b0d005e57682971cda396400e8d0319de05fc57183ab0c96123400186a118fe212c242814310ee0b9469c85b90be20b3c1f380171cb22bb414b8e6d05ca00746818cef02fe2b8c1d5864b091a000c3508c7f1096121469c85b90be20b3c1f381431d2a00640c1841108ce19cc63781c6802f353c1cc8587074231bc41a834b0ce6005c1be857a80332bb4578803f00fe0c6c263859d061e123c0018ae309ca144428180731025004657580030342139c0968e05000f386400e8d0319de05fc57183ab0c96123400186a118fe212c2428c6f002a17c420d82e5059e2bb4577831b15e216741368ed70aaa24d45758e5902863b9c74a8203025600ec19187971a72112c20540038006001c0088af10cba0d6401a82b08023001c008821102662bba008c00715c6000c2478af10266171c5778a890192006400d800715e201440998aef000611dc226805509c2004200dc01b15c604cc5778af10b8e24d402a84e1007a09740578351003e2b8c44c82db0ebe2bc42d1813315de02bc06485c7091e0c3c0188669046e021431680e30135007e57885970b46) (q (ReplayFast.packedGroup 2 0x2b840008ae30d6900060008af10cbe000c1b585c70026001a001c00100060bec578400395c6000c446800115e2197c2c4871b0e3226d412f856915de0024000800515e1000e001800115e2002c32f836103de0da4111870680172bc4000800589120d84002400395e2000432f8003098e002457880010afe) (ReplayFast.packedGroup 0 0x15ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408040008001000008480001000000000000080008020000010100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408040008001000008480001000000000000080008020000010100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408040008001000008480001000000000000080008020000010100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 77, 87, 103, 156, 175, 178, 183, 204, 219, 234, 243, 250] 0x408040008001000008480001000000000000080008020000010100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
